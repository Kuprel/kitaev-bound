"""Optional GPU search. Recheck exported matrices with the integer verifier."""

import functools
import os
import time

import cupy as cp
import numpy as np
from cupyx import errstate
from cupyx.scipy.linalg import solve_triangular
from cupyx.scipy.sparse.linalg import eigsh
from spinops import av, base_matrix, indices, par, phase, qbasis, seed


def sync():
    cp.cuda.Stream.null.synchronize()


def report():
    m = cp.get_default_memory_pool()
    return [
        round(i / 2**30, 3)
        for i in (m.used_bytes(), m.total_bytes(), cp.cuda.runtime.memGetInfo()[0])
    ]


def factor(H, reg):
    n = len(H)
    H[cp.arange(n), cp.arange(n)] += cp.asarray(reg)
    diag = H.diagonal().copy()
    scale = cp.maximum(diag, 1e-10 * cp.max(diag))
    with errstate(linalg="raise"):
        for i in range(12):
            try:
                L = cp.linalg.cholesky(H)
                return L
            except cp.linalg.LinAlgError:
                H[cp.arange(n), cp.arange(n)] = diag + scale * (10.0 ** (i - 15.0))
    raise ValueError("bad pivot")


QS = cp.RawKernel(
    r"""
extern "C" __global__ void applyQ(const double* __restrict__ X,double* __restrict__ Z,const double *g,int n,int h) {
 int k=blockIdx.y;
 int p=blockIdx.x*blockDim.x+threadIdx.x;
 if (p>=n*h) return;
 int i=p/h,j=p%h;
 const double* A=X+k*n*h;
 double prev=0.,cur;
 double u=0.,v=0.;
 for(int a=1; a<n; a*=2) {
    cur=1.-2.*(__popc(i&(a-1))&1);
    double x=A[(i^a)*h+j];
    u+=x*cur;v+=x*prev;
    prev=cur;
 }
 u+=A[p]*(1.-2.*(__popc(i)&1));v+=A[p]*prev;
 Z[k*n*h+p]=u*g[k]+v;
}
""",
    "applyQ",
)


def QGPU(X, g):
    X = cp.ascontiguousarray(X)
    Z = cp.empty_like(X)
    n, h = X.shape[-2:]
    QS(((n * h + 255) // 256, X.shape[0]), (256,), (X, Z, g, np.int32(n), np.int32(h)))
    return Z


def sm(X):
    return (X + X.swapaxes(-1, -2)) * 0.5


def fconj(F, X):
    return (F @ X) @ F


def fproj(F, X, s):
    return (X + s * fconj(F, X)) * 0.5


kg2 = cp.RawKernel(
    r"""
extern "C" __global__ void kernel2(const double* __restrict__ C,const double* __restrict__ c,const double* __restrict__ s,
const int* __restrict__ i,const int* __restrict__ j,double* __restrict__ G,int n,int k,int count,int r){
    int a=blockIdx.x*blockDim.x+threadIdx.x;
    int b=blockIdx.y*blockDim.y+threadIdx.y;
    if(a>b||b>=count)return;
    int x=i[a],y=j[a],u=i[b],v=j[b];
    long m=n*k;
    double acc=0.;
    for(int p=0;p<k;p++) {
        for(int q=0;q<k;q++) {
            const double *e=C+(p*m+q)*n;
            const double *f=C+((p^r)*m+(q^r))*n;
            acc+=c[p]*s[q]*(e[u*m+x]*f[v*m+y]+e[u*m+y]*f[v*m+x]);
        }
    }
    G[b*count+a]+=acc*(u==v?0.7071067811865475244:1.)*(x==y?0.7071067811865475244:1.);
}
""",
    "kernel2",
)


@functools.lru_cache(2)
def gbasis(m):
    return cp.asarray(qbasis(m))


def gspec(P):
    """Diagonalize reflection sectors and refine the low cluster in the original basis."""
    m = len(P).bit_length() - 1
    H = cp.asarray(P)
    v = []
    e = []
    for U in cp.split(gbasis(m), 2, axis=1):
        V = cp.ascontiguousarray(U)
        X = V.T @ (H @ V)
        y, W = cp.linalg.eigh(sm(X))
        U0 = V @ W
        # improve the eigenvalues of the low cluster
        r = min(len(y), 96)
        W0 = U0[:, :r].copy()
        B = W0.T @ (H @ W0)
        val, rr = cp.linalg.eigh(sm(B))
        U0[:, :r] = W0 @ rr
        y[:r] = val
        v.append(U0)
        e.append(y.get())
    return np.concatenate(e), cp.hstack(v)


@functools.lru_cache(3)
def Fmap(n):
    m = n.bit_length() - 1
    i = indices(m)
    p = np.zeros_like(i)
    for bit in range(m):
        p ^= ((i >> bit) & 1) * ((1 << (m - bit)) - 1)
    return cp.ElementwiseKernel(
        "raw int32 p, int32 d, float64 scale",
        "float64 y",
        "y=(1.-2.*(__popc(p[i/d]&(i%d))&1))*scale;",
        "spin_dual_coeff",
    )(cp.asarray(p, dtype=cp.int32), np.int32(n), 2 ** (-0.5 * m), size=n * n).reshape(n, n)


def gdelta(m, g, X):
    """Project the corrections onto the allowed parity and reflection subspaces."""
    n = 1 << m
    h = n // 2
    pa = cp.asarray(phase(indices(m)))
    idx = cp.arange(n) ^ 1
    s = pa[:h, None]
    F = cp.asarray(Fmap(n))
    J = cp.asarray(Fmap(h))
    A = sm(cp.asarray(X[0]))
    A = (A - A[idx][:, idx]) * 0.5 * (pa[:, None] != pa)
    A = sm(fproj(F, A, 1.0))
    S = sm(fproj(J, sm(cp.asarray(X[1])), 1.0))
    Y = cp.empty((len(g), n, n))
    for j, t in enumerate(g):
        gg = cp.asarray([t])
        B = -0.5 * sm(fproj(J, cp.asarray(X[j + 2]), -1.0))
        V = cp.where(s == s.T, B, 0.0)
        W = B - V
        D = Y[j]
        D[:h, :h] = D[h:, h:] = V
        D[h:, :h] = D[:h, h:] = W
        D[::2, ::2] -= B
        D[1::2, 1::2] -= B
        D += sm(QGPU(A[None], gg)[0])
        C = sm(QGPU(S[None], gg)[0])
        E = s * S
        E += E.T.copy()
        L, R = C + E, s * (C - E) * s.T
        V, W = (L + R) * 0.5, (L - R) * 0.5
        Z = cp.empty_like(D)
        Z[:h, :h] = Z[h:, h:] = V
        Z[h:, :h] = Z[:h, h:] = W
        D += fproj(F, Z, 1.0)
    return sm(Y)


def gc(U, g, i):
    # A boundary correction acts on only its own endpoint.
    n = U.shape[1]
    h = n // 2
    e = U[i - 2].reshape(h, 2, n).transpose(1, 0, 2)
    w = cp.empty((4, h, n))
    w[:2] = e
    w[2:] = cp.asarray(Fmap(h)) @ e
    return w, np.arange(4), np.array([1.0, 1.0, -1.0, -1.0]) * 0.5


def post(U, dist, e, d, floor, goal, stepmax):
    # Each t satisfying I+t D^{-1/2}(delta-shift I) D^{-1/2} >= 0
    # raises the spectral floor by t*shift, measured from the cut.
    n = len(U[0])
    h = n // 2
    b = []
    for vectors, change in zip(U, dist):
        change = cp.asarray(change)
        for sector in cp.split(vectors, 2, axis=1):
            basis = cp.ascontiguousarray(sector)
            b.append(sm(basis.T @ (change @ basis)))
    b = cp.stack(b)

    def low(x):
        return eigsh(x, k=1, which="SA", tol=1.0e-6, maxiter=96, return_eigenvectors=False)[
            0
        ].item()

    best = 0.0
    answer = (0.0, 0.0, 0.0)
    offsets = [d.min() / floor, 0.0008, 0.00005]
    for j, offset in enumerate(offsets):
        v = cp.asarray((e - e.min()).reshape(-1, h)) + offset * floor
        scale = 1 / cp.sqrt(v)
        z = scale[:, None, :] * b * scale[:, :, None]
        for rate in [1.0] if j == 0 else [0.95, 0.64]:
            y = z.copy()
            idx = cp.arange(h)
            r = rate * goal
            y[:, idx, idx] -= r * floor / v
            smallest = min(map(low, y))
            step = min(stepmax, -0.94 / smallest if smallest < 0 else stepmax)
            gain = step * r - 0.94 * offset
            if gain > best:
                best = gain
                answer = (smallest, step, gain)
        if best > 1.5 * offset:
            break
    return answer


# eigenvalue order within each F block. Positions (a,b) below the diagonal
# are represented once, normalized as svec, with b<width.
def select(e, count, width):
    _, h = e.shape
    l = np.arange(width)
    a, b = np.nonzero(np.arange(h)[None, :] >= l[:, None])
    w = e[:, a] * e[:, b]
    cost = w.ravel()
    take = np.argpartition(cost, count - 1)[:count]
    r = take // len(a)
    # a and b above use row index first
    i = b[take % len(a)]
    j = a[take % len(a)]
    ix = r * h + i
    iy = r * h + j
    order = np.lexsort((iy, ix))
    return ix[order], iy[order]


def mask(h, width):
    return (np.arange(h)[None, :] >= np.arange(width)[:, None]) * np.where(
        np.arange(h)[None, :] == np.arange(width)[:, None], 1.0, np.sqrt(2.0)
    )


def cgform(A, T, tt, p, nu, rank):
    """Whiten each variable using its weighted spectral directions."""
    s, d, L = A.shape
    q = cp.zeros((d, d))
    for v in A:
        q += (v * T) @ v.T
    e, b = cp.linalg.eigh(sm(q / s))
    r = min(d, rank)
    J = b[:, -r:] * (cp.maximum(e[-r:], 0) + nu) ** (-0.5 * p)
    del q, b
    V = cp.empty((s, L, r))
    for i, v in enumerate(A):
        V[i] = (v.T @ J) * tt[:, None]
    return J, V


def glocal(V, r, c, ids, ii, jj, G, ks):
    s, _, d = V.shape
    ll = len(ids)
    dim = len(G)
    k = min(s, ks)
    W = V[:, ids, :].reshape(-1, d)
    cc = cp.asarray(c)
    for a in range(0, s, k):
        for b in range(0, s, k):
            C = W[a * ll : (a + k) * ll] @ W[b * ll : (b + k) * ll].T
            kg2(
                ((dim + 15) // 16, (dim + 15) // 16),
                (16, 16),
                (
                    C,
                    cc[a:],
                    cc[b:],
                    ii,
                    jj,
                    G,
                    np.int32(ll),
                    np.int32(k),
                    np.int32(dim),
                    np.int32(r[0]),
                ),
            )
            del C


class Stripe:
    """Apply a derivative or its adjoint in a band along the lowest modes."""

    def __init__(self, V, r, c, h, width, precision, skew=False):
        s, L, d = V.shape
        K = L // h
        self.precision = precision
        self.d = d
        self.s = s
        self.k = K
        self.h = h
        self.width = width
        self.skew = skew
        F = cp.asarray(c)[:, None, None, None] * V.reshape(s, K, h, d)[:, :, :width, :]
        self.left = F.reshape(-1, d).astype(precision, copy=False)
        self.right = V.astype(precision, copy=False)[r].reshape(s * K, h, d)

    def grad(self, xx):
        z = xx.astype(self.precision, copy=False)
        R = self.right.reshape(self.s, self.k, self.h, self.d)
        D = (z[None] @ R).reshape(-1, self.d)
        g = self.left.T @ D
        if self.skew:
            return (g - g.T) * 0.5
        return sm(g)

    def send(self, x):
        Q = (self.left @ x).reshape(self.s * self.k, self.width, self.d)
        return (
            (Q @ self.right.swapaxes(-1, -2))
            .reshape(self.s, self.k, self.width, self.h)
            .sum(axis=0)
        )


def buildops(VV, gg):
    """Factors for the response to the shared U, the two S sectors and each boundary."""
    k, n, _ = VV.shape
    h = n // 2
    m = n.bit_length() - 1
    z = cp.asarray(2 * np.arange(h) + par(m - 1))
    # Order states by total parity with the first bit omitted
    Q = QGPU(VV, gg)
    W = cp.empty((4, h, k * n))
    for j, (x, y) in enumerate([(VV, z), (Q, z ^ 1), (VV, z ^ 1), (Q, z)]):
        W[j] = x[:, y].transpose(1, 0, 2).reshape(h, -1)
    del Q, x
    yield 0, W, np.arange(4) ^ 1, np.array([1.0, -1.0, -1.0, 1.0]) / (2 * np.sqrt(2.0)), None
    del W
    # S commutes with F, so it has two independent symmetric blocks
    F = gbasis(m - 1)
    pa = cp.asarray(phase(indices(m - 1)))[None, :, None]
    L = (VV[:, :h] + VV[:, h:]) * np.sqrt(0.5)
    H = (VV[:, :h] - VV[:, h:]) * np.sqrt(0.5) * pa
    X = (L, QGPU(L, gg) + 2 * pa * L, H, QGPU(H, gg) - 2 * pa * H)
    for J in cp.split(F, 2, axis=1):
        W = cp.empty((4, h // 2, k * n))
        for j, a in enumerate(X):
            W[j] = (J.T @ a).transpose(1, 0, 2).reshape(h // 2, k * n)
        yield 1, W, np.arange(4) ^ 1, np.ones(4) * 0.5, J
        del W
    del a, X, L, H, F, J
    for step in range(2, k + 2):
        W, r, c = gc(VV, gg, step)
        yield step, W, r, c, None
        del W


def startg(U, g, T, T2, p, nu, a, b, ks, width, dtype, rank, debug=False):
    tm = time.time()
    n = len(U[0])
    h = n // 2
    ids, inv = np.unique(np.r_[a, b], return_inverse=True)
    i, j = cp.split(cp.asarray(inv, dtype=cp.int32), 2)
    G = cp.zeros((len(a), len(a)))
    TT = cp.asarray(T)
    VV = cp.stack(U)
    gg = cp.asarray(g, dtype=cp.float64)
    idg = cp.asarray(ids, dtype=cp.int32)
    ops = []
    for step, A, r, c, proj in buildops(VV, gg):
        sl = slice(None) if step < 2 else slice((step - 2) * n, (step - 1) * n)
        J, V = cgform(A, TT[sl], T2[sl], p, nu, rank)
        if proj is not None:
            J = proj @ J
        del A
        if step < 2:
            glocal(V, r, c, idg, i, j, G, ks)
            band = slice(None)
        else:
            idx = cp.nonzero((idg[i] // n) == (step - 2))[0]
            inds = ids[ids // n == step - 2] % n
            l = int(np.searchsorted(ids, (step - 2) * n))
            ii = i[idx] - l
            jj = j[idx] - l
            DD = cp.zeros((len(idx), len(idx)))
            glocal(V, r, c, cp.asarray(inds), ii, jj, DD, ks)
            G[idx[:, None], idx] += DD
            del DD
            band = slice(2 * (step - 2), 2 * (step - 1))
        op = Stripe(V, r, c, h, width, dtype, skew=step == 0)
        op.pos = band
        op.J = J
        op.exact = V.get() if n > 4096 and rank > 1536 else V
        op.r = r
        op.c = c
        op.num = step
        ops.append(op)
        del V, J
        if debug and n > 4096:
            sync()
            print("op", step, report(), time.time() - tm, flush=True)
    if debug:
        sync()
        print("Gcost", time.time() - tm, "size", len(ids), "mem", report(), flush=True)
    return G, ops


def decode_mat(Y, n, step):
    if step == 0:
        h = n // 2
        r = 2 * np.arange(h) + par(n.bit_length() - 2)
        M = cp.zeros((n, n))
        Y = (Y - Y.T) * (0.5 / np.sqrt(2.0))
        M[cp.ix_(cp.asarray(r), cp.asarray(r ^ 1))] = Y
        M[cp.ix_(cp.asarray(r ^ 1), cp.asarray(r))] = -Y
        return M
    return (Y + Y.T) * 0.5


def strip(
    P,
    g,
    count=11000,
    w=1.0,
    nu=1e-9,
    p=0.8,
    reg=1e6,
    offset=0.02,
    goal=1.0,
    known=None,
    loops=48,
    debug=False,
    reg_in=1.0,
    minstep=3e-13,
    ks=4,
    stepmax=2.0,
    width=64,
    precision=32,
    rank=1024,
):
    """Solve for one ascent direction and bound its permissible step size."""
    t = time.time()
    k, n, _ = P.shape
    m = n.bit_length() - 1
    h = n // 2
    if known is None:
        known = list(map(gspec, P))
    U = [a[1] for a in known]
    e = np.concatenate([a[0] for a in known])
    floor = max(-e.min(), minstep)
    cut = e.min() - offset * floor
    d = e - cut
    a, b = select(d.reshape(2 * k, h), count, width)
    T = (floor / d) ** w
    T2 = cp.asarray(floor / d) ** 0.5
    dtype = cp.float32 if precision == 32 else cp.float64
    G, ops = startg(U, g, T, T2, p, nu, a, b, ks, width, dtype, rank, debug)
    scal = cp.sqrt(G.diagonal().copy())
    G /= scal[:, None]
    G /= scal
    reg = reg * floor**2
    H = factor(G, reg * reg_in / scal**2)
    del G
    hidx = cp.asarray((b // h * width + b % h) * h + a % h)
    sc = cp.asarray(mask(h, width))
    ms = cp.ones((2 * k, width, h), dtype=cp.float64)
    ms.ravel()[hidx] = 0.0

    def op(x, objects=ops):
        Y = x * sc
        out = cp.zeros_like(Y)
        for F in objects:
            out[F.pos] += F.send(F.grad(Y[F.pos]))
        return out * sc

    def low(x, H=H):
        y = solve_triangular(
            H, solve_triangular(H, x.ravel()[hidx] / scal, lower=True), lower=True, trans="T"
        )
        z = cp.zeros_like(x, order="C")
        z.ravel()[hidx] = y / scal
        return z

    target = cp.zeros_like(ms)
    a0 = cp.arange(width)
    target[:, a0, a0] = cp.asarray((goal * (floor / d)).reshape(2 * k, h)[:, :width])
    y0 = low(target)

    # low projection at high precision
    def exact_op(x, save=False, ops=ops):
        out = cp.zeros_like(x)
        X = []
        for F in ops:
            V = Stripe(cp.asarray(F.exact), F.r, F.c, h, width, cp.float64, F.skew)
            Y = V.grad((x * sc)[F.pos])
            out[F.pos] += V.send(Y)
            if save:
                v = decode_mat((F.J @ Y @ F.J.T) * floor, n, F.num)
                if len(X) > F.num:
                    X[F.num] += v
                else:
                    X.append(v)
            del V
        return out * sc, X

    ans = exact_op(y0)[0]
    residual = ms * (target - ans)
    rn = (residual**2).sum().item()
    if debug:
        print(
            "initial",
            rn**0.5,
            "setup",
            time.time() - t,
            "normY",
            cp.linalg.norm(y0).item(),
            "lowerr",
            cp.linalg.norm((target - ans) * (1 - ms)).item(),
            "mem",
            report(),
            flush=True,
        )
    u = y0.copy()
    # Conjugate residual iterations on the complementary entries.
    previous = None
    for it in range(loops):
        x = residual
        ch = op(x)
        r = low(ch)
        direction = ch - op(r)
        d0 = direction * ms + reg * residual
        if previous is not None:
            dd, xx, rv = previous
            beta = (d0 * dd).sum().item() / rv
            d0 -= beta * dd
            x = x - beta * xx
        xx = x - r
        rv = (d0 * d0).sum().item()
        previous = (d0, xx, rv)
        if rv <= 0:
            break
        alpha = (residual * d0).sum().item() / rv
        u += alpha * xx
        residual -= alpha * d0
        rn = (residual**2).sum().item()
        if rn < 1e-10:
            break
    # iteratively refine low constraints at double precision
    if precision == 32:
        dif = target - exact_op(u)[0]
        if debug:
            print(
                "before refinement",
                cp.linalg.norm(dif * (1 - ms)).item(),
                cp.linalg.norm(dif * ms).item(),
                flush=True,
            )
        u += low(dif)
    del low, H
    ans, X = exact_op(u, True)
    if debug:
        print(
            "loop",
            it + 1,
            rn**0.5,
            "time",
            time.time() - t,
            "err",
            cp.linalg.norm((target - ans) * (1 - ms)).item(),
            "high",
            cp.linalg.norm((ans - target) * ms).item(),
            "mem",
            report(),
            flush=True,
        )
    del ops, op, exact_op, ms, target, ans, u
    dist = gdelta(m, g, X)
    eigmin, st, prog = post(U, dist, e, d, floor, goal, stepmax)
    best = e.min() + floor * prog
    v = e.reshape(2 * k, h)
    gnorm = sum(cp.linalg.norm(t).item() ** 2 for t in X) ** 0.5
    print(
        "eig",
        *[f"{q:.6g}" for q in v.reshape(k, -1).min(axis=1)],
        f"low {eigmin:.3g} step {st:.3g} gain {prog:.4g} norm {gnorm:.3g} "
        f"negative {(e < 0).sum()} time {time.time() - t:.3g}",
        flush=True,
    )
    return X, dist, st, (best - e.min()) / floor


def improve(
    fn,
    m,
    lo,
    hi,
    count=10000,
    iters=20,
    prev=None,
    tag="rise",
    start=None,
    goalval=5e-13,
    pre=None,
    ip=strip,
    threshold=0.00015,
    saveevery=4,
    **opts,
):
    """Lift a parent block and improve its two endpoint matrices together."""
    k = 2 if lo != hi else 1
    g = [(1 - l) / l for l in ([lo, hi] if k == 2 else [hi])]
    if prev is not None:
        with np.load(prev, allow_pickle=False) as H:
            if (float(H["lo"]), float(H["hi"])) != (lo, hi):
                raise ValueError("Inconsistent interval in parent")
            pre = H["P"]
        if pre.ndim == 2:
            pre = pre[None, :, :]
        if pre.shape[0] == 2 and k == 1:
            pre = pre[-1:]
        while pre.shape[1] < 1 << m:
            pre = np.stack(list(map(av, pre)))
    if pre is None:
        pre = np.stack([base_matrix(t, *seed(fn, u)) for t, u in zip(g, [lo, hi])])
        while pre.shape[1] < 1 << m:
            pre = np.stack(list(map(av, pre)))
    initP = cp.asarray(pre)
    del pre
    d = 1 << m
    save = f"{tag}{m}a{hi}.npz"
    if start is not None:
        with np.load(start, allow_pickle=False) as H:
            X = [cp.asarray(H[f"x{i}"]) for i in range(2 + k)]
    else:
        X = [cp.zeros((n, n)) for n in (d,) + (d // 2,) * (k + 1)]
    P = initP + gdelta(m, g, X)
    print("started", report(), flush=True)

    def checkpoint():
        # Transfer only for checkpoints. New archives replace the last complete step.
        host = {"x" + str(j): a.get() for j, a in enumerate(X)}
        np.savez(save + ".tmp.npz", **host, m=m, lo=lo, hi=hi, basefile=fn, P=P.get())
        os.replace(save + ".tmp.npz", save)

    dirty = False
    for i in range(iters):
        t = time.time()
        info = list(map(gspec, P))
        val = min(r[0].min() for r in info)
        if val > goalval:
            print("SUCCESS", val, cp.trace(P[0]).item() / d, flush=True)
            break
        print(i, "eigtime %.3f" % (time.time() - t), end=" ", flush=True)
        x, dist, st, progress = ip(P, g, count, known=info, **opts)
        del dist, info
        if not st:
            break
        for j, z in enumerate(x):
            X[j] += st * z
        del x, z, P
        P = initP + gdelta(m, g, X)
        dirty = True
        if (i + 1) % saveevery == 0 or i == 0:
            checkpoint()
            dirty = False
        if progress < threshold:
            break
    if dirty or i == 0 or not os.path.exists(save):
        checkpoint()
    print(
        "result",
        [min(gspec(M)[0]) for M in P],
        cp.trace(P[0]).item() / d,
        [cp.linalg.norm(x).item() for x in X],
        flush=True,
    )
    return save
