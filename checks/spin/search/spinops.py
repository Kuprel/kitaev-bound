"""Spin algebra for the optional numerical search. No verifier depends on this file."""

import gzip
from functools import lru_cache
from pathlib import Path

import numpy as np


def indices(m):
    return np.arange(1 << m)


def phase(x):
    return 1 - 2 * (np.bitwise_count(x) & 1).astype(np.int64)


def par(m):
    return (1 - phase(indices(m))) // 2


def symmetric(x):
    return (x + x.T) * 0.5


def charge_mul(a, g):
    """Pinned charge times a, in units where the second sum has coefficient 1."""
    n = len(a)
    rows = np.arange(n)
    y = np.zeros_like(a)
    for j in range(n.bit_length()):
        t = 1 << j
        c = g * phase(rows & (t - 1))
        if j:
            c += phase(rows & (t // 2 - 1))
        y += c[:, None] * a[rows ^ (t % n)]
    return y


def ff(x, m):
    """Duality reflection, applied by a Walsh transform and a permutation."""
    a = np.ascontiguousarray(x).copy()
    i = indices(m)
    p = np.zeros_like(i)
    for bit in range(m):
        b = a.reshape(-1, 2, 1 << bit, a.shape[-1])
        l = b[:, 0].copy()
        b[:, 0] += b[:, 1]
        b[:, 1] = l - b[:, 1]
        p ^= ((i >> bit) & 1) * ((1 << (m - bit)) - 1)
    return a[p] * (2 ** (-0.5 * m))


def project(x, sign=1):
    x = symmetric(x)
    m = len(x).bit_length() - 1
    return (x + sign * ff(ff(x, m).T, m)) * 0.5


@lru_cache(maxsize=3)
def qbasis(m):
    """Columns for the +1 and -1 eigenspaces of the reflection, respectively."""
    if m == 1:
        c = np.cos(np.pi / 8)
        s = np.sin(np.pi / 8)
        return np.array([[c, -s], [s, c]])
    if m == 2:
        f = ff(np.eye(4), 2)
        return np.linalg.eigh(f)[1][:, ::-1].copy()
    v = qbasis(m - 2)
    r = len(v)
    labels = np.repeat([1, -1], r // 2)
    u = phase(np.arange(r))[:, None] * v
    pair = np.block([[v, u], [v, -u]]) * np.sqrt(0.5)
    out = np.zeros((4 * r, 4 * r))
    for w, sign in zip(np.split(out, 2, axis=1), (1, -1)):
        w[::2, :r] = pair[:, r:] * np.sqrt(0.5)
        w[1::2, :r] = pair[:, :r] * (labels * sign * np.sqrt(0.5))
        i = np.flatnonzero(labels == sign)
        j = np.flatnonzero(labels != sign)
        w[::2, r + i] = pair[:, i]
        w[1::2, r + j] = pair[:, r + j]
    return out


def extend(x, odd=False):
    p = phase(np.arange(len(x)))
    y = np.where((p[:, None] != p) == odd, x, 0.0)
    z = x - y
    return np.block([[y, z], [z, y]])


def front(x, z=False):
    return np.kron(x, np.diag([1.0, -1.0]) if z else np.eye(2))


def av(x):
    return (extend(x) + front(x)) * 0.5


def cross(g, s):
    p = phase(np.arange(len(s)))[:, None]
    c = symmetric(charge_mul(s, g))
    e = s * p + s * p.T
    l = c + e
    r = p * (c - e) * p.T
    return np.block([[l + r, l - r], [l - r, l + r]]) * 0.5


def base_matrix(g, u, s, b):
    return symmetric(charge_mul(u, g)) + project(cross(g, s)) + extend(b) - front(b)


def lift(g, u, s, b):
    a = (np.kron(np.eye(2), u) + front(u, True)) * 0.5 + front(extend(s, True), True)
    t = av(b) + project(cross(g, s), -1) * 0.5
    return a, np.zeros_like(t), t


def adjust(u, s, b, x):
    d = len(u)
    p = phase(np.arange(d))
    z = np.arange(d) ^ 1
    if x[0].shape == b.shape:
        # Streamed runs save only the skew cross-parity block.
        i = 2 * np.arange(d // 2) + par(d.bit_length() - 2)
        y = 0.5 * (x[0] - x[0].T)
        a = np.zeros((d, d))
        a[np.ix_(i, i ^ 1)] = y
        a[np.ix_(i ^ 1, i)] = -y
    else:
        a = (x[0] - x[0][np.ix_(z, z)]) * 0.5
        a[p[:, None] == p] = 0
    return u + project(a), s + project(x[1]), b - 0.5 * project(x[2], -1)


def trim(x):
    h = len(x) // 2
    p = phase(np.arange(h))
    return np.where(p[:, None] == p, x[:h, :h] + x[h:, h:], x[:h, h:] + x[h:, :h]) * 0.5


def physical(g, u, s, b):
    """Move the reflected terms back to the boundary convention of the certificate."""
    r = np.arange(len(s)) ^ 1
    k = front(symmetric(s[r]), True)
    t = symmetric(charge_mul(extend(s, True), g)) + k
    delta = project(cross(g, s)) - t
    y = trim(delta)
    change = y.copy()
    for _ in range(len(s).bit_length() - 1):
        y = front(trim(y))
        change += y
    if np.max(abs(extend(change) - front(change) - delta)) > 2e-10:
        raise ValueError("boundary reconstruction failed")
    return u, s, (b + change) / (1 + g)


def triangle(v):
    n = int((2 * len(v)) ** 0.5)
    z = np.zeros((n, n))
    i, j = np.triu_indices(n)
    z[i, j] = z[j, i] = v
    return z


def seed(path, alpha):
    with np.load(path, allow_pickle=False) as src:
        a, b = src["lo"].item(), src["hi"].item()
        r = (1 / alpha - 1 / a) / (1 / b - 1 / a)
        boundary = triangle((1 - r) * src["b0"] + r * src["b1"])
        h = len(boundary)
        u = np.zeros((2 * h, 2 * h))
        i, j = np.triu_indices(h, 1)
        k = 2 * j + (phase(i ^ j) == 1)
        u[2 * i, k] = u[k, 2 * i] = src["u"]
        u[2 * i + 1, k ^ 1] = u[k ^ 1, 2 * i + 1] = -src["u"]
        return u, np.zeros_like(boundary), boundary


def assemble(path, steps, alpha):
    u, s, b = seed(path, alpha)
    g = (1 - alpha) / alpha
    for f in steps:
        with np.load(f, allow_pickle=False) as z:
            m = int(z["m"])
            while len(u) < 1 << m:
                u, s, b = lift(g, u, s, b)
            if len(u) != 1 << m:
                raise ValueError("inconsistent step size")
            a, c = float(z["lo"]), float(z["hi"])
            r = (1 / alpha - 1 / a) / (1 / c - 1 / a)
            v = z["x2"] * (1 - r) + z["x3"] * r
            u, s, b = adjust(u, s, b, (z["x0"], z["x1"], v))
    return physical(g, u, s, b)


def emit(path, steps, out, lo, hi, scale=10**18):
    den = 100000
    u, s, b0 = assemble(path, steps, lo / den)
    v, t, b1 = assemble(path, steps, hi / den)
    if not np.array_equal(v, u) or not np.array_equal(s, t):
        raise ValueError("the endpoints must share the witness")
    h = len(s)
    i, j = np.triu_indices(h, 1)
    k = 2 * j + (phase(i ^ j) == 1)
    tri = np.triu_indices(h)
    with (
        Path(out).open("wb") as f,
        gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0, compresslevel=5) as stream,
    ):
        stream.write(f"{h.bit_length()} {den} {lo} {hi}\n".encode())
        for nums in [u[2 * i, k], s[tri], b0[tri], b1[tri]]:
            if not np.max(abs(nums)) * scale < 2**63 - 1:
                raise ValueError("certificate scale is too large")
            vec = np.rint(nums * scale).astype(np.int64)
            for j in range(0, len(vec), 128):
                stream.write((" ".join(map(str, vec[j : j + 128].tolist())) + "\n").encode())
