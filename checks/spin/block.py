#!/usr/bin/env python3
"""Reference verifier for the reduced spin certificates, using Python integers."""

import gzip
import io
import sys
from contextlib import contextmanager
from fractions import Fraction
from math import isqrt
from operator import mul
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pieces(path):
    """A large gzip stream may be split into consecutive numbered files."""
    path = Path(path)
    parts = sorted(path.parent.glob(path.name + ".[0-9][0-9][0-9]"))
    if path.is_file():
        require(not parts, "ambiguous certificate, found both whole file and parts")
        return [path]
    require(parts, f"missing certificate {path}")
    for i, part in enumerate(parts, start=1):
        require(part.name == f"{path.name}.{i:03}", "missing certificate part")
    return parts


class Joined(io.RawIOBase):
    """Expose consecutive byte ranges to gzip without copying them to disk."""

    def __init__(self, paths):
        super().__init__()
        self.paths = iter(paths)
        self.current = None

    def readable(self):
        return True

    def readinto(self, buf):
        while buf:
            if self.current is None:
                path = next(self.paths, None)
                if path is None:
                    return 0
                self.current = path.open("rb")
            n = self.current.readinto(buf)
            if n:
                return n
            self.current.close()
            self.current = None
        return 0

    def close(self):
        if self.current is not None:
            self.current.close()
        super().close()


@contextmanager
def stream(path):
    with (
        io.BufferedReader(Joined(pieces(path))) as raw,
        gzip.GzipFile(fileobj=raw, mode="rb") as f,
    ):
        yield f


def parity(i):
    return -1 if i.bit_count() % 2 else 1


def zero(d):
    return [[0] * d for _ in range(d)]


def symmetric(h, values):
    s = zero(h)
    for i in range(h):
        for j in range(i, h):
            s[i][j] = s[j][i] = next(values)
    return s


def witness(h, values):
    a = zero(2 * h)
    for i in range(h):
        for j in range(i + 1, h):
            k = 2 * j + (parity(i ^ j) == 1)
            x = next(values)
            a[2 * i][k] = a[k][2 * i] = x
            a[2 * i + 1][k ^ 1] = a[k ^ 1][2 * i + 1] = -x
    return a


def read(path):
    with stream(path) as f:
        m, den, lo, hi = map(int, next(f).split())
        require(2 <= m <= 14 and 0 < den <= 10**8 and 0 <= lo < hi <= den // 2, "header")
        h = 1 << (m - 1)
        data = (int(x) for line in f for x in line.split())
        u = witness(h, data)
        s = symmetric(h, data)
        b = [symmetric(h, data) for _ in range(2)]
        require(next(data, None) is None, "extra coefficients")
    return m, den, (lo, hi), u, s, b


def extend(b, odd):
    """Parity-selected extension commuting with the final flip."""
    h = len(b)
    return [
        [b[i % h][j % h] if (i ^ j).bit_count() % 2 == odd else 0 for j in range(2 * h)]
        for i in range(2 * h)
    ]


def charged(a, den, t, pin):
    """(den*R) A. Append and pin the final flip if requested."""
    d = len(a)
    y = zero(d)
    for i in range(d):
        for j in range(d.bit_length() - 1 + int(pin)):
            w = (den - t) * parity(i & ((1 << j) - 1))
            if j:
                w += t * parity(i & ((1 << (j - 1)) - 1))
            row = a[i ^ ((1 << j) % d)]
            for k in range(d):
                y[i][k] += w * row[k]
    return y


def reduced(u, s, b, den, t):
    """Twice den times the reduced matrix at one endpoint."""
    d = len(u)
    a = extend(s, 1)
    c = extend(b, 0)
    for i in range(d):
        for j in range(d):
            a[i][j] += u[i][j]
    y = charged(a, den, t, pin=True)
    for i, row in enumerate(c):
        k, r = divmod(i, 2)
        for j in range(d):
            l, q = divmod(j, 2)
            x = y[i][j] + y[j][i] + 2 * den * row[j]
            if r == q:
                x -= 2 * den * b[k][l]
                x += t * parity(r) * (s[k ^ 1][l] + s[k][l ^ 1])
            row[j] = x
    return c


def gram(a):
    """Adaptive Cholesky rounding with an exact row-by-row residual test."""
    d = len(a)
    peak = max(a[i][i] for i in range(d))
    require(peak > 1, "bad diagonal")
    scale = 8 * d * d * peak
    off, diag, g = [0] * d, [], []
    for i, row in enumerate(a):
        x = []
        for j, prev in enumerate(g):
            require(row[j] == a[j][i], "not symmetric")
            r = scale * row[j] - sum(map(mul, x, prev))
            z = (r + prev[-1] // 2) // prev[-1]
            err = abs(r - z * prev[-1])
            off[i] += err
            off[j] += err
            x.append(z)
        rem = scale * (row[i] - 1) - sum(z * z for z in x)
        require(rem > 0, f"nonpositive pivot at {i}")
        x.append(isqrt(rem))
        g.append(x)
        diag.append(scale + rem - x[-1] ** 2)
    slack = min(x - y for x, y in zip(diag, off))
    require(slack >= 0, "Gram residual is not diagonally dominant")
    return slack


def verify(path, margin=1):
    require(isinstance(margin, int) and margin > 0, "margin must be a positive integer")
    m, den, endpoints, u, s, b = read(path)
    n = m + 2
    bound = sum(max(sum(map(abs, row)) for row in w) for w in (u, s))
    require(bound > 0, "zero witness")
    print(
        f"{path.name} on {n} sites, reduced dimension {1 << m}, local margin {margin}", flush=True
    )
    for t, v in zip(endpoints, b):
        a = reduced(u, s, v, den, t)
        for i, row in enumerate(a):
            row[i] -= 2 * den * margin
        print(f"  {t}/{den} minimum row slack {gram(a)}", flush=True)
    energy = Fraction(margin**2, 2 * (2 * n - 1) * bound**2)
    print(f"  e >= {energy} on both endpoints and in between")
    return Fraction(endpoints[0], den), Fraction(endpoints[1], den), energy


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Supply at least one block_*.txt.gz file")
    for filename in sys.argv[1:]:
        verify(Path(filename))
