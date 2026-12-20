#!/usr/bin/env python3
"""Verify spin-block inequalities using only unbounded Python integers."""

from fractions import Fraction
from math import isqrt
from operator import mul
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEN = 100_000
# The final field is the local lower bound in units of the stored coefficients.
INTERVALS = [
    (0, 44_000, 1_000_000),
    (43_900, 45_500, 24_725_088),
    (45_500, 45_700, 65_199),
    (45_700, 45_840, 50_000),
    (45_840, 45_860, 40_000),
    (45_840, 45_900, 50_000),
]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(path):
    lines = path.read_text(encoding="ascii").splitlines()
    n, den, lo, hi = map(int, lines[0].split())
    require(
        den == DEN and 2 <= n <= 16 and 0 <= lo < hi <= den // 2,
        "invalid length, denominator or interval",
    )
    a, b = {}, {}
    for row in lines[1:]:
        kind, ix, iz, *values = row.split()
        x, z = int(ix, 16), int(iz, 16)
        require(0 <= x < 1 << (n - 1) and 0 <= z < 1 << n, "word extends beyond block")
        require((x & z).bit_count() % 2 == 0, "nonsymmetric word")
        if kind == "A":
            require(x.bit_count() % 2 == 1 and z & 1, "witness fails boundary test")
            require((x, z) not in a, "duplicate witness word")
            (a[x, z],) = map(int, values)
        elif kind == "B":
            require(x.bit_count() % 2 == 0 and z < 1 << (n - 1), "invalid boundary word")
            require((x, z) not in b, "duplicate boundary word")
            left, right = map(int, values)
            b[x, z] = left, right
        else:
            raise ValueError("unknown word type")
    require(any(a.values()), "empty witness")
    return n, lo, hi, a, b


def terms(n, a, b, t, endpoint):
    """Return DEN times the local operator as a sum of X^x Z^z words."""
    result = {}

    def add(x, z, coefficient):
        require(
            x.bit_count() % 2 == 0 and (x & z).bit_count() % 2 == 0,
            "local operator must be even and symmetric",
        )
        result[x, z] = result.get((x, z), 0) + coefficient

    # A single flip at j preceded by k copies of Z.
    charge = [(1 << j, (1 << j) - 1, DEN - t) for j in range(n)]
    charge += [(1 << j, (1 << (j - 1)) - 1, t) for j in range(1, n)]
    for (x, z), coefficient in a.items():
        for u, v, weight in charge:
            # The two orders cancel if their signs differ.
            if ((z & u).bit_count() + (v & x).bit_count()) % 2 == 0:
                sign = -1 if z & u else 1
                add(x ^ u, z ^ v, sign * coefficient * weight)
    for (x, z), pair in b.items():
        add(x, z, DEN * pair[endpoint])
        add(x << 1, z << 1, -DEN * pair[endpoint])
    return result


def walsh(values):
    """Evaluate all sums over z with sign (-1)^popcount(state & z)."""
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                a, b = values[i], values[i + step]
                values[i], values[i + step] = a + b, a - b
        step *= 2


def sectors(n, operator, margin):
    dim = 1 << n
    d = dim // 2
    by_flip = {}
    for (x, z), coefficient in operator.items():
        if x not in by_flip:
            by_flip[x] = [0] * dim
        by_flip[x][z] = coefficient
    for values in by_flip.values():
        walsh(values)
    for parity in (0, 1):
        h = [[0] * d for _ in range(d)]
        for j, row in enumerate(h):
            state = (j << 1) | (parity ^ (j.bit_count() % 2))
            for x, values in by_flip.items():
                row[j ^ (x >> 1)] = values[state]
            row[j] -= DEN * margin
        require(all(h[i][j] == h[j][i] for i in range(d) for j in range(i)), "nonsymmetric sector")
        yield h


def gram(h):
    """Construct G and check that s H - G G^T is diagonally dominant."""
    d = len(h)
    s = 8 * d * d * max(row[i] for i, row in enumerate(h))
    require(s > 0, "nonpositive scale")
    rows, diagonal = [], []
    off = [0] * d
    for i, row in enumerate(h):
        g = []
        for j, previous in enumerate(rows):
            r = s * row[j] - sum(map(mul, previous, g))
            a = (r + previous[j] // 2) // previous[j]
            g.append(a)
            error = abs(r - previous[j] * a)
            off[i] += error
            off[j] += error
        # Reserve one unit of the diagonal for rounding the factor.
        y = s * (row[i] - 1) - sum(v * v for v in g)
        require(y > 0, f"nonpositive pivot at row {i}")
        g.append(isqrt(y))
        rows.append(g)
        diagonal.append(s + y - g[-1] ** 2)
    slack = min(a - b for a, b in zip(diagonal, off))
    require(slack >= 0, "Gram residual fails diagonal dominance")
    return slack


def check(path, lo, hi, margin):
    n, x, y, a, b = read(path)
    require((lo, hi) == (x, y) and margin > 0, "wrong endpoints or margin")
    print(f"{path.name} on {n} sites with local margin {margin}")
    for endpoint, t in enumerate((x, y)):
        operator = terms(n, a, b, t, endpoint)
        for p, h in enumerate(sectors(n, operator, margin)):
            print(f"  {t}/{DEN} parity {p} minimum scaled row slack {gram(h)}", flush=True)
    size = sum(map(abs, a.values()))
    bound = Fraction(margin**2, 2 * (2 * n - 1) * size**2)
    print(f"  e >= {bound} throughout [{x}/{DEN}, {y}/{DEN}]")
    return bound


def main():
    last = 0
    for lo, hi, margin in INTERVALS:
        require(lo <= last < hi, "interval leaves a gap or does not extend coverage")
        check(HERE / f"spin_{hi}.txt", lo, hi, margin)
        last = hi
    print(f"Verified the block inequalities from 0 through {last}/{DEN}")


if __name__ == "__main__":
    main()
