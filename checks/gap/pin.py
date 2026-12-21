"""Check the five- and seven-bond induction certificates using integers."""

import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def semidefinite(a, name):
    """Check a zero first row and positive leading minors on its complement."""
    n = len(a)
    require(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), name)
    require(not any(a[0]), name + " does not annihilate the vacuum")
    # Bareiss elimination. The pivot is the next leading principal minor.
    last = 1
    for k in range(1, n):
        pivot = a[k][k]
        require(pivot > 0, f"{name}, nonpositive pivot {k}")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(pivot * a[i][j] - a[i][k] * a[k][j], last)
                require(not rem, name + " inexact division")
                a[i][j] = q
        last = pivot
    print(f"{name}: vacuum row zero and all {n-1} complementary leading minors positive")


def verify(b):
    scale = 10**8
    n = len(b)
    require(n in (32,128), "unsupported certificate")
    width = n.bit_length()-1
    g = 3 * scale // 25 if width == 5 else 991 * scale // 8000
    require(all(len(row) == n for row in b), "wrong shape")
    require(all(type(v) is int for row in b for v in row), "noninteger coefficient")
    # The oldest bond is the low bit. A set bit represents a failed test.
    base = [[-v for v in row] for row in b]
    for i in range(n):
        base[i][i] += (i & 1) * scale - (i != 0) * g
        for j in range(width-1):
            if i & (2 << j):
                mask = (1 << j) | ((1 << j) >> 1)
                base[i][i] += scale // 2
                base[i][i ^ mask] -= scale // 2
    step = [[0] * (2*n) for _ in range(2*n)]
    for i, row in enumerate(step):
        for j in range(2*n):
            if i >> width == j >> width:
                row[j] += b[i % n][j % n]
            if i % 2 == j % 2 == 0:
                row[j] -= b[i >> 1][j >> 1]
        if i >= n:
            row[i] += scale // 2 - (i == n) * g
            row[i ^ (3*n//4)] -= scale // 2
    semidefinite([row[:] for row in b], "B")
    semidefinite(base, "Base")
    semidefinite(step, "Step")


if __name__ == "__main__":
    for name in ("pin.json", "pin7.json"):
        print("Checking", name)
        verify(json.loads(Path(__file__).with_name(name).read_text()))
