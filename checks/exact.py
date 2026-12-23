"""Exact arithmetic for cut/verify.py and gap/verify.py.

Only integers and fractions from the Python standard library are used. A matrix that
acts on several factors, for example on a bit and on a word, numbers the pair (i, j) by
i + rows * j. So the first factor, which stands for the earlier sites, varies fastest.
"""

import gzip
import json
from fractions import Fraction
from math import lcm


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


def read(path):
    with gzip.open(path, "rt") as f:
        return json.load(f)


class Matrix:
    """A matrix of fractions: rows of numerators by column, over one denominator."""

    def __init__(self, rows, width, unit=1):
        self.rows, self.width, self.unit = rows, width, unit

    def plus(self, other, sign):
        require((len(self.rows), self.width) == (len(other.rows), other.width), "wrong size")
        unit, rows = lcm(self.unit, other.unit), []
        a, b = unit // self.unit, sign * (unit // other.unit)
        for first, second in zip(self.rows, other.rows):
            row = {j: a * x for j, x in first.items()}
            for j, x in second.items():
                row[j] = row.get(j, 0) + b * x
            rows.append(row)
        return Matrix(rows, self.width, unit)

    def __add__(self, other):
        return self.plus(other, 1)

    def __sub__(self, other):
        return self.plus(other, -1)

    def __rmul__(self, factor):
        a, b = Fraction(factor).as_integer_ratio()
        rows = [{j: a * x for j, x in row.items()} for row in self.rows]
        return Matrix(rows, self.width, b * self.unit)

    def __matmul__(self, other):
        require(self.width == len(other.rows), "wrong size")
        rows = []
        for first in self.rows:
            row = {}
            for k, x in first.items():
                if x:
                    for j, y in other.rows[k].items():
                        row[j] = row.get(j, 0) + x * y
            rows.append(row)
        return Matrix(rows, other.width, self.unit * other.unit)

    def __eq__(self, other):
        return not any(x for row in (self - other).rows for x in row.values())

    def transpose(self):
        rows = [{} for _ in range(self.width)]
        for i, row in enumerate(self.rows):
            for j, x in row.items():
                rows[j][i] = x
        return Matrix(rows, len(self.rows), self.unit)

    def entry(self, i, j):
        return Fraction(self.rows[i].get(j, 0), self.unit)


def diagonal(entries):
    return Matrix([{i: x} if x else {} for i, x in enumerate(entries)], len(entries))


def identity(size):
    return diagonal([1] * size)


def tensor(*factors):
    """The tensor product. The first factor varies fastest."""
    a, *others = factors
    for b in others:
        n = a.width
        rows = [
            {i + n * j: x * y for j, y in second.items() for i, x in first.items()}
            for second in b.rows
            for first in a.rows
        ]
        a = Matrix(rows, n * b.width, a.unit * b.unit)
    return a


def pull(matrix, vectors):
    """The form `matrix` of the combinations whose coefficients are the rows of `vectors`."""
    return vectors.transpose() @ (matrix @ vectors)


def order(*sizes):
    """The indices of all tuples in the order of the files, where the last entry is fastest."""
    places, step = [0], 1
    for size in sizes:
        places = [place + step * i for place in places for i in range(size)]
        step *= size
    return places


def assemble(blocks, unit, places, size):
    """A symmetric matrix from the upper triangles of its blocks and the indices they act on."""
    require(len(blocks) == len(places), "wrong number of blocks")
    rows = [{} for _ in range(size)]
    for triangle, place in zip(blocks, places):
        require(len(triangle) == len(place), "wrong shape")
        for i, entries in enumerate(triangle):
            require(len(entries) == len(place) - i, "wrong shape")
            for j, x in enumerate(entries, i):
                rows[place[i]][place[j]] = rows[place[j]][place[i]] = x
    return Matrix(rows, size, unit)


def symmetric(triangle, unit, *sizes):
    """A symmetric matrix that acts on factors of the given sizes."""
    size = len(triangle)
    return assemble([triangle], unit, [order(*sizes) if sizes else range(size)], size)


def split(matrix, places):
    """The blocks of a matrix on disjoint sets of indices, which it must not connect."""
    owner = {i: number for number, place in enumerate(places) for i in place}
    blocks = []
    for number, place in enumerate(places):
        position, rows = {i: j for j, i in enumerate(place)}, []
        for i in place:
            row = {j: x for j, x in matrix.rows[i].items() if x and j in owner}
            require(all(owner[j] == number for j in row), "a matrix connects two blocks")
            rows.append({position[j]: x for j, x in row.items()})
        blocks.append(Matrix(rows, len(place), matrix.unit))
    return blocks


def positive(matrix):
    """Prove that a symmetric matrix M with m rows is positive semidefinite.

    This is the test of Appendix A. Start with X = 2^b M - m 2^(t+1) and subtract
    p NᵀN once for every row, with p >= 0. If all entries that remain are at most
    2^(t+1) in absolute value, then 2^b M = m 2^(t+1) + Σ p NᵀN + X >= 0, whatever the
    vectors N are. A larger b makes the test finer.
    """
    m = len(matrix.rows)
    full = [[row.get(j, 0) for j in range(m)] for row in matrix.rows]
    require(all(full[i][j] == full[j][i] for i in range(m) for j in range(i)), "not symmetric")
    if any(full[i][i] <= 0 for i in range(m)):
        return False
    size = max(full[i][i] for i in range(m)).bit_length()
    return any(eliminate(full, b, 2 * (size + b) // 3 + 1) for b in range(0, 361, 60))


def eliminate(full, b, t):
    m = len(full)
    rows = [[x << b for x in full[i][i:]] for i in range(m)]
    for i in range(m):
        rows[i][0] -= m << t + 1
    for k in range(m):
        vector = [x >> t for x in rows[k]]
        p = (1 << t) // max(m, vector[0])
        for i in range(k, m):
            factor = p * vector[i - k]
            if factor:
                rows[i] = [x - factor * y for x, y in zip(rows[i], vector[i - k :])]
        if max(map(abs, rows[k])) > 1 << t + 1:
            return False
    return True


def between(first, second, loss):
    """(1-t) first + t second >= loss t (1-t) for all 0 <= t <= 1."""
    if min(first, second) < 0:
        return False
    if loss <= 0:
        return True
    t = min(max((loss + first - second) / (2 * loss), 0), 1)
    return (1 - t) * first + t * second >= loss * t * (1 - t)
