#!/usr/bin/env python3
"""Reproduce the sparse integer rows in PinData.lean from pin7.json."""

from argparse import ArgumentParser
from fractions import Fraction
from json import loads
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parents[1] / "Kitaev" / "Upper" / "PinData.lean"
SCALE = 10**8
BIAS = 1 << 51


def advance(a):
    """Append a bit in the low position, flipping its one or two predecessors."""
    n = len(a)
    mask = 1 if n == 2 else 3
    b = [[0] * (2*n) for _ in range(2*n)]
    for i in range(n):
        for j in range(n):
            b[2*i][2*j] = b[2*i+1][2*j+1] = a[i][j]
        b[2*i+1][2*i+1] += SCALE//2 - (12387500 if i == 0 else 0)
        b[2*i+1][2*(i ^ mask)+1] -= SCALE//2
    return b


def subtract(a, b):
    out = [row[:] for row in a]
    for i, row in enumerate(b):
        for j, x in enumerate(row):
            out[i][j] -= x
    return out


def rounded_root(x):
    """Round a nonnegative rational square root without floating point."""
    v = isqrt(x.numerator // x.denominator)
    return v + (4*x.numerator >= (2*v+1)**2*x.denominator)


def gram(a):
    # Exact elimination of 4 times the padded matrix less n I. Each
    # Cholesky entry is the signed square root of a rational number.
    n = len(a)
    r = [[Fraction(4*x - (n if i == j else 0)) for j, x in enumerate(row)]
         for i, row in enumerate(a)]
    r[0][0] += 4*64
    out = [[0]*n for _ in a]
    for k in range(n):
        pivot = r[k][k]
        if k == 0 and n == 256 and pivot == 0 and all(not x for x in r[0]):
            # The vacuum padding exactly cancels the shift here.
            continue
        if pivot <= 0:
            raise ValueError(f"Nonpositive pivot {k} in dimension {n}")
        for i in range(k, n):
            b = r[i][k]
            x = rounded_root((SCALE//2)**2*b*b / pivot)
            out[i][k] = -x if b < 0 else x
            for j in range(k+1, i+1):
                r[i][j] -= b * r[j][k] / pivot
    return out


def encode(row):
    """KitaevPacking.Data.rows uses a bitmap followed by 52-bit biased digits."""
    z = 0
    for x in reversed(row):
        if not -BIAS <= x < BIAS:
            raise ValueError("Coefficient too large")
        if x:
            z = (z << 52) + BIAS + x
    return (z << len(row)) + sum((x != 0) << i for i, x in enumerate(row))


def declaration(name, table, private=True):
    body = ",\n      ".join(str(encode(row)) for row in table)
    visibility = "private " if private else ""
    return f"{visibility}def {name} : Rows :=\n  by_elab\n    return Data.rows #[{body}]\n"


def generate(b):
    if len(b) != 128 or any(len(row) != 128 or any(type(v) is not int for v in row)
                            for row in b):
        raise ValueError("Expected 128 by 128 integer credit table")
    # pin7.json orders the oldest bond first. Lean appends at bit zero.
    rev = [int(f"{i:07b}"[::-1], 2) for i in range(128)]
    credit = [[b[i][j] for j in rev] for i in rev]
    tables = {"credit": credit}
    a = [[0, 0], [0, SCALE - 12387500]]
    for w in range(1, 8):
        tables[f"base{w}"] = a if w < 7 else subtract(a, credit)
        if w < 7:
            a = advance(a)
    tables["step"] = subtract(advance(credit), credit)
    parts = [declaration("certificate", credit, private=False)]
    parts.extend(declaration(name+"Gram", gram(table), private=(name != "credit")) for name, table in tables.items())
    return "\n".join(parts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare rows with the Lean source")
    args = parser.parse_args()
    rows = generate(loads((HERE / "pin7.json").read_text()))
    if not args.check:
        print(rows, end="")
        return
    src = MODULE.read_text()
    start = src.index("def certificate : Rows :=")
    end = src.index("\ndef credit : Table :=")
    if rows != src[start:end]:
        raise SystemExit("PinData.lean differs from the generated rows")
    print("Verified the credit table and all 9 Gram factors in PinData.lean.")


if __name__ == "__main__":
    main()
