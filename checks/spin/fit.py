"""Prepare columns for a kernel-checked factorization."""

import ctypes as ct
import os
import subprocess
from math import isqrt
from operator import mul
from pathlib import Path
from tempfile import TemporaryDirectory

import block

BIAS = 1 << 71
SCALE = 1 << 56
RESERVE = 1 << 27
TOL = 1 << 70


def gram(a, den):
    worst = 0
    g = []
    for i, row in enumerate(a):
        x = []
        for j, prev in enumerate(g):
            r = SCALE * row[j] - sum(map(mul, x, prev))
            z = (r + prev[-1] // 2) // prev[-1]
            worst = max(worst, abs(r - z * prev[-1]))
            x.append(z)
        rem = SCALE * (row[i] - 2 * den - RESERVE) - sum(z * z for z in x)
        block.require(rem > 0, f"nonpositive pivot at {i}")
        x.append(isqrt(rem))
        g.append(x)
        worst = max(worst, rem - x[-1] ** 2)
        yield x + [0] * (len(a) - len(x))
    print("Largest absolute residual", worst, flush=True)
    block.require(worst <= TOL, "failed uniform residual test")


def write(path, rows):
    with path.open("wb") as file:
        for row in rows:
            file.write(b"".join((x + BIAS).to_bytes(9, "little") for x in row))


def optimized(matrix, den):
    """The only compiled part of the optional fast generator is a dot product."""
    n = len(matrix)
    block.require(1 <= n <= 8192, "unsupported dimension")
    with TemporaryDirectory() as tmp:
        lib = Path(tmp) / "gram_dot.so"
        src = Path(__file__).with_name("gram_dot.cpp")
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-shared",
                "-fPIC",
                str(src),
                "-o",
                str(lib),
            ],
            check=True,
        )
        dot = ct.CDLL(str(lib)).gram_dot
        dot.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_uint, ct.c_void_p]
        dot.restype = None
        packed = (ct.c_int64 * (2 * n * n))()
        pointers = [ct.addressof(packed) + 16 * i * n for i in range(n)]
        data = (ct.c_int64 * 6)()
        mask = (1 << 56) - 1
        mask64 = (1 << 64) - 1
        worst = 0
        diag = []
        for i, row in enumerate(matrix):
            start = i * 2 * n
            square = 0
            terms = []
            for j in range(i):
                dot(pointers[i], pointers[j], j, data)
                a, b, c, d, e, f = data
                product = (
                    (a & mask64)
                    + (b << 64)
                    + ((c & mask64) << 56)
                    + (d << 120)
                    + ((e & mask64) << 112)
                    + (f << 176)
                )
                r = SCALE * row[j] - product
                y = diag[j]
                z = (r + y // 2) // y
                block.require(-BIAS <= z < BIAS, "factor out of range")
                packed[start + 2 * j] = z & mask
                packed[start + 2 * j + 1] = z >> 56
                square += z * z
                worst = max(worst, abs(r - z * y))
                terms.append(z)
            rem = SCALE * (row[i] - 2 * den - RESERVE) - square
            block.require(rem > 0, f"nonpositive pivot at {i}")
            y = isqrt(rem)
            block.require(y < BIAS, "diagonal out of range")
            diag.append(y)
            worst = max(worst, rem - y * y)
            yield terms + [y] + [0] * (n - 1 - i)
        print("Largest absolute residual", worst, flush=True)
        block.require(worst <= TOL, "failed uniform residual test")


def generate(path, out, part, fast=True):
    """Write the common witness, or one boundary matrix with its Gram factor.

    The three parts do not depend on one another."""
    m, den, ends, u, s, bs = block.read(path)
    block.require(den == 100000 and 2 <= m <= 13, "unsupported block")
    d = len(u)
    # At order 8192 rescale the entire local inequality by eight to
    # accommodate the fixed diagonal reserve. Lean checks the new data.
    if m == 13:
        for matrix in (u, s, *bs):
            for row in matrix:
                row[:] = [8 * x for x in row]
    out.mkdir(exist_ok=True, parents=True)
    if part == "witness":
        matrix = block.extend(s, 1)
        for x, y in zip(matrix, u):
            for j in range(d):
                x[j] += y[j]
        write(out / "d.bin", matrix)
        write(out / "s.bin", s)
        return
    side = ("lo", "hi").index(part)
    write(out / (part + "B.bin"), bs[side])
    rows = block.reduced(u, s, bs[side], den, ends[side])
    del u, s, bs
    g = list((optimized if fast else gram)(rows, den))
    del rows
    write(out / (part + "G.bin"), zip(*g))


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("part", choices=["witness", "lo", "hi"])
    parser.add_argument("--pure", action="store_true", help="use only Python")
    args = parser.parse_args()
    generate(args.certificate, args.folder, args.part, fast=not args.pure)
