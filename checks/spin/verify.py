#!/usr/bin/env python3
"""Check the full chain of finite inequalities and their overlaps."""

import os
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from shutil import copyfileobj
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

import block
import check

HERE = Path(__file__).resolve().parent
BASE = Fraction(0)
TARGET = Fraction(46010, 100000)
EXTENDED = Fraction(46010005, 100000000)
# The interval ending at 45860 overlaps the first reduced certificate.
REDUCED = {45900: 2800, 45950: 2800, 45980: 2800, 46001: 2800, 46004: 2800, 46010: 100}


def build(path):
    run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            str(HERE / "check_block.cpp"),
            "-o",
            str(path),
        ],
        check=True,
    )


def accelerated(path, exe, margin, extend=False):
    with block.stream(path) as f:
        header = f.readline()
        m, den, lo, hi = map(int, header.split())
        option = "--extend" if extend else str(margin)
        with Popen([str(exe), option], stdin=PIPE, stdout=PIPE) as proc:
            # The verifier emits a bounded report of six short lines.
            try:
                proc.stdin.write(header)
                copyfileobj(f, proc.stdin)
                proc.stdin.close()
            except BrokenPipeError:
                pass
            report = proc.stdout.read().decode("ascii")
            print(report, end="", flush=True)
            check.require(proc.wait() == 0, f"rejected certificate {path.name}")
    line = report.splitlines()[0]
    check.require(line.startswith("Witness norm at most "), "missing norm bound")
    check.require(report.splitlines()[1].endswith(f"local margin {margin}"), "incorrect margin")
    bound = int(line.split()[-1])
    check.require(bound > 0, "nonpositive norm bound")
    energy = Fraction(margin**2, 2 * (2 * (m + 2) - 1) * bound**2)
    print(f"  e >= {energy} on both endpoints and in between", flush=True)
    if extend:
        check.require((m, den, lo, hi, margin) == (13, 100000, 46001, 46010, 10),
                      "unexpected extension data")
        check.require(report.splitlines()[-1] == "Verified [46001/100000, 82818009/180000000]",
                      "missing extrapolation check")
        return Fraction(lo, den), Fraction(1801 * hi - lo, 1800 * den), energy
    return Fraction(lo, den), Fraction(hi, den), energy


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--python", action="store_true", help="use unbounded Python integers for all reduced blocks"
    )
    parser.add_argument(
        "--extra", action="store_true", help="also check the alternate full eleven-site certificate"
    )
    parser.add_argument(
        "--binary", type=Path, help="use a separately compiled copy of check_block.cpp"
    )
    parser.add_argument(
        "--margin",
        type=int,
        help="override the per-block margins with a single positive integer",
    )
    target_args = parser.add_mutually_exclusive_group()
    target_args.add_argument(
        "--extend", action="store_true",
        help="check the extended chain through 0.46010005 with the C++ verifier",
    )
    target_args.add_argument(
        "--through",
        type=int,
        choices=list(REDUCED),
        default=46001,
        help="stop at this endpoint numerator, with denominator 100000 (default 46001)",
    )
    target_args.add_argument(
        "--paper",
        dest="through",
        action="store_const",
        const=46001,
        help="check the paper's bound p > 0.46 using blocks of at most fourteen sites",
    )
    args = parser.parse_args()
    if args.extend:
        if args.python or args.margin is not None:
            parser.error("--extend uses the fixed margins and the C++ verifier")
        args.through = 46010
    if args.margin is not None and not 1 <= args.margin < 1 << 31:
        parser.error("margin must be a positive 32-bit signed integer")
    covered = BASE
    lower_bounds = []
    for lo, hi, margin in check.INTERVALS:
        src = HERE / f"spin_{hi}.txt"
        if hi == 45900:
            # The alternative encoding is an independent test. It does not
            # participate in the claimed chain or its uniform lower bound.
            if args.extra:
                check.check(src, lo, hi, margin)
            continue
        check.require(Fraction(lo, check.DEN) <= covered, "gap before " + src.name)
        lower_bounds.append(check.check(src, lo, hi, margin))
        covered = max(covered, Fraction(hi, check.DEN))
    with TemporaryDirectory() as tmp:
        if not args.python:
            if args.binary:
                exe = args.binary.resolve()
            else:
                exe = Path(tmp) / "verify"
                build(exe)
        for hi, default in REDUCED.items():
            if args.extend and hi == 46004:
                continue  # The extended block starts at 46001/100000.
            extend = args.extend and hi == 46010
            margin = default if args.margin is None else args.margin
            if extend:
                margin = 10
            path = HERE / f"block_{hi}.txt.gz"
            print("Checking", path.name, flush=True)
            a, b, energy = (
                block.verify(path, margin) if args.python else accelerated(path, exe, margin, extend)
            )
            lower_bounds.append(energy)
            check.require(b == (EXTENDED if extend else Fraction(hi, check.DEN)), "unexpected endpoint")
            check.require(a <= covered <= b, "gap in reduced certificates")
            covered = b
            if hi == args.through:
                break
    target = TARGET if args.through == max(REDUCED) else Fraction(args.through, 100000)
    if args.extend:
        target = EXTENDED
    check.require(covered == target, "incomplete coverage")
    check.require(min(lower_bounds) > 0, "energy bound is not positive")
    print(f"Uniform energy bound e >= {min(lower_bounds)}.")
    print(f"Verified the closed interval [{BASE}, {covered}] by exact integer arithmetic.")


if __name__ == "__main__":
    main()
