#!/usr/bin/env python3
"""Run an illustrative search for the fourteen-site interval.

The numerical trajectory can change across linear algebra libraries. Only a
separate exact acceptance test allows the program to label a candidate verified.
"""

import argparse
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import cupy as cp
import numpy as np
import spinops
import sweep

HERE = Path(__file__).resolve().parent
SEED = HERE / "start46004.npz"
RIGHT = 0.46004


def narrow(path, left, tag):
    """Restrict an existing pair of endpoint matrices, holding its witness fixed."""
    with np.load(path, allow_pickle=False) as data:
        old, right = (float(data[key]) for key in ("lo", "hi"))
        if not old <= left < right:
            raise ValueError("invalid subinterval")
        # The search is affine in g = (1-alpha)/alpha.
        weight = (1 / left - 1 / old) / (1 / right - 1 / old)
        a, b = data["P"]
        lo, hi = data["x2"], data["x3"]
        m = int(data["m"])
        name = f"{tag}{m}.npz"
        np.savez(
            name,
            m=m,
            lo=left,
            hi=right,
            x0=data["x0"],
            x1=data["x1"],
            x2=(1 - weight) * lo + weight * hi,
            x3=hi,
            P=np.stack([(1 - weight) * a + weight * b, b]),
        )
    return name


def check_export(paths):
    """Compare the reflected search basis with equation (2) in the certificate guide."""
    with np.load(paths[-1], allow_pickle=False) as data:
        left, right = (float(data[t]) for t in ("lo", "hi"))
        matrices = data["P"]
    for alpha, target in zip((left, right), matrices, strict=True):
        u, s, b = spinops.assemble(SEED, paths, alpha)
        g = (1 - alpha) / alpha
        c = spinops.extend(s, True)
        flip = np.arange(len(s)) ^ 1
        reduced = spinops.symmetric(spinops.charge_mul(u + c, g))
        reduced += spinops.front(spinops.symmetric(s[flip]), True)
        reduced += (spinops.extend(b) - spinops.front(b)) / alpha
        err = np.max(abs(reduced - target))
        print("Reconstruction error", alpha, err, flush=True)
        if not err < 1e-9:
            raise ValueError("export and numerical basis disagree")


def search(smoke=False):
    """Each correction at size m replaces the previous correction at that size."""
    steps = {}
    left = 0.4586

    def restrict(x, tag):
        nonlocal left
        left = x
        for m, path in steps.items():
            steps[m] = narrow(path, left, tag)

    def stage(
        m, tag, pairs, rank, iters, loops, width, offset, p, nu, w, minimum, threshold, goal=6e-15
    ):
        steps[m] = sweep.improve(
            str(SEED),
            m,
            left,
            RIGHT,
            count=pairs,
            iters=1 if smoke else iters,
            prev=steps.get(m - 1),
            start=steps.get(m),
            tag=tag,
            rank=rank,
            loops=loops,
            width=width,
            offset=offset,
            p=p,
            nu=nu,
            w=w,
            reg=1e5,
            ks=4 if m <= 10 else 2,
            minstep=minimum,
            goalval=goal,
            threshold=threshold,
        )
        cp.get_default_memory_pool().free_all_blocks()

    # Small blocks are optimized on a wider interval. Keep the same shared
    # witness when restricting the two endpoint boundary matrices.
    stage(9, "a", 9104, 256, 13, 72, 256, 0.014, 0.75, 1e-8, 1.0, 3e-13, 0.008, 6e-14)
    if smoke:
        restrict(0.4595, "b")
        check_export(list(steps.values()))
        print("Numerical smoke test passed.")
        return []
    stage(10, "a", 11488, 512, 14, 120, 320, 0.018, 0.795, 1e-8, 1.0, 3e-13, 0.007, 4e-14)
    stage(11, "a", 12160, 1024, 15, 132, 264, 0.020, 0.82, 1e-9, 1.01, 2.6e-13, 0.006, 3e-14)
    restrict(0.4595, "b")
    stage(11, "c", 10816, 1024, 15, 152, 280, 0.018, 0.83, 1e-9, 1.02, 2.1e-13, 0.005)
    stage(12, "c", 13824, 1824, 21, 168, 344, 0.021, 0.86, 2e-10, 1.039, 2.25e-13, 0.003)
    restrict(0.4598, "d")
    stage(12, "e", 8400, 1640, 23, 217, 352, 0.016, 0.861, 8e-11, 1.028, 1.65e-13, 0.0025)
    restrict(0.46001, "f")
    stage(12, "g", 4936, 1512, 18, 244, 352, 0.016, 0.871, 6e-11, 1.043, 1.2e-13, 0.002)
    stage(12, "h", 1264, 1120, 22, 267, 342, 0.014, 0.887, 3e-11, 1.036, 7e-14, 0.0017)
    return list(steps.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--smoke", action="store_true", help="test one iteration, interpolation and export"
    )
    parser.add_argument("--out", type=Path, default=Path("candidate_46004.txt.gz"))
    parser.add_argument(
        "--margin", type=int, default=1, help="positive margin for the final exact test"
    )
    args = parser.parse_args()
    if not 1 <= args.margin < 1 << 31:
        parser.error("invalid margin")
    out = args.out.resolve()
    if not args.smoke and out.exists():
        parser.error(f"output already exists at {out}")
    original = Path.cwd()
    with TemporaryDirectory(prefix="spin-search-") as tmp:
        try:
            os.chdir(tmp)
            steps = search(args.smoke)
            if args.smoke:
                return
            spinops.emit(SEED, steps, out, 46001, 46004)
            print("Rounded candidate", out, flush=True)
            sys.path.insert(0, str(HERE.parent))
            import verify

            binary = Path(tmp) / "verify"
            verify.build(binary)
            verify.accelerated(out, binary, args.margin)
        finally:
            os.chdir(original)


if __name__ == "__main__":
    main()
