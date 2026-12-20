#!/usr/bin/env python3
"""Build the large, kernel-checked finite inequalities in an isolated Lake directory."""

import os
import shutil
import subprocess
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

import block
import fit
import generate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEORY = HERE / "lean"
STEPS = [
    (9, 45840, 45900),
    (10, 45900, 45950),
    (11, 45950, 45980),
    (12, 45980, 46001),
    (12, 46001, 46004),
    (13, 46001, 46010),
]
CORE = [
    "ProofAudit",
    "Batch",
    "Pack",
    "BatchData",
    "Cache",
    "Fields",
    "Column",
    "Tails",
    "Moves",
    "Selection",
    "Terms",
    "Charge",
    "Bounds",
    "Entries",
    "Symm",
    "Sound",
]


def hash_file(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def identity(extra):
    h = sha256()
    for path in sorted(extra):
        h.update(path.name.encode())
        h.update(hash_file(path).encode())
    return h.hexdigest()


class Build:
    def __init__(self, args):
        self.args = args
        self.out = ROOT / ".lake" / "spin"
        self.out.mkdir(parents=True, exist_ok=True)
        self.obj = self.out / "out"
        self.obj.mkdir(exist_ok=True)
        self.env = os.environ.copy()
        if not self.env.get("LEAN_PATH"):
            raise SystemExit("Run this script with lake env after lake build.")
        paths = [self.obj] + [
            Path(p).resolve() for p in self.env["LEAN_PATH"].split(os.pathsep) if p
        ]
        self.env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        self.env["LEAN_NUM_THREADS"] = "1"
        self.lean = os.environ.get("LEAN") or shutil.which("lean")
        if not self.lean:
            raise SystemExit("Lean executable missing")
        version = subprocess.check_output([self.lean, "--version"], text=True).strip()
        print(version, flush=True)
        # A resume is allowed only for an unchanged compiler, project and input files.
        files = [
            *THEORY.glob("*.lean"),
            *HERE.glob("*.py"),
            HERE / "gram_dot.cpp",
            HERE / "Paper.lean",
            ROOT / "lean-toolchain",
            ROOT / "lake-manifest.json",
            *ROOT.glob("Kitaev/**/*.lean"),
        ]
        self.key = version + "\n" + identity(files)

    def build(self, module):
        src = self.out / f"{module}.lean"
        obj = self.obj / f"{module}.olean"
        stamp = self.obj / f"{module}.done"
        log = self.out / f"{module}.log"
        key = self.key + "\n" + hash_file(src) + "\n"
        if (
            self.args.resume
            and module not in {"Paper", "Bound46004", "Bound46010"}
            and stamp.exists()
            and obj.exists()
            and stamp.read_text() == key + hash_file(obj)
        ):
            print("Reusing", module, flush=True)
            return
        stamp.unlink(missing_ok=True)
        print("Checking", module, flush=True)
        with log.open("w") as f:
            task = subprocess.run(
                [self.lean, "-j1", "-o", str(obj), src.name],
                check=False,
                cwd=self.out,
                env=self.env,
                stdout=f,
                stderr=subprocess.STDOUT,
            )
        if task.returncode or log.stat().st_size:
            print(log.read_text(), end="", flush=True)
        task.check_returncode()
        stamp.write_text(key + hash_file(obj))

    def data(self, m, lo, hi):
        cert = HERE / f"block_{hi}.txt.gz"
        with block.stream(cert) as f:
            block.require(
                tuple(map(int, f.readline().split())) == (m, 100000, lo, hi), "wrong header"
            )
        self.key += "\n" + identity(block.pieces(cert))
        folder = self.out / f"data{hi}"
        stamp = self.out / f"data{hi}.done"
        files = [folder / (n + ".bin") for n in ("d", "s", "loB", "loG", "hiB", "hiG")]
        if (
            self.args.resume
            and stamp.exists()
            and all(p.is_file() for p in files)
            and stamp.read_text() == self.key + "\n" + identity(files)
        ):
            return
        stamp.unlink(missing_ok=True)
        fit.generate(cert, folder, fast=not self.args.pure)
        stamp.write_text(self.key + "\n" + identity(files))

    def run(self):
        for mod in CORE:
            src = THEORY / (mod + ".lean")
            shutil.copyfile(src, self.out / src.name)
            self.build(mod)
        for m, lo, hi in STEPS:
            # The last two certificates share a left endpoint. Bound46010
            # extends the paper directly, without the intermediate test at 46004.
            if hi == 46004 and self.args.through == 46010:
                continue
            self.data(m, lo, hi)
            generate.write_modules(self.out, m, lo, hi)
            self.build(f"BatchW{hi}")
            self.build(f"Layout{hi}")
            self.build(f"Witness{hi}")
            for side in ("Lo", "Hi"):
                self.build(f"Batch{side}{hi}")
                # Later rows of a triangular factor take longer. Start those first.
                jobs = [f"Test{side}{hi}Part{i}" for i in reversed(range((1 << m) // 256))]
                with ThreadPoolExecutor(max_workers=self.args.jobs) as pool:
                    list(pool.map(self.build, jobs))
                self.build(f"Test{side}{hi}")
            if hi == STEPS[0][-1]:
                shutil.copyfile(THEORY / "Reject.lean", self.out / "Reject.lean")
                self.build("Reject")
            self.build(f"Interval{hi}")
            if hi >= 46001:
                # Recheck the named conclusions and their axioms, including on resume.
                src = HERE / "Paper.lean" if hi == 46001 else THEORY / f"Bound{hi}.lean"
                shutil.copyfile(src, self.out / src.name)
                self.build(src.stem)
            if hi == self.args.through:
                break
        if self.args.through >= 46001:
            print("Spin proof and axiom audit complete through", self.args.through, "/ 100000.")
        else:
            print("Interval checks complete through", self.args.through, "/ 100000.")


def main():
    parser = ArgumentParser(description=__doc__)
    choices = [t for _, _, t in STEPS]
    target_args = parser.add_mutually_exclusive_group()
    target_args.add_argument(
        "--through",
        type=int,
        choices=choices,
        default=46001,
        help="stop after this endpoint numerator (default 46001)",
    )
    target_args.add_argument(
        "--paper",
        dest="through",
        action="store_const",
        const=46001,
        help="check the paper's bound p > 0.46 using blocks of at most fourteen sites",
    )
    parser.add_argument(
        "--pure", action="store_true", help="use only Python to prepare Gram columns"
    )
    parser.add_argument(
        "--jobs", type=int, default=1, help="number of simultaneous single-thread Lean row checks"
    )
    parser.add_argument(
        "--resume", action="store_true", help="reuse matching objects from a previous local run"
    )
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    Build(args).run()


if __name__ == "__main__":
    main()
