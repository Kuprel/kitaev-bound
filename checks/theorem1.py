#!/usr/bin/env python3
"""Prove Theorem 1 with Lean's kernel.

The proof has three large parts. The lower part proves positive energy density on
[0, 0.4601] and uses the certificates in checks/spin. The upper part proves zero
energy density on [500/1031, 1/2] and uses those in checks/cut. The gap part proves
one energy gap for all rings on the same interval and uses those in checks/gap. This
script writes the Lean files of all parts into .lake/theorem1 and compiles them,
several at a time. Theorem1.lean joins the results and rejects any additional axiom.

Run it with `lake env` after `lake build`.
"""

import os
import re
import shutil
import subprocess
import sys
import time
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass, field
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SPIN = HERE / "spin"
CUT = HERE / "cut"
GAP = HERE / "gap"
sys.path[:0] = [str(SPIN), str(CUT), str(GAP)]

import block  # noqa: E402
import certificates  # noqa: E402
import chains  # noqa: E402
import doubling  # noqa: E402
import generate  # noqa: E402
import rings  # noqa: E402
import tables  # noqa: E402

# Reduced certificates: number of sites less two, and both ends of the interval times 10^5.
STEPS = [
    (9, 45840, 45900),
    (10, 45900, 45950),
    (11, 45950, 45980),
    (12, 45980, 46001),
    (12, 46001, 46004),
    (13, 46001, 46010),
]
# Library files of checks/spin/lean, each after the ones it imports.
CORE = """
    Batch Pack BatchData Cache Fields Column Tails Moves
    Selection Terms Charge Bounds Entries Symm Sound
""".split()
DATA = {"witness": ("d", "s"), "lo": ("loB", "loG"), "hi": ("hiB", "hiG")}


def hash_file(path):
    h = sha256()
    with path.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def imports(path):
    """The imports at the top of a Lean file."""
    with path.open() as f:
        for line in f:
            if match := re.match(r"import (\S+)", line):
                yield match[1]
            elif line.strip():
                return


@dataclass
class Job:
    name: str
    command: list
    after: list  # names of the jobs that must finish first
    inputs: list  # other files that the result depends on
    outputs: list
    again: bool = False  # repeat this job even when resuming
    key: str = field(default="", init=False)


class Build:
    """A set of files to compile. Each starts as soon as its imports are ready."""

    def __init__(self, jobs, resume):
        self.workers, self.resume = jobs, resume
        self.out = ROOT / ".lake" / "theorem1"
        self.obj = self.out / "out"
        self.obj.mkdir(parents=True, exist_ok=True)
        path = os.environ.get("LEAN_PATH")
        self.lean = os.environ.get("LEAN") or shutil.which("lean")
        if not path or not self.lean:
            raise SystemExit("Run this script with lake env after lake build.")
        paths = [self.obj, *(Path(p).resolve() for p in path.split(os.pathsep) if p)]
        self.env = {
            **os.environ,
            "LEAN_PATH": os.pathsep.join(map(str, paths)),
            "LEAN_NUM_THREADS": "1",
        }
        self.version = subprocess.check_output([self.lean, "--version"], text=True).strip()
        print(self.version, flush=True)
        self.jobs, self.running, self.library = {}, {}, {}
        self.stopped = False

    def closure(self, module):
        """Compiled files of the root library that a module needs."""
        if module not in self.library:
            path = Path(*module.split("."))
            files = {ROOT / ".lake/build/lib/lean" / path.with_suffix(".olean")}
            for name in imports(ROOT / path.with_suffix(".lean")):
                if name.startswith("Kitaev."):
                    files |= self.closure(name)
            self.library[module] = files
        return self.library[module]

    def module(self, name, after=(), inputs=(), again=False):
        """Compile name.lean, which is already in the output folder."""
        src = self.out / f"{name}.lean"
        after, inputs = list(after), [src, ROOT / "lake-manifest.json", *inputs]
        for used in imports(src):
            if used in self.jobs:
                after.append(used)
            elif used.startswith("Kitaev."):
                inputs += sorted(self.closure(used))
        obj = self.obj / f"{name}.olean"
        command = [self.lean, "-j1", "-o", str(obj), src.name]
        self.jobs[name] = Job(name, command, after, inputs, [obj], again)

    def copy(self, path, again=False):
        """Compile a Lean file kept in the repository."""
        shutil.copyfile(path, self.out / path.name)
        self.module(path.stem, again=again)

    def data(self, name, script, args, inputs, outputs):
        """Prepare binary data in a separate Python process."""
        command = [sys.executable, "-B", str(script), *map(str, args)]
        self.jobs[name] = Job(name, command, [], [script, *inputs], outputs)

    def do(self, job):
        stamp = self.obj / f"{job.name}.done"
        log = self.out / f"{job.name}.log"
        parts = [self.version, *(self.jobs[n].key for n in job.after)]
        parts += [f"{path.name} {hash_file(path)}" for path in job.inputs]
        job.key = sha256("\n".join(parts).encode()).hexdigest()

        def state():
            return "\n".join([job.key, *map(hash_file, job.outputs)])

        ready = self.resume and not job.again and stamp.exists()
        if ready and all(p.exists() for p in job.outputs) and stamp.read_text() == state():
            print("Reusing", job.name, flush=True)
            return 0, 0
        stamp.unlink(missing_ok=True)
        if self.stopped:
            raise SystemExit("Stopped.")
        with log.open("w") as f:
            task = subprocess.Popen(
                job.command, cwd=self.out, env=self.env, stdout=f, stderr=subprocess.STDOUT
            )
            self.running[job.name] = task
            _, status, usage = os.wait4(task.pid, 0)
            task.returncode = os.waitstatus_to_exitcode(status)
            del self.running[job.name]
        seconds = usage.ru_utime + usage.ru_stime
        memory = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024) / 2**30
        print(f"Checked {job.name}, {seconds:.0f} s, {memory:.1f} GiB", flush=True)
        if task.returncode or log.stat().st_size:
            print(log.read_text(), end="", flush=True)
        if task.returncode:
            raise SystemExit(f"{job.name} failed.")
        stamp.write_text(state())
        return seconds, memory

    def run(self):
        begin, seconds, memory, done = time.time(), 0, 0, set()
        depth = {}
        for name in reversed(self.jobs):  # every job is queued after the ones it needs
            depth.setdefault(name, 0)
            for used in self.jobs[name].after:
                depth[used] = max(depth.get(used, 0), depth[name] + 1)
        todo = sorted(self.jobs, key=lambda name: -depth[name])
        active = {}
        with ThreadPoolExecutor(self.workers) as pool:
            try:
                while todo or active:
                    for name in list(todo):
                        if len(active) < self.workers and done.issuperset(self.jobs[name].after):
                            todo.remove(name)
                            active[pool.submit(self.do, self.jobs[name])] = name
                    for task in wait(active, return_when=FIRST_COMPLETED).done:
                        done.add(active.pop(task))
                        used = task.result()
                        seconds, memory = seconds + used[0], max(memory, used[1])
            except BaseException:
                self.stopped = True
                for task in list(self.running.values()):
                    task.terminate()
                raise
        print(
            f"Finished {len(done)} files. Elapsed {(time.time() - begin) / 60:.0f} min,"
            f" processor time {seconds / 3600:.1f} h, largest process {memory:.1f} GiB."
        )


def lower(build, through, pure):
    """Positive density up to `through` / 10^5."""
    for name in CORE:
        build.copy(SPIN / "lean" / f"{name}.lean")
    for m, lo, hi in STEPS:
        # The last two certificates share a left endpoint, so 46010 does not need 46004.
        if hi == 46004 and through == 46010:
            continue
        cert = SPIN / f"block_{hi}.txt.gz"
        with block.stream(cert) as f:
            header = tuple(map(int, f.readline().split()))
        block.require(header == (m, 100000, lo, hi), "wrong header")
        folder = build.out / f"data{hi}"
        folder.mkdir(exist_ok=True)
        inputs = [*block.pieces(cert), SPIN / "block.py", SPIN / "gram_dot.cpp"]
        for part, files in DATA.items():
            args = [cert, folder, part, *(["--pure"] if pure else [])]
            outputs = [folder / f"{name}.bin" for name in files]
            build.data(f"data{hi}-{part}", SPIN / "fit.py", args, inputs, outputs)
        generate.write_modules(build.out, m, lo, hi)
        build.module(f"BatchW{hi}", after=[f"data{hi}-witness"])
        build.module(f"Layout{hi}")
        build.module(f"Witness{hi}")
        for side in ("Lo", "Hi"):
            build.module(f"Batch{side}{hi}", after=[f"data{hi}-{side.lower()}"])
            # Later rows of a triangular factor take longer, so those start first.
            for i in reversed(range((1 << m) // 256)):
                build.module(f"Test{side}{hi}Part{i}")
            build.module(f"Test{side}{hi}")
        if hi == STEPS[0][-1]:
            build.copy(SPIN / "lean" / "Reject.lean")
        build.module(f"Interval{hi}")
        if hi >= 46001:
            build.copy(SPIN / "lean" / f"Bound{hi}.lean", again=True)
        if hi == through:
            break


def upper(build):
    """Zero density from 500/1031 to 1/2."""
    writer = certificates.Writer(build.out)
    for name in certificates.CUT:
        certificates.cut(writer, name)
    for name in certificates.NOISE:
        certificates.noise(writer, name)
    tables.write(writer)
    for name in writer.names:
        build.module(name)
    build.copy(CUT / "lean" / "RejectCut.lean")
    build.copy(CUT / "lean" / "Zero.lean", again=True)


def gap(build):
    """One gap for all rings from 500/1031 to 1/2."""
    writer = certificates.Writer(build.out)
    for name in chains.ENERGY:
        chains.energy(writer, name)
    for name in chains.NOISE:
        chains.noise(writer, name)
    for name in rings.NOISE:
        rings.noise(writer, name)
    for name in rings.COUNT:
        rings.count(writer, name)
    doubling.write(writer)
    for name in writer.names:
        build.module(name)
    build.copy(GAP / "lean" / "RejectGap.lean")
    for name in ("ChainRange", "RingRange", "UniformGap"):
        build.copy(GAP / "lean" / f"{name}.lean", again=True)


PARTS = {"lower": lower, "upper": upper, "gap": gap}


def main():
    parser = ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--only", choices=list(PARTS), help="check one of the three parts")
    parser.add_argument(
        "--through",
        type=int,
        choices=[hi for _, _, hi in STEPS],
        default=STEPS[-1][-1],
        help="with --only lower, stop after this endpoint numerator (default 46010)",
    )
    parser.add_argument(
        "--pure", action="store_true", help="use only Python to prepare Gram columns"
    )
    parser.add_argument("--jobs", type=int, default=1, help="number of simultaneous processes")
    parser.add_argument(
        "--resume", action="store_true", help="reuse unchanged files from a previous local run"
    )
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    if args.through != STEPS[-1][-1] and args.only != "lower":
        parser.error("--through requires --only lower")
    build = Build(args.jobs, args.resume)
    build.copy(HERE / "ProofAudit.lean")
    for name in [args.only] if args.only else PARTS:
        PARTS[name](build, *((args.through, args.pure) if name == "lower" else ()))
    if not args.only:
        build.copy(HERE / "Theorem1.lean", again=True)
    build.run()


if __name__ == "__main__":
    main()
