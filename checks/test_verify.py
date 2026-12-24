#!/usr/bin/env python3
"""Change one number at a time and confirm that cut/verify.py and gap/verify.py reject it."""

import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from os import cpu_count
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from exact import read, require  # noqa: E402
from scales import Scale, check_closed, check_first, check_step  # noqa: E402


def load(folder):
    spec = spec_from_file_location(f"verify_{folder}", HERE / folder / "verify.py")
    module = sys.modules[spec.name] = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PROGRAMS = {folder: load(folder) for folder in ("cut", "gap")}
SMALL, LARGE = 2**40, 2**49  # 1/16 and 32 in units of the certificates

# A program, one of its functions, a certificate, a change and the places of changed numbers
CUT_ENERGY = ("cut", "energy", "W000")
CUT_NOISE = ("cut", "noise", "N000")
GAP_ENERGY = ("gap", "energy", "W0000")
GAP_NOISE = ("gap", "noise", "N0620")
RING_NOISE = ("gap", "ring_noise", "R0620")
RING_RUNS = ("gap", "ring_runs", "I0620")
CASES = [
    # The coupling, a word, a single entry of a tensor or of the matrix of the flips
    (CUT_ENERGY, 1, [("u",), ("U", 3, 5), ("U", 12, 0), ("R", 12, 0, 12), ("L", 2, 1, 3)]),
    (CUT_NOISE, 1, [("u",), ("U", 12, 1), ("U", 13, 1), ("N", 3, 2)]),
    (CUT_NOISE, -1, [("N", 26, 10)]),
    (GAP_ENERGY, 1, [("u",), ("U", 3, 5), ("U", 9, 0), ("R", 12, 0, 12), ("L", 2, 1, 3)]),
    (GAP_NOISE, 1, [("u",), ("U", 6, 0), ("U", 9, 3), ("L", 9, 0, 9)]),
    (RING_NOISE, 1, [("u",), ("U", 12, 0), ("L", 15, 0, 15), ("N", 3, 2)]),
    (RING_NOISE, -1, [("N", 24, 5)]),
    (RING_RUNS, 1, [("u",), ("U", 12, 0), ("U", 13, 3), ("R", 13, 1, 14)]),
    # The constants
    (CUT_ENERGY, SMALL, [("E",)]),
    (CUT_ENERGY, -SMALL, [("d0",), ("d", 0), ("d", 1), ("c",), ("c_hard",)]),
    (CUT_NOISE, -SMALL, [("nu",), ("dnu",), ("c1",), ("c2",)]),
    (GAP_ENERGY, SMALL, [("E",)]),
    (GAP_ENERGY, -SMALL, [("d0",), ("d", 0), ("d", 1), ("c",), ("c_hard",)]),
    (GAP_NOISE, -SMALL, [("nu",), ("dnu",), ("c0",), ("c1",), ("c2",)]),
    (RING_NOISE, -SMALL, [("C",), ("nu",), ("dnu",)]),
    (RING_RUNS, SMALL, [("theta",)]),
    # The matrices
    (CUT_ENERGY, LARGE, [("S", 1, 7, 0), ("Lambda", 1, 4, 0), ("P", 1, 3, 5, 0)]),
    (CUT_ENERGY, LARGE, [("Q", 1, 3, 5, 0), ("CL", 3, 5, 0), ("CR", 3, 5, 0), ("X", 3, 5, 0)]),
    (CUT_NOISE, LARGE, [("S", 3, 0), ("SL", 3, 0), ("SR", 3, 0), ("La", 3, 0), ("Lb", 3, 0)]),
    (CUT_NOISE, LARGE, [("P", 3, 9, 0), ("Q", 3, 9, 0), ("CL", 3, 9, 0), ("CR", 3, 9, 0)]),
    (GAP_ENERGY, LARGE, [("S", 1, 2, 7, 0), ("Lambda", 1, 2, 4, 0), ("P", 1, 2, 3, 5, 0)]),
    (GAP_ENERGY, LARGE, [("Q", 1, 2, 3, 5, 0), ("CL", 2, 5, 0), ("CR", 2, 0, 5, 0)]),
    (GAP_ENERGY, LARGE, [("X", 2, 5, 0), ("CL", 15, 5, 0), ("X", 15, 5, 0)]),
    (GAP_NOISE, LARGE, [("S", 0, 3, 0), ("SL", 0, 3, 0), ("SR", 0, 3, 0), ("La", 3, 0)]),
    (GAP_NOISE, LARGE, [("Lb", 0, 1, 0), ("P", 3, 3, 7, 0), ("Q", 3, 3, 7, 0)]),
    (GAP_NOISE, LARGE, [("CL", 3, 1, 7, 0), ("CR", 3, 1, 7, 0), ("CR", 24, 0, 7, 0)]),
    (RING_NOISE, LARGE, [("S", 7, 0), ("P", 5, 5, 0), ("Q", 5, 5, 0)]),
    (RING_RUNS, LARGE, [("S", 7, 0), ("P", 5, 5, 0), ("Q", 5, 5, 0)]),
]
CONSTANTS = [("E", "-0.01"), ("w2", "0.01"), ("nu", "0.002"), ("c", "3"), ("C", "4")]


def failure(check, *arguments):
    """The first statement that fails, or None."""
    try:
        return check(*arguments)
    except SystemExit as error:
        return str(error)


def certificate(case, place, amount):
    """Check a certificate with one changed number."""
    folder, kind, name = case
    program, data = PROGRAMS[folder], read(HERE / folder / f"{name}.json.gz")
    if place:
        part = data
        for step in place[:-1]:
            part = part[step]
        part[place[-1]] += amount
    program.read = lambda path: data
    result = failure(getattr(program, kind), name)
    return result if isinstance(result, str) else None


def table(folder, numbers, name, j, p, q):
    """Check the decision that bounds one table, with one entry of the table changed."""
    program, data = PROGRAMS[folder], read(HERE / folder / "tables.json.gz")
    data[name][j][p][q] += 300
    if name == "V":
        j -= 1
    if j < 0:
        return failure(check_first, data["V"][0], numbers, program.FIRST)
    three = data["V"][j], data["W"][j], data["V"][j + 1]
    scale = Scale(numbers, program.BETWEEN, j)
    return check_step(int(name == "V"), *three, data["levels"][j][:4], scale)


def constant(folder, numbers, key, amount):
    """Check the first table with a changed constant, or the closed form with a larger one."""
    program, data = PROGRAMS[folder], read(HERE / folder / "tables.json.gz")
    if key != "closed":
        numbers = numbers | {key: numbers[key] + Fraction(amount)}
        return failure(check_first, data["V"][0], numbers, program.FIRST)
    c, last, levels = Fraction(data["closed"] + amount, 2**17), data["V"][-1], len(data["W"])
    return failure(check_closed, last, numbers, program.BETWEEN, program.CLOSED, c, levels)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=cpu_count(), help="number of processes")
    args = parser.parse_args()
    cut, gap = PROGRAMS["cut"], PROGRAMS["gap"]
    with ProcessPoolExecutor(args.jobs) as pool:
        # The constants at the first and the last coupling
        ends = [pool.submit(cut.energy, x) for x in (cut.ENERGY[0], cut.ENERGY[-1])]
        ends += [pool.submit(cut.noise, x) for x in (cut.NOISE[0], cut.NOISE[-1])]
        ends += [pool.submit(gap.energy, x) for x in (gap.ENERGY[0], gap.ENERGY[-1])]
        ends += [pool.submit(gap.ring_noise, x) for x in (gap.RING[0], gap.RING[-1])]
        cases = dict.fromkeys(case for case, _, _ in CASES)
        same = [(case, pool.submit(certificate, case, None, 0)) for case in cases]
        tasks = [
            (f"{case[0]}/{case[2]} {place}", pool.submit(certificate, case, place, amount))
            for case, amount, places in CASES
            for place in places
        ]
        ends = [task.result()[1] for task in ends]
        numbers = {"cut": cut.join_energy(ends[:1]) | cut.join_noise(ends[2:3]), "gap": gap.NUMBERS}
        for folder in PROGRAMS:
            first = folder, numbers[folder]
            for place in [(name, j, 100, 60) for name in "VW" for j in (0, 4)]:
                tasks.append((f"{folder}/tables {place}", pool.submit(table, *first, *place)))
            for key, amount in [*CONSTANTS, ("closed", 60)]:
                tasks.append((f"{folder}/tables {key}", pool.submit(constant, *first, key, amount)))
        for case, task in same:
            require(task.result() is None, f"{case[2]} is rejected without a change")
        for label, task in tasks:
            require(task.result() is not None, f"a change is not noticed: {label}")
    # Couplings that are too far apart
    require(failure(cut.join_energy, ends[:2]) is not None, "distant couplings are accepted")
    require(failure(cut.join_noise, ends[2:4]) is not None, "distant couplings are accepted")
    for pair, margins in ((ends[4:6], gap.energy_margins), (ends[6:], gap.ring_noise_margins)):
        far = failure(gap.neighbors, pair, margins)
        require(far is not None, "distant couplings are accepted")
    # A window for smaller rings, a wider one and one with a smaller root
    size, low, high, root = 10**9, Fraction(35, 10**5), Fraction(62, 10**5), Fraction("0.034")
    require(failure(gap.window, size, low, high, root) is None, "the window is rejected")
    for wrong in ((10**8, low, high, root), (size, low, 2 * high, root), (size, low, high, root / 2)):
        require(failure(gap.window, *wrong) is not None, "a wrong window is accepted")
    print(f"All {len(tasks) + 7} changes are rejected.")


if __name__ == "__main__":
    main()
