#!/usr/bin/env python3
"""Check the certificates for zero energy density without Lean.

This program tests every finite statement in the proof of Theorem B with exact integers
and fractions: the matrix inequalities of Appendix A, the step between neighboring
couplings in Section 4.6 and the tables of Appendix B. It needs only the Python standard
library. It builds the inequalities from their formulas in the paper and shares nothing
with the scripts that write the Lean files except the certificates. The paper explains
why these statements prove Theorem B. That argument is not repeated here.
"""

import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from os import cpu_count
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from exact import Matrix, between, diagonal, identity  # noqa: E402
from exact import read, require, symmetric, tensor  # noqa: E402
from scales import Closed, First, check_tables  # noqa: E402
from words import BIT, Tests, at, cover, site_bond, site_changes, site_words  # noqa: E402

ENERGY = ["W062", "W058", "W047", "W032", "W016", "W000"]
NOISE = ["N062", "N043", "N000"]
UNIT = 2**44  # of all numbers in the certificates
FLIP = Matrix([{3 - x: 1} for x in range(4)], 4)  # flips two neighboring bits
EMPTY, FILLED = 12, 13  # the states of an empty word and of one with only its first bit
TOP, TARGET = Fraction(31, 500), Fraction(1, 1000)
FIRST = First(
    slope=Fraction("2.964"),
    slope2=Fraction("1.858"),
    mu=Fraction("0.005481145"),
    low=Fraction(1, 250),
    high=Fraction(15811897243, 45488878500),
    shift=Fraction(1, 500),
    start=Fraction("0.013"),
)
CLOSED = Closed(Fraction(3, 10), 4, Fraction(1, 260), Fraction(1, 50))
BETWEEN = 47  # sites between two blocks


def energy(name):
    """The energy of a filled block. Returns the constants of the certificate."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    eps = Fraction(c["u"], 4 * c["q"])
    words = site_words(c, 6, {EMPTY: 0})
    d, count = words.states, len(c["CL"])
    require(4 < count <= 40, "words are longer than 47 bits")
    e, cr, ch, d0 = (Fraction(c[key], UNIT) for key in ("E", "c", "c_hard", "d0"))
    d1 = [Fraction(x, UNIT) for x in c["d"]]
    s = [symmetric(a, UNIT) for a in c["S"]]
    soft = [symmetric(a, UNIT) for a in c["Lambda"]]
    p = [[symmetric(a, UNIT, 2, d) for a in part] for part in c["P"]]
    r = [[symmetric(a, UNIT, d, 2) for a in part] for part in c["Q"]]
    left, right, hard = ([symmetric(a, UNIT) for a in c[key]] for key in ("CL", "CR", "X"))
    one, six, h = identity(2**7), identity(2**6), site_bond(7, 5, eps)

    # In front of the block and at the ends of the chain
    total = h + d0 * one + tensor(BIT, s[0]) - tensor(s[0], BIT)
    total -= words.after_bit(p[0][0]) + words.before_bit(r[0][0])
    test(total, "in front of the block")
    total = six + s[0] - words.whole(left[0])
    for k in range(5):
        total += site_bond(6, k, eps)
    test(total, "left end")
    test(cr * six - s[2] - words.whole(right[0]), "behind the block")
    total = ch * six + site_bond(6, 5, eps) + site_bond(6, 6, eps) - s[0]
    test(total - words.whole(hard[0]), "right end")

    # Inside the block, for both pieces and both of their knots
    slope, length = [Fraction(1), Fraction(1, 4), Fraction(0)], [600, 200]
    for piece in (0, 1):
        for q in (piece, piece + 1):
            shift = d0 if q == piece else d1[piece]
            total = (slope[q] + Fraction(1, 800)) * h + (shift - (1 + e) / 800) * one
            total += Fraction(1, 400) * tensor(soft[q], FLIP)
            total -= Fraction(1, 800) * tensor(soft[q] @ soft[q], identity(4))
            total += tensor(BIT, s[q]) - tensor(s[q], BIT)
            total += Fraction(1, length[piece]) * tensor(s[piece + 1] - s[piece], BIT)
            total -= words.after_bit(p[q][0]) + words.before_bit(r[q][0])
            test(total, f"piece {piece}, knot {q}")

    # Longer words
    run = diagonal([int(i == 2 * EMPTY) for i in range(4 * d)])  # twelve empty sites
    for k in range(count):
        test(words.step(p[0][k], r[0][k], at(p[0], k + 1), at(r[0], k + 1)), f"level {k}")
        for piece in (0, 1):
            change = Fraction(1, length[piece]) * (p[piece + 1][k] - p[piece][k])
            for q in (piece, piece + 1):
                total = words.step(p[q][k] - change, r[q][k], at(p[q], k + 1), at(r[q], k + 1))
                if k == 4:
                    total += e / 800 * run
                test(total, f"level {k}, piece {piece}, knot {q}")
        test(words.close_left(left[k], r[0][k], at(left, k + 1)), f"left end, level {k}")
        test(words.close_right(right[k], p[2][k], at(right, k + 1)), f"behind, level {k}")
        test(words.close_right(hard[k], p[0][k], at(hard, k + 1)), f"right end, level {k}")
        test(left[k] + hard[k], f"short chain, level {k}")

    w = cr + (599 * d0 + 601 * d1[0] + 199 * d0 + 201 * d1[1]) / 2
    return test.number, {"eps": eps, "E": e, "d": d0, "w": w, "ch": ch}


def noise(name):
    """The cost of a localization. Returns the constants of the certificate."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    eps = Fraction(c["u"], c["D"])
    words = site_words(c, 5, {EMPTY: 0, FILLED: 1})
    d, count = words.states, len(c["P"])
    require(8 < count <= 39, "words are longer than 47 bits")
    scale, nu, gain, c1, c2 = (Fraction(c[key], UNIT) for key in ("C", "nu", "dnu", "c1", "c2"))
    require(min(scale, nu, gain) > 0, "wrong sign")
    s, sl, sr, soft, soft_right = (symmetric(c[key], UNIT) for key in ("S", "SL", "SR", "La", "Lb"))
    p = [symmetric(a, UNIT, 2, d) for a in c["P"]]
    r = [symmetric(a, UNIT, d, 2) for a in c["Q"]]
    left, right = ([symmetric(a, UNIT) for a in c[key]] for key in ("CL", "CR"))

    # The shortest words and the two ends
    total = scale * site_bond(6, 3, eps) + nu * identity(64) + tensor(BIT, s) - tensor(s, BIT)
    test(total - words.after_bit(p[0]) - words.before_bit(r[0]), "shortest words")
    total = scale * (site_bond(5, 1, eps) + site_bond(5, 2, eps)) + s + tensor(sl, BIT)
    test(total + nu * identity(32) - words.whole(left[0]), "left end")
    total = scale * site_bond(5, 3, eps) - tensor(BIT, sr) - s
    test(total - words.whole(right[0]), "right end")

    # The soft ends. The file holds CΛ and CΛ'. Λ may flip x_1 with x_2 or x_2 with x_3.
    window = [{} for _ in range(16)]
    for x, y in ((x, y) for x in range(16) for y in range(16)):
        if x & 1 == y & 1 and (x ^ y).bit_count() % 2 == 0:
            window[x][y] = soft.rows[x >> 2].get(y >> 2, 0)
    window = Matrix(window, 16, UNIT)
    sign = tensor(diagonal([1, -1]), identity(8))  # L_0
    for flip in (1, 3):  # x_0 alone and together with x_1
        other = Matrix([{x ^ flip: 1} for x in range(16)], 16)
        require(window @ other == other @ window, "Λ does not commute with the first bonds")
    require(window @ sign == sign @ window, "Λ does not commute with L_0")
    four = identity(4)
    total = scale * (site_bond(6, 1, eps) + site_bond(6, 2, eps)) + c1 * identity(64)
    total += tensor(2 * (window @ sign) - 1 / scale * (window @ window), four)
    test(total - tensor(four, sl), "soft left end")
    total = (c2 - scale) * identity(256) + tensor(sr, identity(16))
    for k in range(3, 7):
        total += scale * site_bond(8, k, eps)
    total += tensor(identity(8), 2 * tensor(soft_right, FLIP))
    total -= 1 / scale * tensor(identity(8), soft_right @ soft_right, four)
    test(total, "soft right end")

    # Longer words. At level 8 the words have 15 bits and hold a run on the bits 2, ..., 13.
    flips = symmetric(c["N"], c["D"], 2, d, 2)
    cover(words, flips, 15, site_changes(12, eps))
    runs = diagonal([int(i // 2 % d in (EMPTY, FILLED)) for i in range(4 * d)])
    for k in range(count):
        total = words.step(p[k], r[k], at(p, k + 1), at(r, k + 1))
        if k == 8:
            total += gain * runs - flips
        test(total, f"level {k}")
        test(words.close_left(left[k], r[k], at(left, k + 1)), f"left end, level {k}")
        test(words.close_right(right[k], p[k], at(right, k + 1)), f"right end, level {k}")
    return test.number, {"eps": eps, "C": scale, "nu": nu, "delta": gain, "c": 10 * nu + c1 + c2}


def join_energy(certificates):
    """The constants of the tables hold at all couplings between two neighbors.

    The average of two certificates loses t(1-t)η² for every bond, times at most 801/800.
    """
    top = certificates[0]
    e, d = top["E"], top["d"]
    w1 = top["w"] + 886 * d
    w2 = top["w"] + 41 * d - 12 * top["eps"] ** 2

    def margins(a):
        """What is left in each inequality, and the number of bonds and of terms 12 ε²."""
        first = w1 - (a["w"] + 886 * a["d"])
        near = w2 - (a["w"] + 41 * a["d"] - 12 * a["eps"] ** 2)  # behind a cut at i = 799
        far = near + 799 * (d - a["d"])  # behind a cut at i = 0
        spare = a["w"] - a["ch"] - a["E"] - 5 * a["d"] - 12 * a["eps"] ** 2
        for x, bonds, squares in [(first, 1691, 0), (near, 846, 12), (far, 1645, 12)]:
            yield from ((x, bonds, squares), (x + a["E"] - e, bonds, squares))
        yield -a["ch"] - 1000 * a["d"] - TARGET, 1007, 0  # chains of 6 to 1000 bits
        yield spare, 0, 0  # the last block

    for a, b in zip(certificates, certificates[1:]):
        eta = a["eps"] - b["eps"]
        require(eta > 0 and min(a["E"], b["E"], a["d"], b["d"]) >= 0, "wrong order")
        for (x, bonds, squares), (y, _, _) in zip(margins(a), margins(b)):
            loss = (bonds * Fraction(801, 800) + squares) * eta**2
            require(between(x, y, loss), "two neighboring certificates are too far apart")
    return {"E": e, "d": d, "w1": w1, "w2": w2}


def join_noise(certificates):
    top = certificates[0]
    for a, b in zip(certificates, certificates[1:]):
        eta = a["eps"] - b["eps"]
        require(eta > 0 and a["C"] == b["C"], "wrong order")
        loss = top["C"] * eta**2
        for key, bonds in [("nu", 1), ("c", 18)]:
            require(between(top[key] - a[key], top[key] - b[key], bonds * loss), f"constant {key}")
        x, y = (top["nu"] + top["delta"] - z["nu"] - z["delta"] for z in (a, b))
        require(between(x, y, loss), "constant delta")
    return {key: top[key] for key in ("C", "nu", "delta", "c")}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=cpu_count(), help="number of processes")
    args = parser.parse_args()
    with ProcessPoolExecutor(args.jobs) as pool:
        parts = [*(pool.submit(energy, x) for x in ENERGY), *(pool.submit(noise, x) for x in NOISE)]
        total, found = 0, []
        for name, part in zip(ENERGY + NOISE, parts):
            number, constants = part.result()
            print(f"{name}: {number} matrix inequalities at ε = {constants['eps']}", flush=True)
            total += number
            found.append(constants)
        block, cost = found[: len(ENERGY)], found[len(ENERGY) :]
        for group in (block, cost):
            require(group[0]["eps"] == TOP and group[-1]["eps"] == 0, "wrong range")
        numbers = join_energy(block) | join_noise(cost)
        print(f"The averages of neighboring certificates cover 0 <= ε <= {TOP}.", flush=True)
        low = check_tables(pool, read(HERE / "tables.json.gz"), numbers, BETWEEN, FIRST, CLOSED)
    require(low >= TARGET, "the final bound is too small")
    print(f"{total} matrix inequalities and all tables are correct.")
    print(f"The square of the signed charge is at least {TARGET} for 0 < ε <= {TOP}.")


if __name__ == "__main__":
    main()
