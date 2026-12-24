#!/usr/bin/env python3
"""Check the certificates for the uniform gap without Lean.

This program tests the certificates behind Theorem 5 with exact integers and fractions:
the matrix inequalities of Appendix C, the step between neighboring couplings and the
tables for chains with a domain wall. It needs only the Python standard library. It
builds the inequalities from their formulas in the paper and shares nothing with the
scripts that write the Lean files except the certificates. The paper explains how they
prove Theorem C and Theorem 5. That argument is not repeated here.
"""

import sys
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import lcm
from os import cpu_count
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from exact import Matrix, assemble, between, diagonal, identity  # noqa: E402
from exact import read, require, symmetric, tensor  # noqa: E402
from scales import Closed, First, check_tables  # noqa: E402
from words import BIT, Tests, Words, at, cover  # noqa: E402
from words import site_bond, site_changes, site_words, spin_bond  # noqa: E402

ENERGY = ["W0620", "W0580", "W0525", "W0470", "W0400", "W0325", "W0245", "W0165", "W0000"]
NOISE = ["N0620", "N0530", "N0430", "N0200", "N0000"]
RING = ["R0620", "R0525", "R0400", "R0220", "R0000"]
COUNT = ["I0620", "I0350", "I0000"]
UNIT = 2**44  # of all numbers in the certificates
TOP = Fraction(31, 500)  # the largest ε
WALL = Fraction(239, 5000)  # the bound of Theorem C
DELTA, BOTH = Fraction("0.0244"), Fraction("0.0475")  # bounds for δ - 15ε² and δ + 3ν - 15ε²
ENDS = [(s, t) for s in (0, 1) for t in (0, 1)]  # the first and the last bit of a word
FLIP = Matrix([{1: 1}, {0: 1}], 2)

# The constants of Section 5.2
NUMBERS = {
    "E": Fraction("0.5465"),
    "w1": Fraction("0.1235"),
    "w2": Fraction("0.0403"),
    "d": Fraction("4.556e-5"),
    "nu": Fraction("0.0083"),
    "delta": Fraction("0.0752"),
    "c": Fraction("10.45"),
    "C": Fraction(24),
}
FIRST = First(
    slope=Fraction("3.119"),
    slope2=Fraction("1.937"),
    mu=Fraction("0.005871586"),
    low=Fraction(1, 1000),
    high=Fraction(1003119, 3119000),
    shift=Fraction(-1, 1000),
    start=Fraction("0.011"),
)
CLOSED = Closed(Fraction(7, 25), 5, Fraction(1, 1220), Fraction(1, 195))
BETWEEN = 21  # spins between two blocks


def corners(spins):
    """The words of a given length, sorted by their first and their last spin."""
    inner = range(0, 1 << spins - 1, 2)
    return [[s + x + (t << spins - 1) for x in inner] for s, t in ENDS]


def starting(spins):
    """The words of a given length, sorted by their first spin."""
    return [range(s, 1 << spins, 2) for s in (0, 1)]


class Chain(Words):
    """States on words of spins. Each belongs to one value of the first and of the last spin.

    A site is filled if its two spins differ. The files describe words of sites. There the
    first ten states live on words with an even number of filled sites and the others on
    words with an odd number. The state a on words that begin with the spin s has the
    number s + 2a here.
    """

    def __init__(self, c, sites, single):
        n = len(c["U"])
        pairs = [(s, a) for a in range(n) for s in (0, 1)]
        odd = [int(a >= 10) for a in range(n)]
        d, full = 2 * n, (1 << sites) - 1
        old = [(t, o) for t in (0, 1) for o in range(n)]
        first = [
            {x: c["U"][a][(x ^ x >> 1) & full] for x in range(s, 2 << sites, 2)} for s, a in pairs
        ]
        # A new site between the spins s and t is filled if they differ.
        right = [
            {s + 2 * o + d * t: c["R"][a][s ^ odd[o] ^ t][o] for t, o in old} for s, a in pairs
        ]
        left = [{s + 2 * (t + 2 * o): c["L"][a][s ^ t][o] for t, o in old} for s, a in pairs]
        super().__init__(
            Matrix(first, 2 << sites, 2 ** (16 * sites)),
            Matrix(right, 2 * d, 2**16),
            Matrix(left, 2 * d, 2**16),
            single,
        )
        last = [s ^ odd[a] for s, a in pairs]
        for i in range(d):
            require(all(x >> sites == last[i] for x, y in first[i].items() if y), "last spin")
            require(all(j // d == last[i] for j, y in right[i].items() if y), "last spin")
        starts = [[s + 2 * a for a in range(n)] for s in (0, 1)]
        stops = [[s + 2 * a for s in (0, 1) for a in range(n) if s ^ odd[a] == t] for t in (0, 1)]
        self.starts, self.stops = starts, stops
        # Matrices on (first spin, state), on (state, last spin) and on all three
        self.p_places = [[s + 2 * i for i in stops[t]] for s, t in ENDS]
        self.r_places = [[i + d * t for i in starts[s]] for s, t in ENDS]
        self.places = [[s + 2 * i + 2 * d * t for i in range(d)] for s, t in ENDS]
        self.left_places = [[i + d * t for t in (0, 1) for i in starts[s]] for s in (0, 1)]
        self.right_places = [[s + 2 * i for i in range(d)] for s in (0, 1)]


def energy(name):
    """The energy of a filled block. Returns the constants of the certificate."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    eps, empty, factor = Fraction(c["u"], c["D"]), 18, Fraction(23, 25)
    words = Chain(c, 6, {empty: 0})
    d, count = words.states, len(c["CL"])
    require(count == 16, "wrong number of levels")
    e, cr, ch, d0 = (Fraction(c[key], UNIT) for key in ("E", "c", "c_hard", "d0"))
    d1 = [Fraction(x, UNIT) for x in c["d"]]
    s = [assemble(a, UNIT, corners(7), 128) for a in c["S"]]
    soft = [assemble(a, UNIT, corners(6), 64) for a in c["Lambda"]]
    p = [[assemble(a, UNIT, words.p_places, 2 * d) for a in part] for part in c["P"]]
    r = [[assemble(a, UNIT, words.r_places, 2 * d) for a in part] for part in c["Q"]]
    left = [assemble([a], UNIT, words.starts[:1], d) for a in c["CL"]]  # t_0 = 1
    right = [assemble(a, UNIT, words.starts, d) for a in c["CR"]]
    hard = [assemble([a], UNIT, words.stops[1:], d) for a in c["X"]]  # t_m = -1
    one, seven, h = identity(256), identity(128), spin_bond(8, 5, eps)

    # In front of the block and at the ends of the chain
    total = h + d0 * one + tensor(BIT, s[0]) - tensor(s[0], BIT)
    total -= words.after_bit(p[0][0]) + words.before_bit(r[0][0])
    test(total, "in front of the block", corners(8))
    total = s[0] - words.whole(left[0])
    for k in range(5):
        total += spin_bond(7, k, eps)
    test(total, "left end", starting(7)[:1])
    test(cr * seven - s[2] - words.whole(right[0]), "behind the block", starting(7))
    total = ch * seven + spin_bond(7, 5, eps, square=True) + spin_bond(7, 6, eps, square=True)
    test(total - s[0] - words.whole(hard[0]), "right end", [range(64, 128)])

    # Inside the block, for both pieces and both of their knots
    slope, length = [Fraction(1), Fraction(1, 4), Fraction(0)], [600, 200]
    for piece in (0, 1):
        for q in (piece, piece + 1):
            shift = d0 if q == piece else d1[piece]
            total = (slope[q] + Fraction(1, 800)) * h + (shift - e / 800) * one
            total += Fraction(1, 400) * tensor(soft[q], FLIP, BIT)
            total -= Fraction(1, 800) * tensor(soft[q] @ soft[q], identity(4))
            total += tensor(BIT, s[q]) - tensor(s[q], BIT)
            total += Fraction(1, length[piece]) * tensor(s[piece + 1] - s[piece], BIT)
            total -= words.after_bit(p[q][0]) + words.before_bit(r[q][0])
            test(total, f"piece {piece}, knot {q}", corners(8))

    # Longer words
    run = diagonal([int(i == 2 * empty) for i in range(4 * d)])  # thirteen spins 1
    ending = [[s + 2 * i for i in words.stops[1] for s in (0, 1)]]
    both = [[i for i in words.stops[1] if i in words.starts[0]]]
    for k in range(count):
        n = k + 1
        total = words.step(p[0][k], r[0][k], at(p[0], n, factor), at(r[0], n, factor))
        test(total, f"level {k}", words.places)
        for piece in (0, 1):
            change = Fraction(1, length[piece]) * (p[piece + 1][k] - p[piece][k])
            for q in (piece, piece + 1):
                after = at(p[q], n, factor), at(r[q], n, factor)
                total = words.step(p[q][k] - change, r[q][k], *after)
                if k == 4:
                    total += e / 800 * run
                test(total, f"level {k}, piece {piece}, knot {q}", words.places)
        for q in range(3 if k == count - 1 else 1):
            total = words.close_left(left[k], r[q][k], at(left, n, factor))
            test(total, f"left end, level {k}, knot {q}", words.left_places[:1])
        total = words.close_right(right[k], p[2][k], at(right, n, factor))
        test(total, f"behind, level {k}", words.right_places)
        total = words.close_right(hard[k], p[0][k], at(hard, n, factor))
        test(total, f"right end, level {k}", ending)
        test(left[k] + hard[k], f"short chain, level {k}", both)
    test(left[-1] + right[-1], "both closings", words.starts[:1])

    w = cr + (599 * d0 + 601 * d1[0] + 199 * d0 + 201 * d1[1]) / 2
    return test.number, {"eps": eps, "E": e, "d": d0, "w": w, "ch": ch}


def spin_changes(length, eps):
    """The entries of T for a run t_2 = ... = t_{length+1} = 1 in length + 3 spins.

    A bond J_k flips a spin of the run for k = 1, ..., length. The entry is g - L_{k-1}.
    """
    for x in (a | b << length + 2 for a in range(4) for b in (0, 1)):
        for k in range(1, length + 1):
            yield x, x ^ 2 << k, eps + 2 * ((x >> k - 1 ^ x >> k) & 1)


def smallest(words, bits, changes):
    """A matrix on (first spin, state, last spin) that has these entries on words.

    For each word it uses the only state without negative entries that has the value 1
    there. The function `cover` proves that this gives large enough entries.
    """
    d, good, last = words.states, words.nonnegative(), bits - 1
    rows = [{} for _ in range(4 * d)]

    def index(word):
        v = words.vector((word & (1 << last) - 1) >> 1, bits - 2)
        states = [i for i in good if v[i] == 1]
        require(len(states) == 1, "the state of a word is not unique")
        return (word & 1) + 2 * states[0] + 2 * d * (word >> last)

    for x, y, size in changes:
        i, j = index(x), index(y)
        rows[i][j] = rows[j][i] = max(size, rows[i].get(j, 0))
    unit = lcm(*(x.denominator for row in rows for x in row.values()))
    return Matrix([{j: int(x * unit) for j, x in row.items()} for row in rows], 4 * d, unit)


def noise(name):
    """The cost of a localization on a chain. Returns the constants of the certificate."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    eps, scale, factor = Fraction(c["u"], c["D"]), NUMBERS["C"], Fraction(9, 10)
    single = {12: 0, 33: 1}  # all spins are 1, except perhaps the first
    words = Chain(c, 5, single)
    d, count = words.states, len(c["P"])
    require(count == 25, "wrong number of levels")
    nu, gain, c0, c1, c2 = (Fraction(c[key], UNIT) for key in ("nu", "dnu", "c0", "c1", "c2"))
    require(min(nu, gain) >= 0, "wrong sign")
    s = assemble(c["S"], UNIT, corners(6), 64)
    sl, sr = (assemble(c[key], UNIT, corners(5), 32) for key in ("SL", "SR"))
    soft, soft_right = symmetric(c["La"], UNIT), assemble(c["Lb"], UNIT, corners(4), 16)
    p = [assemble(a, UNIT, words.p_places, 2 * d) for a in c["P"]]
    r = [assemble(a, UNIT, words.r_places, 2 * d) for a in c["Q"]]
    left, right = ([assemble(a, UNIT, words.starts, d) for a in c[key]] for key in ("CL", "CR"))

    # The shortest words and the two ends. Here S_l = sl ⊗ 1 and S_r = 1 ⊗ sr.
    total = scale * spin_bond(7, 3, eps) + nu * identity(128) + tensor(BIT, s) - tensor(s, BIT)
    total -= words.after_bit(p[0]) + words.before_bit(r[0])
    test(total, "shortest words", corners(7))
    total = scale * (spin_bond(6, 1, eps) + spin_bond(6, 2, eps)) + s + tensor(sl, BIT)
    test(total + c0 * identity(64) - words.whole(left[0]), "left end", starting(6))
    total = scale * spin_bond(6, 3, eps) - tensor(BIT, sr) - s
    test(total - words.whole(right[0]), "right end", starting(6))

    # The soft ends. The file holds 24Λ and 24Λ'. A spin that no matrix contains is left out.
    four, eight = identity(4), identity(8)
    total = scale * (spin_bond(7, 1, eps) + spin_bond(7, 2, eps)) + c1 * identity(128)
    total += 2 * tensor(diagonal([1, -1, -1, 1]), soft, four)  # L_0 = t_0 t_1
    total -= 1 / scale * tensor(four, soft @ soft, four)
    test(total - tensor(four, sl), "soft left end", corners(7))
    total = (c2 - scale) * identity(256) + tensor(sr, eight)
    for k in range(3, 7):
        total += scale * spin_bond(8, k, eps)
    total += 2 * tensor(eight, soft_right, FLIP)
    total -= 1 / scale * tensor(eight, soft_right @ soft_right, BIT)
    test(total, "soft right end", starting(8))

    # Longer words. At level 8 they have 16 spins and hold a run on the spins 2, ..., 14.
    changes = list(spin_changes(13, eps))
    flips = smallest(words, 16, changes)
    cover(words, flips, 16, changes)
    runs = diagonal([int(i // 2 % d in single) for i in range(4 * d)])
    for k in range(count):
        n = k + 1
        total = words.step(p[k], r[k], at(p, n, factor), at(r, n, factor))
        if k == 8:
            total += gain * runs - flips
        test(total, f"level {k}", words.places)
        total = words.close_left(left[k], r[k], at(left, n, factor))
        test(total, f"left end, level {k}", words.left_places)
        total = words.close_right(right[k], p[k], at(right, n, factor))
        test(total, f"right end, level {k}", words.right_places)
    test(left[-1] + right[-1], "both closings", words.starts)
    return test.number, {"eps": eps, "nu": nu, "delta": gain, "c": c0 + c1 + c2 + 9 * nu}


def ring_parts(c, scale, constant, words, levels):
    """The first inequality for a ring and the matrices of all levels."""
    d, eps = words.states, Fraction(c["u"], c["D"])
    require(len(c["P"]) == levels and Fraction(c["C"], UNIT) == scale, "wrong certificate")
    s = symmetric(c["S"], UNIT)
    p = [symmetric(a, UNIT, 2, d) for a in c["P"]]
    r = [symmetric(a, UNIT, d, 2) for a in c["Q"]]
    total = scale * site_bond(6, 3, eps) + constant * identity(64)
    total += tensor(BIT, s) - tensor(s, BIT) - words.after_bit(p[0]) - words.before_bit(r[0])
    return total, p, r


def ring_noise(name):
    """The cost of a localization on a ring, eq. (23)."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    single = {12: 0, 13: 1}  # all sites are empty, except perhaps the first
    words = site_words(c, 5, single)
    d, eps = words.states, Fraction(c["u"], c["D"])
    nu, gain = Fraction(c["nu"], UNIT), Fraction(c["dnu"], UNIT)
    total, p, r = ring_parts(c, 70, nu, words, 39)
    test(total, "shortest words")
    # At level 12 the words have 19 sites and hold a run on the sites 2, ..., 17.
    flips = symmetric(c["N"], c["D"], 2, d, 2)
    cover(words, flips, 19, site_changes(16, eps))
    runs = diagonal([int(i // 2 % d in single) for i in range(4 * d)])
    for k in range(39):
        total = words.step(p[k], r[k], at(p, k + 1), at(r, k + 1))
        if k == 12:
            total += gain * runs - flips
        test(total, f"level {k}")
    return test.number, {"eps": eps, "nu": nu, "delta": gain}


def ring_runs(name):
    """A state of low energy has many runs of one of two kinds, eq. (24)."""
    c, test = read(HERE / f"{name}.json.gz"), Tests(name)
    empty, even, odd = 12, 13, 14
    words = site_words(c, 5, {empty: 0})
    d, eps, theta = words.states, Fraction(c["u"], c["D"]), Fraction(c["theta"], UNIT)
    # Two states are constant on the words of one parity. Their value is a^n on n sites.
    a = Fraction(46341, 2**16)
    for state, other, parity in [(even, odd, 0), (odd, even, 1)]:
        for x in range(32):
            wanted = a**5 if x.bit_count() % 2 == parity else 0
            require(words.first.entry(state, x) == wanted, "wrong parity state")
        for j in range(2 * d):
            wanted = a if j in (state, other + d) else 0
            require(words.right.entry(state, j) == wanted, "wrong parity state")
    total, p, r = ring_parts(c, 40, -theta, words, 23)
    test(total, "shortest words")
    # At level 11 the sites 1, ..., 16 of the words can be empty. At level 12 the matrix B'
    # has the entry 2^-16 between words whose sites 1, ..., 17 have the same parity.
    size = Fraction(int(2**60 / (2**16 * a**34)), 2**60)  # rounded down
    runs = diagonal([int(i // 2 % d == empty) for i in range(4 * d)])
    same = diagonal([int(i // 2 % d in (even, odd)) for i in range(4 * d)])
    for k in range(23):
        total = words.step(p[k], r[k], at(p, k + 1), at(r, k + 1))
        if k == 11:
            total += runs
        if k == 12:
            total += size * same
        test(total, f"level {k}")
    return test.number, {"eps": eps, "theta": theta}


def neighbors(certificates, margins):
    """The averages of two neighboring certificates satisfy all inequalities in `margins`.

    An average with the weights 1-t and t loses t(1-t)η² for every bond, where η is the
    distance of the two couplings. The function `margins` gives what is left in each
    inequality and the number of bonds that enter.
    """
    require(certificates[0]["eps"] == TOP and certificates[-1]["eps"] == 0, "wrong range")
    for a, b in zip(certificates, certificates[1:]):
        eta = a["eps"] - b["eps"]
        require(eta > 0, "wrong order")
        for (label, x, bonds), (_, y, _) in zip(margins(a), margins(b)):
            require(between(x, y, bonds * eta**2), f"{label} between neighboring couplings")


def energy_margins(a):
    """The inequalities for the energy of a filled block.

    They may be multiplied by E divided by the energy of the certificate, a factor below
    one. In a block a bond has the weight 801/800 at most.
    """
    e, w1, w2, d = (NUMBERS[key] for key in ("E", "w1", "w2", "d"))
    square, bond = 12 * a["eps"] ** 2, Fraction(801, 800)
    yield "energy", a["E"] - e, 0
    yield "slope", a["d"], 0
    yield "left end", w1 * a["E"] - e * (a["w"] + 835 * a["d"]), e * 1640 * bond
    # Behind a cut at the position i = 799 or i = 0
    yield "last cut", w2 * a["E"] - e * (a["w"] + 15 * a["d"] - square), e * (820 * bond + 12)
    x = (w2 + 799 * d) * a["E"] - e * (a["w"] + 814 * a["d"] - square)
    yield "first cut", x, e * (1619 * bond + 12)
    yield "last block", a["w"] - a["ch"] - a["E"] - 4 * a["d"], 0
    yield "short chains", -a["ch"] - 993 * a["d"] - Fraction(1, 10), 1000 * bond  # m <= 999


def noise_margins(a):
    scale, nu, delta, c = (NUMBERS[key] for key in ("C", "nu", "delta", "c"))
    yield "nu", nu - a["nu"], scale
    yield "nu + delta", nu + delta - a["nu"] - a["delta"], scale
    yield "c", c - a["c"], 18 * scale


def ring_noise_margins(a):
    """The bounds for δ and δ + 3ν behind eq. (23)."""
    rest = 15 * a["eps"] ** 2 - a["delta"]
    yield "delta", rest + DELTA, 15
    yield "delta + 3 nu", rest + BOTH - 3 * a["nu"], 15 + 3 * 70


def ring_runs_margins(a):
    yield "theta", a["theta"] - Fraction(9, 10), 40


def window(size, low, high, root):
    """No eigenvalue ℰ of a ring with N >= size sites satisfies low < ℰ <= high.

    This is eq. (27) with λ = 2ℰ/α² and with the number `root` instead of its square root.
    """
    top = 2 * high * (2 + TOP) ** 2  # the largest λ
    runs = Fraction(9, 10) - 40 * top / size - root
    require(root**2 >= 384 / (low * size) and runs >= Fraction(2, 3), "few runs")
    rest = WALL - DELTA
    require((rest - top) * runs > Fraction(2, 3) * (BOTH - DELTA) + 140 * top / size, "window")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=cpu_count(), help="number of processes")
    args = parser.parse_args()
    kinds = [
        (energy, ENERGY, energy_margins),
        (noise, NOISE, noise_margins),
        (ring_noise, RING, ring_noise_margins),
        (ring_runs, COUNT, ring_runs_margins),
    ]
    with ProcessPoolExecutor(args.jobs) as pool:
        parts = [[pool.submit(check, name) for name in names] for check, names, _ in kinds]
        total = 0
        for (_, names, margins), group in zip(kinds, parts):
            found = []
            for name, part in zip(names, group):
                number, constants = part.result()
                print(f"{name}: {number} matrix inequalities at ε = {constants['eps']}", flush=True)
                total += number
                found.append(constants)
            neighbors(found, margins)
        print(f"The averages of neighboring certificates cover 0 <= ε <= {TOP}.", flush=True)
        low = check_tables(pool, read(HERE / "tables.json.gz"), NUMBERS, BETWEEN, FIRST, CLOSED)
    require(min(low, Fraction(1, 10) - 6 * TOP**2) >= WALL, "the bound for chains is too small")
    print(f"{total} matrix inequalities and all tables are correct.")
    print(f"A domain wall costs at least {WALL} for 0 < ε <= {TOP}.")
    unit = Fraction(1, 10**5)
    window(10**9, 2 * unit, 35 * unit, Fraction("0.139"))
    window(10**9, 35 * unit, 62 * unit, Fraction("0.034"))
    print("Rings with 10^9 sites or more have no eigenvalue between 0.00002 and 0.00062.")


if __name__ == "__main__":
    main()
