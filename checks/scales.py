"""The tables of Appendix B, which turn the local bounds into a bound for all lengths.

A table V_j has 200 x 200 cells. The entry x of the cell (p, q) is the lower bound
v = x / 2^17 - 1/2 for all contents l in [p/200, (p+1)/200] and r in [q/200, (q+1)/200].
Entries are compared as integers. Whatever is rounded is rounded to the safe side.
"""

from fractions import Fraction
from math import ceil
from typing import NamedTuple

from exact import require

CELLS = 200
HALF = 1 << 16  # stands for zero
ENTRY = 1 << 17
FINE = 1 << 20  # unit of the weights
TURN = Fraction(6866, 10000)  # bounds the change of an angle
PI2 = Fraction(98697, 10000)  # larger than π²


class First(NamedTuple):
    """The decision of the first table and the two envelopes."""

    slope: Fraction  # λ
    slope2: Fraction  # λ'
    mu: Fraction
    low: Fraction  # X(a) = λ (a + shift), with a cut off at low and high
    high: Fraction
    shift: Fraction
    start: Fraction  # U(a) = λ' max(a - start, 0)


class Closed(NamedTuple):
    """V(l, r) >= c - strength (φ(center - l) + φ(r - center)) above the last table."""

    center: Fraction
    strength: int
    width: Fraction  # w² for the last table, 3/4 of it one level higher, and so on
    loss: Fraction  # bound for the losses at all levels together


class Scale:
    """The noise at level j: groups of n = 800 * 2^j runs."""

    def __init__(self, numbers, between_blocks, j):
        self.numbers, self.between = numbers, between_blocks
        self.n = 800 * 2**j
        self.gamma = 13 * numbers["C"] / self.n**2

    def kappa(self, a):
        nu, delta = self.numbers["nu"], self.numbers["delta"]
        extra = Fraction(self.between, 800) * (nu + delta)
        return 13 * (self.n * (nu + delta * a + extra) + self.numbers["c"]) / Fraction(self.n) ** 2


def check_first(table, numbers, first):
    """The first table, from the energy of a filled block and the cost of a localization."""
    rho, c = Fraction(13, 800**2), numbers["C"]
    lam, lam2, mu = first.slope, first.slope2, first.mu

    def x(a):
        return lam * (min(max(a, first.low), first.high) + first.shift)

    def u(a):
        return lam2 * max(a - first.start, 0)

    def weight(a):
        """s(a)², with s(a) = sin 2(arctan X(a) - arctan X(0))."""
        tangent = (x(a) - x(Fraction(0))) / (1 + x(a) * x(Fraction(0)))
        require(0 <= tangent <= 1, "the decision is not increasing")
        return (2 * tangent / (1 + tangent**2)) ** 2

    def loss(low, high):
        """An upper bound for ℓ on an interval."""
        noise = 800 * (numbers["nu"] + numbers["delta"] * high) + numbers["c"]
        rest = rho * c * (8 * rho * lam**4 + 2 * mu * lam2**2)
        return noise * (4 * rho * lam**2 / (1 + x(low) ** 2) ** 2 + mu / (1 + u(low) ** 2) + rest)

    for k in range(1, 801):
        a = Fraction(k, 800)
        require(weight(a) <= k * mu / (1 + u(a) ** 2), "the decision grows too fast")
    gamma = 4 * rho * c * lam**2 * (1 + 2 * rho * c * lam**2)
    gamma += c * mu * (1 + 2 * rho * c * lam2**2)
    e, d, w1, w2 = (numbers[key] for key in ("E", "d", "w1", "w2"))
    for p in range(CELLS):
        low, high = Fraction(p, CELLS), Fraction(p + 1, CELLS)
        weights, lost = (weight(low), weight(high)), loss(low, high)
        for q in range(CELLS):
            right = Fraction(q + 1, CELLS)
            inner = e * (1 - right) - w2 - d * (800 - (800 * low + 1) / 2)
            value = Fraction(table[p][q] - HALF, ENTRY)
            bound = weights[inner < 0] * inner - lost
            require((1 + gamma) * value <= bound, f"first table, cell {p}, {q}")
    for q in range(CELLS):  # the first block lies to the left of the chain
        value = Fraction(table[-1][q] - HALF, ENTRY)
        require(value <= e * (1 - Fraction(q + 1, CELLS)) - w1, f"first table, left end, cell {q}")
    # Both blocks lie on the same side of the chain.
    require(max(table[0][0], table[-1][-1]) <= HALF, "first table, corners")


def weights(z, w):
    """S = sin²(2 arctan((5 + 5u) / (12 - 2u))) at u = z / w cut off at ±1, as a fraction."""
    z = min(max(z, -w), w)
    a, b = 5 * (w + z), 12 * w - 2 * z
    return (2 * a * b) ** 2, (a * a + b * b) ** 2


def check_step(side, old, middle, new, setting, scale):
    """One of the two decisions between a table and the next, for all triples of cells.

    With side 0 the cells p, s belong to r_1, r_2 and the middle table is bounded. With
    side 1 they belong to l_1, l_2 and the new table is bounded.
    """
    t_left, w_left, t_right, w_right = setting
    beta_left, beta_right = (
        Fraction(5, 4) * TURN * Fraction(800, w) ** 2 * scale.gamma for w in (w_left, w_right)
    )
    t, w = (t_left, w_left) if side else (t_right, w_right)
    factor = TURN * Fraction(800, w) ** 2 * (1 + beta_right if side else 1)
    grow = (1 + beta_left) * (1 + beta_right) if side else 1
    costs = [
        factor * scale.kappa(Fraction(p + 1, CELLS)) * ENTRY * FINE for p in range(CELLS)
    ]
    full, quarter = [ceil(x) for x in costs], [ceil(x / 4) for x in costs]
    if side:
        result, other = new, middle  # rows
    else:
        result, other = list(zip(*middle)), list(zip(*old))  # columns
    goal = [[ceil(FINE * grow * (x - HALF)) for x in row] for row in result]
    other = [[x - HALF for x in row] for row in other]
    for p in range(CELLS):
        for s in range(CELLS):
            # z in units of 1/800 is largest for a large first and a small second content.
            means = {(p + s) // 2, (p + s + 1) // 2}
            corners = [(4 * p, 4 * s + 4), (4 * p + 4, 4 * s)]
            if side:
                z = [2 * t - b - max(2 * t - (a + b) // 2, 0) for a, b in corners]
                rest, cost = other[s], full[s] + quarter[p]
            else:
                z = [a - 2 * t - max((a + b) // 2 - 2 * t, 0) for a, b in corners]
                rest, cost = other[p], full[p] + quarter[s]
            a, b = weights(z[0], w)
            c, d = weights(z[1], w)
            for weight in (FINE * a // b, -(-FINE * c // d)):  # the right side is linear in S
                shift = cost - weight * (old[p][s] - HALF)
                for m in means:
                    if any(x + shift > (FINE - weight) * y for x, y in zip(goal[m], rest)):
                        return f"side {side}, cells {p}, {s}"
    return None


def check_closed(table, numbers, between_blocks, closed, c, levels):
    """The closed form after the last table. Returns the bound for all chains."""

    def phi(x):
        return max(x, 0) ** 2

    for p in range(CELLS):
        for q in range(CELLS):
            value = Fraction(table[p][q] - HALF, ENTRY)
            left = phi(closed.center - Fraction(p + 1, CELLS))
            right = phi(Fraction(q, CELLS) - closed.center)
            require(value >= c - closed.strength * (left + right), f"closed form, {p}, {q}")
    # Every loss shrinks at least by the factor 3/4 from one level to the next.
    scale = Scale(numbers, between_blocks, levels)
    loss = closed.strength * PI2 / 64 * closed.width
    loss += Fraction(5, 2) * PI2 / (16 * closed.width) * (scale.kappa(1) + scale.gamma * c)
    require(4 * loss <= closed.loss, "the closed form loses too much")
    return c - closed.loss


def check_tables(pool, data, numbers, between_blocks, first, closed):
    """All tables of a folder. Returns the lower bound for chains of every length."""
    tables, middle = data["V"], data["W"]
    levels = len(middle)
    require(len(tables) == levels + 1 == len(data["levels"]) + 1, "wrong number of tables")
    for table in [*tables, *middle]:
        require([len(row) for row in table] == [CELLS] * CELLS, "wrong shape")
    # The angle changes by at most 140/169 |u - u'| (1 + 1/4900).
    require((140 / (169 - Fraction(1, 29))) ** 2 <= TURN, "constant 0.6866")
    tasks = [("first table", pool.submit(check_first, tables[0], numbers, first))]
    for j, setting in enumerate(data["levels"]):
        scale = Scale(numbers, between_blocks, j)
        for side in (0, 1):
            work = (side, tables[j], middle[j], tables[j + 1], setting[:4], scale)
            tasks.append((f"doubling {j}", pool.submit(check_step, *work)))
    for label, task in tasks:
        problem = task.result()
        require(problem is None, f"{label}, {problem}")
    print(f"The first table and {levels} doublings are correct for all cells.", flush=True)
    c = Fraction(data["closed"], ENTRY)
    return check_closed(tables[-1], numbers, between_blocks, closed, c, levels)
