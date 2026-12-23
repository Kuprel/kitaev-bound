"""Matrices on long words of sites or spins, for cut/verify.py and gap/verify.py.

A word is a number. Its bit i belongs to the site or spin i and is 1 if the site is filled
or the spin is -1. A certificate contains matrices for words of any length. Such a matrix
acts on a fixed number of combinations of words, which are called states here. They are
the rows of the matrices U_k of Appendix A.
"""

from fractions import Fraction

from exact import Matrix, identity, positive, pull, require, split, tensor

BIT = identity(2)


def bond(bits, broken, flip, eps):
    """(g - L)² - 2 (g - L) J, where L = -1 on the words that are `broken` and J flips bits.

    Without J there is only the square.
    """
    a, d = Fraction(eps).as_integer_ratio()
    rows = []
    for x in range(1 << bits):
        gap = a + 2 * d * (broken(x) & 1)  # d (g - L)
        row = {x: gap * gap}
        if flip is not None:
            row[x ^ flip] = row.get(x ^ flip, 0) - 2 * d * gap
        rows.append(row)
    return Matrix(rows, 1 << bits, d * d)


def site_bond(sites, k, eps):
    """The bond h_k of Section 4 on a word of sites. J_k flips k and k+1 as far as they exist."""
    return bond(sites, lambda x: x >> k - 1 if k else 0, 3 << k & (1 << sites) - 1, eps)


def spin_bond(spins, k, eps, square=False):
    """The same bond on spins. Here L_{k-1} = t_{k-1} t_k, and J_k flips t_{k+1}.

    With `square` it is only (g - L_{k-1})².
    """
    require(k + (not square) < spins, "the bond does not fit")
    flip = None if square else 2 << k
    return bond(spins, lambda x: x >> k - 1 ^ x >> k if k else 0, flip, eps)


class Words:
    """The states on words of n bits and their extension to longer words.

    `right` gives the states of a word with one more bit on the right from the pairs
    (state, new bit), and `left` from (new bit, state). A state in `single` belongs to one
    word of n bits only. For longer words it belongs to the same number.
    """

    def __init__(self, first, right, left, single):
        self.first, self.right, self.left, self.states = first, right, left, len(first.rows)
        require(
            right @ tensor(first, BIT) == left @ tensor(BIT, first)
            and right @ tensor(left, BIT) == left @ tensor(BIT, right),
            "the two ways to extend a word differ",
        )
        for state, word in single.items():
            require(all(first.entry(state, x) == (x == word) for x in range(first.width)), "wrong word")
            row = [right.entry(state, j) for j in range(right.width)]
            require(row == [j == state for j in range(right.width)], "wrong extension of a word")

    def whole(self, matrix):
        """The matrix on words that belongs to a matrix on the states."""
        return pull(matrix, self.first)

    def after_bit(self, matrix):
        """The matrix on words that belongs to a matrix on (first bit, state)."""
        return pull(matrix, tensor(BIT, self.first))

    def before_bit(self, matrix):
        """The matrix on words that belongs to a matrix on (state, last bit)."""
        return pull(matrix, tensor(self.first, BIT))

    def step(self, p, r, p_next, r_next):
        """P_k ⊗ 1 + 1 ⊗ R_k - P_{k+1} - R_{k+1} on (first bit, state, last bit)."""
        total = tensor(p, BIT) + tensor(BIT, r)
        total -= pull(p_next, tensor(BIT, self.right)) + pull(r_next, tensor(self.left, BIT))
        return total

    def close_left(self, c, r, c_next):
        """C_k ⊗ 1 + R_k - C_{k+1} on (state, last bit)."""
        return tensor(c, BIT) + r - pull(c_next, self.right)

    def close_right(self, c, p, c_next):
        """1 ⊗ C_k + P_k - C_{k+1} on (first bit, state)."""
        return tensor(BIT, c) + p - pull(c_next, self.left)

    def vector(self, word, bits):
        """The states of one word of the given length."""
        n = self.first.width.bit_length() - 1
        v = [self.first.entry(i, word & self.first.width - 1) for i in range(self.states)]
        for k in range(n, bits):
            new = self.states * (word >> k & 1)
            v = [
                sum(self.right.entry(i, new + j) * x for j, x in enumerate(v) if x)
                for i in range(self.states)
            ]
        return v

    def nonnegative(self):
        """States without a negative entry on words of any length."""
        d, rows = self.states, zip(self.first.rows, self.right.rows)
        good = {i for i, pair in enumerate(rows) if min(min(r.values()) for r in pair) >= 0}
        while True:
            row = {i: self.right.rows[i].items() for i in good}
            smaller = {i for i in good if all(j % d in good for j, x in row[i] if x)}
            if smaller == good:
                return good
            good = smaller


def site_words(c, sites, single):
    """The states of a certificate. The files hold integers in units of 2^-16 for every site."""
    d = len(c["U"])
    first = [dict(enumerate(row)) for row in c["U"]]
    right = [{o + d * t: row[t][o] for t in (0, 1) for o in range(d)} for row in c["R"]]
    left = [{t + 2 * o: row[t][o] for t in (0, 1) for o in range(d)} for row in c["L"]]
    return Words(
        Matrix(first, 1 << sites, 2 ** (16 * sites)),
        Matrix(right, 2 * d, 2**16),
        Matrix(left, 2 * d, 2**16),
        single,
    )


def at(matrices, k, factor=0):
    """The matrix of level k. After the last level there is `factor` times the last matrix."""
    return matrices[k] if k < len(matrices) else factor * matrices[-1]


def cover(words, flips, bits, changes):
    """Prove that `flips`, a matrix on (first bit, state, last bit), has no entry below T.

    T acts on words with the given number of bits. The triples (x, y, size) in `changes`
    are its entries that do not vanish, up to symmetry.
    """
    d, good, last = words.states, words.nonnegative(), bits - 1
    for i, row in enumerate(flips.rows):
        for j, x in row.items():
            require(x == 0 or {i // 2 % d, j // 2 % d} <= good and x > 0, "a negative flip")
            require(flips.rows[j].get(i, 0) == x, "the flips are not symmetric")

    def places(word):
        """The indices of a word together with the values of its states."""
        v = words.vector((word & (1 << last) - 1) >> 1, bits - 2)
        ends = (word & 1) + 2 * d * (word >> last)
        return [(ends + 2 * i, v[i]) for i in good if v[i]]

    for x, y, size in changes:
        entry = sum(flips.entry(i, j) * u * v for i, u in places(x) for j, v in places(y))
        require(entry >= size, f"a flip from {x:b} to {y:b} is too small")


def site_changes(length, eps):
    """The entries of T for a run of empty sites 2, ..., length + 1 in length + 3 sites.

    A bond J_k touches the run for k = 1, ..., length + 1. The entry is g - L_{k-1}.
    """
    for x in (a | b << length + 2 for a in range(4) for b in (0, 1)):
        for k in range(1, length + 2):
            yield x, x ^ 3 << k, eps + 2 * (x >> k - 1 & 1)


class Tests:
    """Tests inequalities between matrices and counts them."""

    def __init__(self, name):
        self.name, self.number = name, 0

    def __call__(self, matrix, label, places=None):
        """Prove that `matrix` is not negative, on each of the given sets of indices."""
        for block in split(matrix, places) if places else [matrix]:
            require(positive(block), f"{self.name}: {label}")
            self.number += 1
