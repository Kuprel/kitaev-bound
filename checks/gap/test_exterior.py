"""Exact checks of the solvable exterior and the two cuts in Theorem 15 of v1.4.0."""

from fractions import Fraction
import unittest

from test_duality import dual, flip_pair, sign, variable_square


def reflected(n, m, x, y):
    """Duality followed by fermionic translation by m+1 in even parity."""
    r = m+1
    crossed = x % (1 << r)
    return sign(crossed.bit_count()) * dual(n, (x >> r) | (crossed << (n-r)), y)


def combined_row(n, m, x, t=47, scale=100):
    """Row of twice the Hamiltonian times scale^2, by the local formula."""
    out = {x: 0}
    for i in range(n):
        u = scale if i < m else 2*t
        weight = u if (x >> i) & 1 else u-2*t
        out[x] += weight**2
        j = (i+1) % n
        seam = -1 if j == n-1 and x.bit_count() % 2 == 0 else 1
        if weight:
            out[x ^ flip_pair(n, j)] = -2*seam*t*weight
    return out


def energy(n, m, state):
    value = 0
    for x, v in state.items():
        if x.bit_count() % 2 != 1:
            raise ValueError("expected an odd state")
        value += v*sum(w*state.get(y, 0) for y, w in combined_row(n, m, x).items())
    return Fraction(value, sum(v*v for v in state.values()))


def copy_x(x, i, length):
    """Expand the i-th bit into length+1 bits. Omit the common normalization."""
    lo, hi = x % (1 << i), x >> (i+1)
    for word in range(1 << (length+1)):
        if (word.bit_count() ^ (x >> i)) & 1 == 0:
            yield lo | (word << i) | (hi << (i+length+1))


class Exterior(unittest.TestCase):
    def test_charge_and_reflection(self):
        for n in range(6, 9):
            for m in range(3, n-2):
                rows = [combined_row(n, m, x) for x in range(1 << n)]
                for x, row in enumerate(rows):
                    self.assertEqual(row, variable_square([47]*n, [100]*m+[94]*(n-m), x))
                odd = [y for y in range(1 << n) if y.bit_count() % 2]
                table = {(x, y): reflected(n, m, x, y) for x in (z ^ 1 for z in odd) for y in odd}
                for (x, y), v in table.items():
                    for i in range(n):
                        j = (m-i) % n
                        seam = -1 if j == n-1 else 1
                        self.assertEqual(sign(y >> i)*v, seam*table[x ^ flip_pair(n, j), y])
                        self.assertEqual(sign(x >> j)*v, table[x, y ^ flip_pair(n, i)])
                    self.assertEqual(sum(w*table[z, y] for z, w in rows[x].items()),
                                     sum(w*table[x, z] for z, w in rows[y].items()))

    def test_moving_sites(self):
        """Vacuum cuts, an ordered bond window and both removed parities."""
        # Remove [7,12). The only possibly occupied removed site is 9.
        # Spins 5..8 and 10..13 pass the vacuum test. Spins 14..19
        # are uniform in each parity and so every internal bond passes.
        n, m, length = 22, 3, 5
        before, after = {}, [{}, {}]
        for head in [0, 1, 3, 5, 18, 27]:
            for removed in [0, 1]:
                for tail in [0, 1 << 21]:
                    for window in range(1 << 6):
                        x = head | (removed << 9) | (window << 14) | tail
                        if x.bit_count() % 2 == 0:
                            continue
                        v = (head-9)*(1+removed)-3*(tail >> 21)
                        before[x] = v
                        shorter = head | ((x >> 12) << 7)
                        site = 16-length
                        for y in copy_x(shorter ^ (removed << site), site, length):
                            self.assertNotIn(y, after[removed])
                            after[removed][y] = v
        norm = lambda f: sum(v*v for v in f.values())
        self.assertEqual(sum(map(norm, after)), (1 << length)*norm(before))
        result = sum(energy(n, m, f)*norm(f) for f in after)/sum(map(norm, after))
        self.assertLess(result, energy(n, m, before))


if __name__ == "__main__":
    unittest.main()
