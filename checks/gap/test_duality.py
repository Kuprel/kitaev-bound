"""Exact checks of the two boundary signs, duality and the ground-state transform.

Run with Python 3.10+. All matrices below use integer entries with common
normalizations suppressed. These tests do not assume or test a phase diagram.
"""

from fractions import Fraction
import unittest


def sign(k):
    return 1 if k % 2 == 0 else -1


def flip_pair(n, i):
    return (1 << i) | (1 << ((i + 1) % n))


def gauged_charge(n, a, b, i, x):
    """Act at site i with b Q(a/b), starting in occupation configuration x.

    Build the spin strings of Eq. (2) before conjugating. Bit one means Z=+1.
    """
    prefix = [1 if x & (1 << j) else -1 for j in range(n)]
    parity = 1
    for j in range(i):
        parity *= prefix[j]
    y = x ^ (1 << i)
    return y, sign(i) * parity * (b - a + a * prefix[i - 1])


def variable_square(a, b, x):
    """Square the charge with coefficient b[j]-a[j]+a[j]*Z[j] at link j."""
    n = len(a)
    if isinstance(b, int):
        b = [b]*n
    result = {}
    for i in range(n):
        y, c = gauged_charge(n, a[i-1], b[i-1], i, x)
        for j in range(n):
            z, d = gauged_charge(n, a[j-1], b[j-1], j, y)
            result[z] = result.get(z, 0) + c*d
    return {z: d for z, d in result.items() if d}


def row(n, a, b, x):
    """Independent formula for 2 b² times the staggered Hamiltonian."""
    result = {x: (n - x.bit_count()) * (b - 2*a)**2 + x.bit_count() * b**2}
    for i in range(n):
        occupied = x & (1 << ((i - 1) % n))
        seam = -1 if i == n - 1 and x.bit_count() % 2 == 0 else 1
        result[x ^ flip_pair(n, i)] = -2*a*seam * (b if occupied else b - 2*a)
    return result


def dual(n, x, y):
    """The unnormalized transform from odd y to even x."""
    return sign(sum((x >> (n - i)).bit_count() for i in range(1, n) if y & (1 << i)))


def wall(n, v):
    """Lift odd configurations to spins with one antiperiodic boundary."""
    return 1 ^ v ^ ((v << 1) % (1 << n)) ^ (v >> (n-1))


class RingDuality(unittest.TestCase):
    def test_hamiltonian(self):
        for n in range(3, 9):
            for x in range(1 << n):
                for a, b in [(1, 3), (47, 100)]:
                    self.assertEqual(variable_square([a]*n, b, x), row(n, a, b, x))
                if x.bit_count() == 1:
                    i = x.bit_length() - 1
                    self.assertEqual(gauged_charge(n, 47, 100, i, x), (0, 6))

    def test_local_changes(self):
        """Square of the charge and norm estimate for inhomogeneous couplings."""
        for n in range(3, 10):
            b = 100
            for a in ([47 if j < n//2 else 50 for j in range(n)],
                      [(17*j + 23) % 51 for j in range(n)]):
                change = [v - 47 for v in a]
                for x in range(1 << n):
                    amplitudes = [b if x & (1 << j) else b - 2*v for j, v in enumerate(a)]
                    expected = {x: sum(v*v for v in amplitudes)}
                    for i in range(n):
                        seam = -1 if i == n-1 and x.bit_count() % 2 == 0 else 1
                        expected[x ^ flip_pair(n, i)] = -2*seam*a[i]*amplitudes[i-1]
                    self.assertEqual(variable_square(a, b, x),
                                     {y: v for y, v in expected.items() if v})
                    # The difference of two charges is obtained with denominator
                    # term zero. Bound its square by the maximum absolute row sum.
                    delta = variable_square(change, 0, x)
                    self.assertLessEqual(sum(map(abs, delta.values())),
                                         12*sum(v*v for v in change))

    def test_transform(self):
        for n in range(3, 9):
            even = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
            odd = [x ^ 1 for x in even]
            d = len(even)
            # Encode each row by its set of negative entries.
            rows = [sum((dual(n, x, y) < 0) << i for i, y in enumerate(odd)) for x in even]
            self.assertEqual(rows[0], 0)
            for i, line in enumerate(rows):
                for other in rows[:i]:
                    self.assertEqual((line ^ other).bit_count(), d // 2)
            for i in range(n):
                j = n - 1 - i
                seam = -1 if j == n - 1 else 1
                for x, line in zip(even, rows, strict=True):
                    for k, y in enumerate(odd):
                        t = sign(line >> k)
                        self.assertEqual(t * sign(y >> i),
                                         seam * sign(rows[(x ^ flip_pair(n, j)) // 2] >> k))
                        self.assertEqual(t * sign(x >> j),
                                         sign(line >> ((y ^ flip_pair(n, i)) // 2)))

    def test_odd_ring_sector(self):
        """Check both signs in the complementary sector of the cover.

        Functions odd under complementation are (-1)^v[last] times a
        function of wall(n,v). On odd rings the change of configuration
        and sign below puts the Hamiltonian on the even subspace.
        """
        for n in range(3, 10, 2):
            mask = (1 << n) - 1
            stagger = sum(1 << i for i in range(1, n, 2))
            a, b = 47, 100
            for v in range(1 << n):
                x = wall(n, v)
                y = x ^ mask
                self.assertEqual(y.bit_count() % 2, 0)
                old = row(n, a, b, x)
                self.assertEqual(old[x], y.bit_count()*(b - 2*a)**2
                                 + (n - y.bit_count())*b**2)
                for i in range(n):
                    f = flip_pair(n, i)
                    w = v ^ (1 << i)
                    self.assertEqual(wall(n, w) ^ mask, y ^ f)
                    twist = sign((v ^ w) >> (n-1))
                    gauge = sign((stagger & f).bit_count())
                    rate = b - a + a*sign(y >> ((i-1) % n))
                    self.assertEqual(old[x ^ f]*twist*gauge, 2*a*rate)

    def test_reflected_duality(self):
        """Untwisted even-to-even map, including the two boundary bonds."""
        for n in range(3, 9):
            even = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
            d = len(even)
            rows = [sum((dual(n, x, y) < 0) << i for i, y in enumerate(even)) for x in even]
            for i, x in enumerate(even):
                for k, y in enumerate(even):
                    self.assertEqual(dual(n, x, y), dual(n, y, x))
                    for j in range(n):
                        b = n - 1 - j
                        self.assertEqual(sign(rows[i] >> k) * sign(y >> j),
                                         sign(rows[(x ^ flip_pair(n, b)) // 2] >> k))
                for other in rows[:i]:
                    self.assertEqual((rows[i] ^ other).bit_count(), d // 2)

    def test_block_flip(self):
        for n in range(3, 10):
            mask = (1 << n) - 1
            for start in range(n):
                block = 0
                for length in range(1, n):
                    block |= 1 << ((start + length - 1) % n)
                    end = (start + length) % n
                    for v in range(1 << n):
                        self.assertEqual(wall(n, v ^ block), wall(n, v) ^ (1 << start) ^ (1 << end))
                        self.assertEqual(wall(n, v ^ block), wall(n, v ^ (mask ^ block)))

    def test_amplitude_average(self):
        # Exact identity for the uniform odd bra in the amplitude criterion.
        # Sum over the off-diagonal flips before applying any eigenvector.
        for n in range(3, 10):
            for a, b in [(1, 3), (47, 100)]:
                for x in range(1, 1 << n):
                    if x.bit_count() % 2:
                        magnetization = n - 2*x.bit_count()
                        value = (b - 2*a)*(n*(b - 2*a) - 2*a*magnetization)
                        self.assertEqual(sum(row(n, a, b, x).values()), value)

    def test_cut_charge(self):
        # Test the last-spin restriction against the original two strings
        # of the cut charge. Use denominator a, with g = (b-a)/a.
        for n in range(3, 10):
            last = 1 << (n-1)
            a, b = 47, 100

            def charge(x, i, sector):
                prefix = sign(i + (x % (1 << i)).bit_count())
                extra = prefix*sign(1 + (x >> (i-1))) if i else 0
                c = sign(i)*((b-a)*prefix + a*extra)
                return (x, sector*c) if i == n-1 else (x ^ (1 << i), c)

            vacuum = dict(charge(0, i, 1) for i in range(n))
            self.assertEqual(vacuum[0], b - 2*a)
            self.assertEqual(vacuum[1], b - a)
            for i in range(1, n-1):
                self.assertEqual(vacuum[1 << i], b - 2*a)
            for sector in (-1, 1):
                for x in range(last):
                    direct = {}
                    for i in range(n):
                        y, c = charge(x, i, sector)
                        for j in range(n):
                            z, d = charge(y, j, sector)
                            direct[z] = direct.get(z, 0) + c*d
                    flips = {}
                    diag = (b-a)**2
                    for i in range(n-1):
                        y = x ^ (flip_pair(n, i) % last)
                        diag += (b-a-a*sign(x >> i))**2
                        rate = b-a if i == 0 else b-a-a*sign(x >> (i-1))
                        flips[y] = -2*a*rate*(sector if i == n-2 else 1)
                    self.assertEqual({z: d for z, d in direct.items() if d}, {x: diag, **flips})

    def test_cover_translation(self):
        for n in range(3, 10):
            mask = (1 << n) - 1

            def shift(v):
                return (v << 1) & mask | (v >> (n-1))

            for v in range(1 << n):
                w = v
                for _ in range(n):
                    w = shift(w) ^ 1
                self.assertEqual(w, v ^ mask)
                self.assertEqual(wall(n, shift(v) ^ 1), shift(wall(n, v)))
                for i in range(n):
                    for j in range(i+1, n):
                        bits = (1 << (j+1)) - (1 << (i+1))
                        self.assertEqual(sign((v >> i) + (v >> j)),
                                         sign((wall(n, v) & bits).bit_count()))

    def test_rounded_observables(self):
        # Test the rounding argument in the commutator bound with exact
        # rational test functions, including negative values and half steps.
        for n in range(3, 9):
            for x in range(1 << n):
                for i in range(n):
                    y, coefficient = gauged_charge(n, 47, 100, i, x)
                    for slope in range(-3, 4):
                        f = Fraction(slope*x.bit_count() - 7, 3)
                        g = Fraction(slope*y.bit_count() - 7, 3)
                        bx = x.bit_count() % 2
                        by = y.bit_count() % 2
                        values = []
                        for k in range(6):
                            t = Fraction(k, 6)
                            m = bx + 2*((f - bx + 2*t) // 2)
                            l = by + 2*((g - by + 2*t) // 2)
                            values.append(m)
                            self.assertEqual(abs(l - m), 1)
                            # Compare imaginary coefficients of i^(l-m) and i(l-m).
                            phase = (0, 1, 0, -1)[(l-m) % 4]
                            self.assertEqual(phase*coefficient, (l-m)*coefficient)
                        self.assertEqual(sum(values), 6*f)

    def test_lift_and_edge_weights(self):
        for n in range(3, 10):
            for v in range(1 << n):
                x = wall(n, v)
                self.assertEqual(x.bit_count() % 2, 1)
                self.assertEqual(x, wall(n, v ^ ((1 << n) - 1)))
                for i in range(n):
                    self.assertEqual(wall(n, v ^ (1 << i)), x ^ flip_pair(n, i))
            # Ground-state transform on an arbitrary positive vector, with
            # the diagonal chosen to make it an exact null vector.
            u = [1 + (7*i + 2) % 13 for i in range(1 << (n-1))]
            f = [(i**2 + 5*i) % 19 for i in range(len(u))]
            form = edges = 0
            for k, x in enumerate(i for i in range(1 << n) if i.bit_count() % 2):
                for y, v in row(n, 4, 9, x).items():
                    if y == x:
                        continue
                    j = y // 2
                    w = -v * u[k] * u[j]
                    form += w * f[k] * (f[k] - f[j])
                    edges += w * (f[k] - f[j])**2
                    ratio = Fraction(u[j], u[k])
                    self.assertGreaterEqual(ratio, 2*ratio**2/(1 + ratio**2))
            self.assertEqual(2 * form, edges)


if __name__ == "__main__":
    unittest.main()
