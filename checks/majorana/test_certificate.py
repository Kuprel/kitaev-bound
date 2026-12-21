"""Independent Pauli tests for the interval certificates. Run from any directory."""

from collections import defaultdict
import json
from pathlib import Path
import unittest
from random import Random

from verify import coefficients, matrices, verify


def compose(a, b):
    """Multiply i^k X^x Z^z strings in spin coordinates."""
    x, z, k = a
    y, w, l = b
    return x ^ y, z ^ w, (k + l + 2 * (z & y).bit_count()) % 4


def word(mask, start, size):
    """Direct Jordan-Wigner construction in the specified cyclic order."""
    length = mask.bit_count()
    value = (0, 0, int(length % 4 in (2, 3)))
    for offset in range(mask.bit_length()):
        if mask & (1 << offset):
            index = (start + offset) % size
            spin = 1 << (index // 2)
            gamma = (spin, (spin << (index % 2)) - 1, index % 2)
            value = compose(value, gamma)
    return value


def accumulate(result, term, weight):
    x, z, k = term
    result[x, z, k % 2] += weight if k < 2 else -weight


def compare_ring(data, g, v):
    """Compare the entire anticommutator and translation sum, including the seam."""
    n = data["block"]
    size = 2 * n
    charge = [(word(m, j, size), a) for j in range(size) for m, a in [(1, g), (7, 1000)]]
    odd = [i for i in range(1, 1 << (n - 2), 2) if i.bit_count() % 2]
    difference = defaultdict(int)
    for start in range(size):
        for mask, a in zip(odd, data["witness"], strict=True):
            w = word(mask, start, size)
            for q, c in charge:
                accumulate(difference, compose(q, w), a * c)
                accumulate(difference, compose(w, q), a * c)
        for mask, b in enumerate(v):
            if b:
                accumulate(difference, word(mask, start, size), -2 * b)
    return not any(difference.values())


def compare_orbits(data, g, v, origin):
    """Compare the two translation sums one Pauli word per orbit.

    Charge terms outside the overlap range cancel. For each remaining
    pair, position the first uncancelled Majorana at the same origin.
    Translating each orbit to the last site tests the fermionic seam.
    """
    n = data["block"]
    size = 2 * n
    odd = (i for i in range(1, 1 << (n - 2), 2) if i.bit_count() % 2)
    difference = defaultdict(int)

    def offset(support):
        if not support:
            return origin
        return origin - (support & -support).bit_length() + 1

    for mask, a in zip(odd, data["witness"], strict=True):
        if not a:
            continue
        for shape, weight in [(1, g), (7, 1000)]:
            for j in range(1 - shape.bit_length(), mask.bit_length()):
                # Use nonnegative bit positions even when j = -2.
                start = offset((mask << 2) ^ (shape << (j + 2))) + 2
                w = word(mask, start, size)
                q = word(shape, start + j, size)
                forward = compose(q, w)
                reverse = compose(w, q)
                if forward == reverse:
                    accumulate(difference, forward, 2 * weight * a)
                elif forward[:2] != reverse[:2] or (forward[2] - reverse[2]) % 4 != 2:
                    raise AssertionError("anticommutator has unexpected phase")
    for mask, b in enumerate(v):
        if b:
            accumulate(difference, word(mask, offset(mask), size), -2 * b)
    return not any(difference.values())



class CertificateTests(unittest.TestCase):
    def test_pauli_action(self):
        # Exhaust the Hermitian even basis on six Majoranas. Use input
        # vectors with real coordinates to check the first block column.
        for mask in range(64):
            if mask.bit_count() % 2:
                continue
            v = [int(i == mask) for i in range(64)]
            blocks = matrices(6, v)
            x, z, k = word(mask, 0, 6)
            for j in range(8):
                block = blocks[j.bit_count() % 2]
                sign = (k + 2 * (z & j).bit_count()) % 4
                row = ((j ^ x) // 2) + 4 * (sign % 2)
                col = [r[j // 2] for r in block]
                self.assertEqual(col[row], 1 if sign < 2 else -1)
                self.assertEqual(sum(map(abs, col)), 1)

    def test_walsh_assembly(self):
        rng = Random(2026)
        for n in [6, 8, 10]:
            v = [rng.randrange(-10**9, 10**9) if m.bit_count() % 2 == 0 else 0
                 for m in range(1 << n)]
            d = 1 << (n // 2 - 1)
            direct = [[[0] * (2*d) for _ in range(2*d)] for _ in range(2)]
            for m, a in enumerate(v):
                if not a:
                    continue
                x, z, k = word(m, 0, n)
                for j in range(2*d):
                    matrix = direct[j.bit_count() % 2]
                    r, c = (j ^ x) // 2, j // 2
                    val = a if ((z & j).bit_count() + k // 2) % 2 == 0 else -a
                    matrix[r + d * (k % 2)][c] += val
                    matrix[r + d * (1 - k % 2)][c + d] += -val if k % 2 else val
            self.assertEqual(matrices(n, v), direct)

    def test_periodic_identity_and_rejection(self):
        files = list(Path(__file__).parent.glob("block*.json"))
        self.assertTrue(files)
        for path in files:
            data = json.loads(path.read_text())
            for g, side in zip(data["g"], ("left", "right"), strict=True):
                with self.subTest(path=path.name, g=g):
                    v = coefficients(data, g, data[side])
                    n = data["block"]
                    if n <= 14:
                        self.assertTrue(compare_ring(data, g, v))
                    for origin in [0, 2 * n - 1]:
                        self.assertTrue(compare_orbits(data, g, v, origin))
            with self.subTest(corrupt=path.name):
                data["left"][0] += 1000 * data["den"]
                with self.assertRaises(ValueError):
                    verify(data)


if __name__ == "__main__":
    unittest.main()
