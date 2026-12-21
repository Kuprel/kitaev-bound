"""Exact checks for Appendix Z of v1.4.0, with zero-based indices and X[n-1] = 1.

Use dictionaries of integer rows. No numerical eigenvectors are needed.
"""

from collections import defaultdict
import unittest


def bits(n):
    return range(1 << (n-1))


def sign(x):
    return 1 - 2*(x.bit_count() % 2)


def matrix(n, row):
    return [dict(row(x)) for x in bits(n)]


def combine(*terms):
    result = []
    for x in range(len(terms[0][1])):
        row = defaultdict(int)
        for scale, mat in terms:
            for y, value in mat[x].items():
                row[y] += scale * value
        result.append({k: v for k, v in row.items() if v})
    return result


def product(a, b):
    result = []
    for line in a:
        row = defaultdict(int)
        for k, scale in line.items():
            for j, v in b[k].items():
                row[j] += scale*v
        result.append({k: v for k, v in row.items() if v})
    return result


def anti(a, b):
    return combine((1, product(a, b)), (1, product(b, a)))


def flip(n, i):
    return (1 << i) if i < n-1 else 0


def t(n, i):
    return matrix(n, lambda x: {x ^ flip(n, i): sign(x & ((1 << i)-1))})


def l(n, i):
    return matrix(n, lambda x: {x: sign(x & (1 << i))})


def j(n, i):
    return matrix(n, lambda x: {x ^ flip(n, i) ^ flip(n, i+1): 1})


def charge(n, a, b, ends):
    """Return b A_n(a/b) or b D_n(a/b)."""
    terms = [(a, t(n, i)) for i in range(n)]
    terms.extend((-b, product(l(n, i-1), t(n, i))) for i in range(1, n))
    if ends:
        terms.extend([(-b, t(n, 0)), (-b, t(n, n-1))])
    return combine(*terms)


def dual(n):
    def row(x):
        for y in bits(n):
            exponent = sum((x & ((1 << (n-1-i))-1)).bit_count()
                           for i in range(n-1) if y & (1 << i))
            yield y, (-1)**exponent
    return matrix(n, row)


def embed(n, m, start, mat, odd=False):
    last = start + m-1
    mask = ((1 << (m-1))-1) << start
    def row(x):
        i = (x & mask) >> start
        prefix = sign(x & ((1 << start)-1)) if odd else 1
        for k, value in mat[i].items():
            y = (x & ~mask) | (k << start)
            if (i.bit_count() + k.bit_count() + odd) % 2:
                y ^= flip(n, last)
            yield y, prefix * value
    return matrix(n, row)


def poly(n):
    """Faddeev–LeVerrier for det(y I + sum(T_i) D_n(1)), y = n(g-1)."""
    b = combine(*[(1, t(n, i)) for i in range(n)])
    a = product(b, charge(n, 1, 1, True))
    identity = matrix(n, lambda x: {x: 1})
    r = identity
    coefficients = [1]
    for k in range(1, len(r)+1):
        p = product(a, r)
        c, rem = divmod(sum(row.get(i, 0) for i, row in enumerate(p)), k)
        assert rem == 0
        coefficients.append(c)
        r = combine((c, identity), (-1, p))
    assert not any(r)
    return coefficients


class EndTerms(unittest.TestCase):
    def test_duality_and_square(self):
        for n in range(3, 8):
            identity = matrix(n, lambda x: {x: 1})
            w = dual(n)
            self.assertEqual(product(w, w), combine((len(w), identity)))
            for i in range(n):
                self.assertEqual(product(w, t(n, i)), product(t(n, n-1-i), w))
                if i < n-1:
                    self.assertEqual(product(w, l(n, i)), product(j(n, n-2-i), w))
            for a, b in [(1, 1), (7, 6), (3, 2)]:
                d = charge(n, a, b, True)
                terms = [(n*(a*a+b*b)+b*b, identity)]
                for i in range(n):
                    left = l(n, i-1) if i else identity
                    right = j(n, i) if i < n-1 else identity
                    terms.extend([(-2*a*b, left), (-2*a*b, right),
                                  (2*b*b, product(left, right))])
                self.assertEqual(product(d, d), combine(*terms))
                self.assertEqual(product(w, d), product(d, w))

    def test_one_site_recursion(self):
        """Split off bit 0, retaining the order of the remaining bits."""
        for m in range(3, 10):
            for a, b in [(1, 1), (7, 6), (3, 2), (2, 1)]:
                d = charge(m, a, b, True)
                identity = matrix(m, lambda x: {x: 1})
                opposite = combine((-1, d), (-2*b, t(m, 0)))
                hop = combine((a-b, identity))
                big = charge(m+1, a, b, True)
                for i, j, expected in [(0, 0, d), (0, 1, hop), (1, 0, hop),
                                       (1, 1, opposite)]:
                    block = [{y >> 1: k for y, k in big[2*x+i].items() if y % 2 == j}
                             for x in bits(m)]
                    self.assertEqual(block, expected)

    def test_original_open_chain(self):
        """Reduce the open charge in Miura et al., Eq. (5), in all eight sectors."""
        for m in range(3, 7):
            a, b = 7, 6
            # t(k,i) and l(k,i) act on k-1 bits. Keep all m+2 spins here.
            k = m+3
            big = combine(*[(a, t(k, i)) for i in range(1, m+1)],
                          *[(-b, product(l(k, i-1), t(k, i))) for i in range(1, m+2)])
            d = charge(m, a, b, True)
            unit = matrix(m, lambda z: {z: 1})
            for left in [1, -1]:
                for right in [1, -1]:
                    block = combine((1, d), (b*(1-left), t(m, 0)),
                                    (b*(1-right), t(m, m-1)))
                    expected = combine((1, product(d, d)),
                                       (2*a*b*(2-left-right), unit),
                                       (-2*b*b*(1-left), j(m, 0)),
                                       (-2*b*b*(1-right), l(m, m-2)))
                    self.assertEqual(product(block, block), expected)
                    for x in [1, -1]:
                        # Unnormalized isometry. For X_m=-1 include inner parity.
                        def row(z):
                            if sign(z & 1) != left:
                                return {}
                            q = (z >> 1) & ((1 << (m-1))-1)
                            phase = (x**(z >> m & 1)) * ((x*right)**(z >> (m+1)))
                            return {q: phase * (1 if x == 1 else sign(q))}
                        v = matrix(k, row)
                        self.assertEqual(product(big, v),
                                         combine((x*left, product(v, block))))

    def test_boundary_identity(self):
        # Use a general dense symmetric integer matrix U in place of the
        # projection. The first term is F({D_m,U}), without the factor 1/2.
        for n in range(4, 8):
            identity = matrix(n, lambda x: {x: 1})
            for m in range(3, n):
                u = matrix(m, lambda x: {y: (3*x*y+x+y+5) % 19 for y in bits(m)})
                for first in range(n-m+1):
                    last = first+m-1
                    b = embed(n, m, first, u, True)
                    self.assertEqual(product(b, b), embed(n, m, first, product(u, u)))
                    for ends in [False, True]:
                        a = charge(n, 7, 6, ends)
                        d = charge(m, 7, 6, True)
                        terms = [(1, embed(n, m, first, anti(d, u)))]
                        for i, edge in [(0, l(n, first-1) if first else None),
                                        (m-1, j(n, last) if last < n-1 else None)]:
                            v = embed(n, m, first, anti(t(m, i), u))
                            if edge is not None:
                                terms.append((6, product(combine((1, identity), (-1, edge)), v)))
                            elif not ends:
                                terms.append((6, v))
                        self.assertEqual(anti(a, b), combine(*terms))
                if 2*m <= n:
                    self.assertFalse(any(anti(embed(n, m, 0, u, True),
                                              embed(n, m, n-m, u, True))))

    def test_one_positive_root_at_small_sizes(self):
        for n in range(3, 9):
            coefficients = poly(n)
            signs = [c > 0 for c in coefficients if c]
            self.assertLess(coefficients[-1], 0)
            self.assertEqual(sum(x != y for x, y in zip(signs, signs[1:])), 1)
            # Descartes' rule applies only to the displayed finite list.


if __name__ == "__main__":
    unittest.main()

