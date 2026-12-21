"""Finite checks for the two-copy argument in Appendices AA–AE of v1.4.0."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import unittest


def swap(x, y, mask):
    delta = (x ^ y) & mask
    return x ^ delta, y ^ delta


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def times(g, v):
    return [a*b for a, b in zip(g, v)]


def minus(u, v):
    return [a-b for a, b in zip(u, v)]


class Exchange(unittest.TestCase):
    def test_locality(self):
        # The off-diagonal coefficient at i sees the bond at i-1,
        # including the twist. Test the two terms together across each cut.
        for n in range(3, 7):
            def occupation(x, j):
                return ((x >> ((j-1) % n)) ^ (x >> j) ^ (j == 0)) & 1

            def rows(x, y, i, mask):
                j = (i-1) % n
                x, y = swap(x, y, mask)
                return {swap(x ^ (1 << i), y, mask): 1 + 12*occupation(x, j),
                        swap(x, y ^ (1 << i), mask): 1 + 12*occupation(y, j)}

            for b in range(n+1):
                mask = (1 << b)-1
                for i in range(n):
                    support = sum(1 << ((i-k) % n) for k in range(3))
                    crossed = (mask & support) not in (0, support)
                    changed = False
                    for x, y in product(range(1 << n), repeat=2):
                        if rows(x, y, i, 0) != rows(x, y, i, mask):
                            changed = True
                            break
                    self.assertEqual(changed, crossed)

    def test_hybrid_split(self):
        # Use a positive correlated law and permit a fixed intervening bit.
        for sites in [(0, 1, 2, 3), (0, 2, 3)]:
            states = [x for x in range(16) if len(sites) == 4 or x & 2]
            w = {x: (2+(5*x+x*x) % 7)**2 for x in states}
            f = {x: (9*x-x*x) % 23 for x in states}
            prefix = [sum(1 << j for j in sites[:k]) for k in range(len(sites)+1)]
            bounds = []
            for i, a in enumerate(prefix):
                for b in prefix[i+1:]:
                    for x, y in product(states, repeat=2):
                        p, q = swap(x, y, a ^ b)
                        bounds.append(Fraction(w[p]*w[q], w[x]*w[y]))
            ratio = max(bounds)
            rho = ratio/(1+ratio)
            for i, k, j in product(range(len(prefix)), repeat=3):
                if not i < k < j:
                    continue
                groups = defaultdict(list)
                aa = bb = ab = 0
                for x, y in product(states, repeat=2):
                    l, m, r = (swap(x, y, prefix[t])[0] for t in (i, k, j))
                    a, b, z = f[l]-f[m], f[m]-f[r], w[x]*w[y]
                    groups[m].append((a, b, z))
                    aa += a*a*z
                    bb += b*b*z
                    ab += a*b*z
                ca = cb = 0
                for group in groups.values():
                    z = sum(t for _, _, t in group)
                    ma = sum(a*t for a, _, t in group)
                    mb = sum(b*t for _, b, t in group)
                    self.assertEqual(z*sum(a*b*t for a, b, t in group), ma*mb)
                    ca += Fraction(ma*ma, z)
                    cb += Fraction(mb*mb, z)
                self.assertLessEqual(ca, rho*aa)
                self.assertLessEqual(cb, rho*bb)
                self.assertLessEqual(ab*ab, rho*rho*aa*bb)

    def test_filtered_exchange(self):
        # A three-bit fixture with K = 1-P and P the ground projection.
        # The doubled spectrum is 0,1,2. Filtering keeps exactly equal
        # energies. This checks algebra, independently of the locality test.
        phi = [1, 2, 5, 3, 3, 5, 2, 1]
        sites = range(len(phi))
        n = len(phi)
        pairs = list(product(sites, repeat=2))
        psi = [phi[i]*phi[j] for i, j in pairs]
        norm = dot(phi, phi)
        f = [i*i-j for i, j in pairs]
        g = [j*j+3*i for i, j in pairs]

        def project(v):
            a = [Fraction(dot(phi, v[j::n]), norm) for j in sites]
            b = [Fraction(dot(phi, v[n*i:n*(i+1)]), norm) for i in sites]
            p0 = [k*Fraction(dot(psi, v), norm**2) for k in psi]
            p1 = [phi[i]*a[j]+b[i]*phi[j]-2*p0[n*i+j] for i, j in pairs]
            return p0, p1, minus(minus(v, p0), p1)

        def exchange(b, v):
            return [v[n*x+y] for i, j in pairs
                    for x, y in [swap(i, j, (1 << b)-1)]]

        def filtered(b, v):
            terms = [project(exchange(b, w))[i] for i, w in enumerate(project(v))]
            scale = Fraction(norm**2, dot(psi, exchange(b, psi)))
            return [scale*sum(vals) for vals in zip(*terms)]

        z = times([i-3 for i, _ in pairs], psi)
        z = [v-Fraction(dot(z, psi), norm**2)*p for v, p in zip(z, psi)]
        self.assertEqual(filtered(0, z), z)
        self.assertEqual(filtered(3, z), exchange(3, z))
        self.assertEqual(dot(z, minus(z, filtered(3, z))), dot(z, z))
        for i in range(3):
            def local(v):
                return exchange(i, minus(filtered(i, v), filtered(i+1, v)))
            left = exchange(i, psi)
            self.assertEqual(filtered(i, psi), psi)
            self.assertFalse(any(local(psi)))
            self.assertEqual(dot(left, local(times(g, psi))), 0)
            value = dot(times(f, left), local(times(g, psi)))
            # Both commutator identities used at a leaf.
            self.assertEqual(value, dot(left, minus(times(f, local(times(g, psi))),
                                                    local(times(times(f, g), psi)))))
            self.assertEqual(value, dot(times(f, left),
                                        minus(local(times(g, psi)), times(g, local(psi)))))


if __name__ == "__main__":
    unittest.main()
