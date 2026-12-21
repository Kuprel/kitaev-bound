"""Exact local tests for the periodic Sannomiya–Katsura chain. Python 3.10+."""

from fractions import Fraction
import json
from math import isqrt
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def anchor(mask):
    """Translate the leftmost occupied Majorana to position zero."""
    return mask // (mask & -mask) if mask else 0


def phase(mask):
    # Multiply an increasing word of length k by i if k = 2 or 3 mod 4.
    return (mask.bit_count() // 2) % 2


def product(a, b):
    """Return the real sign and mask of the product of two commuting words."""
    c = a ^ b
    exponent = phase(a) + phase(b) - phase(c)
    require(exponent % 2 == 0, "noncommuting words")
    while a:
        bit = a & -a
        exponent += 2 * (b & (bit - 1)).bit_count()
        a -= bit
    return (-1 if exponent % 4 else 1), c


def coefficients(certificate, g, shifts):
    """A representative density of {Q(g),A}/2, in units of 1/(1000*den)."""
    n = certificate["block"]
    v = [0] * (1 << n)
    weights = certificate["witness"]
    require(len(weights) == 1 << (n - 4), "wrong witness length")
    words = (m for m in range(1, 1 << (n - 2), 2) if m.bit_count() % 2)
    for w, a in zip(words, weights, strict=True):
        # Leave room for two sites to the left and right. Disjoint odd
        # words cancel, so no other placements of a charge term survive.
        w <<= 2
        for shape, value in ((1, g), (7, 1000)):
            for j in range(w.bit_length()):
                q = shape << j
                if (w & q).bit_count() % 2:
                    sign, mask = product(q, w)
                    v[anchor(mask)] += sign * value * a

    # Add translates that sum to zero on the ring. Each string m and
    # its left-aligned copy have the same sum, including across the seam.
    noncanonical = (m for m in range(2, 1 << n, 2) if m.bit_count() % 2 == 0)
    for m, b in zip(noncanonical, shifts, strict=True):
        v[m] += 1000 * b
        v[anchor(m)] -= 1000 * b
    return v


def pauli(mask):
    """Map a word to i^k X^x Z^z with the first spin at the low bit."""
    x = z = 0
    k = phase(mask)
    while mask:
        bit = mask & -mask
        j = bit.bit_length() - 1
        spin = 1 << (j // 2)
        x ^= spin
        z ^= spin - 1
        if j % 2:
            z ^= spin
            k += 1
        mask -= bit
    return x, z, k % 4


def walsh(values):
    """Evaluate the signed sums over Z masks on all computational basis inputs."""
    stride = 1
    while stride < len(values):
        for block in range(0, len(values), 2 * stride):
            for i in range(block, block + stride):
                a, b = values[i], values[i + stride]
                values[i], values[i + stride] = a + b, a - b
        stride *= 2


def matrices(n, v):
    """Realify each parity block of a Hermitian matrix as [[R,-I],[I,R]]."""
    d = 1 << (n // 2 - 1)
    # For each flip x, store real and imaginary coefficients indexed by z.
    flips = {}
    for mask, coeff in enumerate(v):
        if not coeff:
            continue
        x, z, k = pauli(mask)
        require(x.bit_count() % 2 == 0, "odd term")
        if x not in flips:
            flips[x] = ([0] * (2*d), [0] * (2*d))
        flips[x][k % 2][z] += coeff if k < 2 else -coeff

    blocks = [[[0] * (2*d) for _ in range(2*d)] for _ in range(2)]
    for x, (re, im) in flips.items():
        walsh(re)
        walsh(im)
        for j in range(2*d):
            a = blocks[j.bit_count() % 2]
            col, row = j // 2, (j ^ x) // 2
            a[row][col] = a[row + d][col + d] = re[j]
            a[row + d][col] = im[j]
            a[row][col + d] = -im[j]
    return blocks



def positive(a):
    """Construct an integer Gram matrix and check the residual row by row."""
    n = len(a)
    scale = 1 << 64
    factor = [[0] * n for _ in range(n)]
    # Leave one integer unit on the diagonal for rounding error.
    for i, row in enumerate(factor):
        for j in range(i + 1):
            s = scale * a[i][j] - sum(row[k] * factor[j][k] for k in range(j))
            if i == j:
                require(s > scale, f"nonpositive pivot {i}")
                row[j] = isqrt(s - scale)
            else:
                row[j] = s // factor[j][j]
    # By symmetry, accumulate each off-diagonal residual on both rows.
    margins = [0] * n
    for i, row in enumerate(a):
        left = factor[i]
        for j in range(i + 1):
            require(row[j] == a[j][i], "matrix is not symmetric")
            product = sum(x * y for x, y in zip(left, factor[j][:j+1]))
            residual = scale * row[j] - product
            if i == j:
                margins[i] += residual
            else:
                margins[i] -= abs(residual)
                margins[j] -= abs(residual)
    for i, margin in enumerate(margins):
        require(margin > 0, f"Gram residual fails at row {i}")


def verify(data):
    n = data["block"]
    den = data["den"]
    low, high = data["g"]
    m = data["margin"]
    for number in [n, den, low, high, m, *data["witness"], *data["left"], *data["right"]]:
        require(type(number) is int, "all inputs must be integers")
    require(n >= 6 and n % 2 == 0 and den > 0 and 0 < low < high and m > 0, "invalid data")
    for g, shifts in [(low, data["left"]), (high, data["right"])]:
        v = coefficients(data, g, shifts)
        v[0] -= 1000 * m
        for matrix in matrices(n, v):
            positive(matrix)
    norm = sum(map(abs, data["witness"]))
    require(norm > 0, "zero witness")
    bound = Fraction(m * m, (2 * (n - 2) - 1) * norm * norm)
    return low, high, bound


def main():
    start = None
    end = 0
    # Table in Appendix M. The entries are (n, margin, norm bound, density bound).
    rows = {
        (1225, 1230): (20, Fraction(39, 10000), Fraction(3139, 100), Fraction(4, 10**10)),
        (1230, 1245): (18, Fraction(7, 10000), Fraction(20), Fraction(3, 10**11)),
        (1245, 1255): (14, Fraction(9, 1000), Fraction(1078, 100), Fraction(3, 10**8)),
        (1254, 1274): (12, Fraction(29, 10000), Fraction(592, 100), Fraction(1, 10**8)),
    }
    for path in sorted(Path(__file__).parent.glob("block*.json")):
        c = json.loads(path.read_text())
        lo, hi, bound = verify(c)
        require((lo, hi) in rows, "unexpected interval certificate")
        n, margin, norm, lower = rows.pop((lo, hi))
        require(n == c["block"] and Fraction(c["margin"], c["den"]) == margin,
                "block or margin differs from the table")
        require(Fraction(sum(map(abs, c["witness"])), c["den"]) <= norm,
                "insufficient norm bound in the table")
        require(bound >= margin**2 / ((2*n - 5) * norm**2) >= lower,
                "incorrect density bound in the table")
        print(f"{path.name}  g in [{lo}/1000, {hi}/1000]  E/N > {bound}  (~{float(bound):.5g})")
        if start is None:
            start = lo
        else:
            require(lo <= end, "gap between certified intervals")
        end = max(end, hi)
    require(not rows, "missing interval certificate")
    # The elementary bound π > 3.14 suffices to check overlap.
    require(start is not None and end * 314 > 400000, "no overlap with g > 4/pi")
    difference = Fraction(3, 2) - 4 / Fraction(314159, 100000)
    require(difference > 0 and difference**2 > Fraction(514, 10000), "bound at g = 1.5")
    print(f"Together with the analytic estimate, E/N is positive for all g >= {start}/1000.")


if __name__ == "__main__":
    main()
