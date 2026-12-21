"""Exact scalar checks for the wider periodic gap in the appendices.

The argument connecting these inequalities to the operators is in the paper.
All decimals in the proof are terminating rationals.
"""

from fractions import Fraction as F
from math import ceil


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def up(x):
    """Round outwards to keep the denominators of sums small."""
    scale = 10**26
    return F(ceil(x * scale), scale)


def exp_bound(x):
    """Upper bound on exp(x) using the ratio of successive Taylor terms."""
    check(0 <= x <= 30, "exponential domain")
    term = total = F(1)
    for j in range(1, 81):
        term *= x / j
        total += term
    return up(total + 2 * term * x / 81)


T = 400
r = 140_000
L = 24_000
d = 2_200
s = F(2, 9997)
b = F(725, 10**10)
gamma = F(1, 200)
c = 130
factor = F(1001, 1000)
rate = 285_000
scale = 1300
bins = 256


def pin_and_speed():
    N, R = 2**30, 65536
    pin = F(3, 25)
    gap = F(119, 1000)
    check(pin * (F(1021, 1024) - F(1158, N)) >= gap * (1 + F(187, N)),
          "reference gap")
    check((2 + F(256, R)) / gap <= 17, "short ring")
    check(2 / pin * (2 + F(255, R)) + F(3500 * 4, 2**54) <= 34, "defect")
    check(F(101, 100) * 34 + F(37 * 2, 32) <= 37, "recursion")
    v, ratio = F(18, 5), F(32, 25)
    check(2 * F(13, 25) + 2 * ratio <= v, "one extra site")
    check(2 * F(51, 50) + 2 * ratio <= v * ratio, "two extra sites")
    check(exp_bound(v * 4 / 21) < 2, "light cone")
    check(10 * gamma * T == 4 * 3 + 16 * F(1, 2), "filter cutoff")


def mass():
    # On [0,1] the degree-six minorant at 3u or u/2 is nonnegative.
    # Multiply as polynomials in u^2 and integrate exactly.
    poly = [F(1)]
    for a in [F(3)] * 4 + [F(1, 2)] * 16:
        term = [1, -a**2 / 6, a**4 / 120, -a**6 / 5040]
        check(sum(term) > 0, "positive sinc minorant at the right endpoint")
        out = [F(0)] * (len(poly) + 3)
        for i, p in enumerate(poly):
            for j, t in enumerate(term):
                out[i+j] += p * t
        poly = out
    check(2 * sum(p / (2*i + 1) for i, p in enumerate(poly)) > F(33, 50),
          "normalization")
    check(F(100 * 2**16, 33 * 3**4 * 19) <= c, "power tail")


def sinc(a, z):
    """Upper bound on |sinc| throughout [a,z], using 3.14159 < pi < 3.14160."""
    if z <= 3:
        return 1 - a**2 / 6 + a**4 / 120 - a**6 / 5040 + a**8 / 362880
    k = round(a / F(314159, 100000))
    distance = max(z - k * F(314159, 100000), k * F(314160, 100000) - a)
    return min(1, distance) / a


def radius(u):
    return 65 + 2100 * u


def early_rate():
    """Bound the integrated crossing rate uniformly for q >= 1."""
    tail = up(F(c, 9**19))
    integral = F(0)
    for i in reversed(range(9 * bins)):
        x, y = F(i, bins), F(i + 1, bins)
        f = F(100, 33) * sinc(3*x, 3*y)**4 * sinc(x/2, y/2)**16
        tail = min(1, tail + up(f / bins))
        weight = (scale + 1) * (exp_bound(2 * radius(y) / scale) - 1)
        integral += tail * weight / bins
    # For 9 < u <= 9q use (65 + 2100u)/q <= 65 + 2100*9.
    far = 2 * exp_bound(F(2 * radius(9), scale)) * c * (
        F(65, 18 * 9**18) + F(2100, 17 * 9**17)
    )
    return 2 * T * factor * (integral + far)


def main():
    pin_and_speed()
    mass()
    check(exp_bound(F(2, scale)) < F(4, 3), "geometric ratio")
    check(F(1536, 2**64) * (1 / (1 - F(2, 3))**2 - 1) < (factor - 1) / 2,
          "shell corrections")
    actual = early_rate()
    check(actual <= rate, "early rate")
    print(f"Crossing rate < {ceil(actual):,} <= {rate:,}")

    # At m = r*q^2 with h <= 31000*q, the exponent is <= -26 - 16(q-1).
    check(F(r - 31000, scale) - rate * s >= 26, "initial exponent")
    check(F(r, scale) >= 16, "exponent slope")
    check(F(27, 10)**26 * 7 > 10**12, "exp(-26) bound")
    late = s * T * factor * c * (
        F(2 * r + 131, 18 * 9**18) + F(4200, 17 * 9**17)
    )
    check(late < F(3, 10**12), "late times")
    error = F(1, 10**11)
    check(L // 2 + 19000 == 31000 and 19000 - 2100 * 9 >= 100, "filter support")
    filtered = 12 * (F(512, 2**100) + F(c, 9**19))
    check(filtered < F(1, 10**14), "filter at buffer radius")
    check(d * s * (F(1, 10**14) + 13 * error) <= b / 512, "pointwise tail")
    check(2 * s + F(1, d) <= F(1, 96), "local square domain")

    # Vacuum matrix element at m = floor(N/3).
    m = (2**30) // 3
    check(2 * error * r**8 / m**6 <= F(1, 2**31), "polynomial tail")
    check(16 * F(1, 2**31) + 4 * F(1, 2**36) <= F(1, 2**24), "edge sum")
    check(F(1, 2) * F(1, 2**24)**2 == F(1, 2**49), "total energy")
    check(F(1, 2**49 * (2**30)**2) <= gamma / 40, "low block")

    stretch = 1 + d * s
    beta = s / (2 * d) + s**2 / 2 + d * s**3 / 6
    cost = stretch * gamma / (2 * 2**30) + beta + 5 * d * s / ((L + 1)**2 - 4)
    check(cost <= b, "one-sided bound")
    separation = (1 - 37 * r * b) * F(119, 1000) / stretch
    check(separation >= F(41, 4) * gamma, "separation")
    check(F(41, 4) - F(1, 40) >= 10 + F(1, 20), "continuation margin")
    alpha = 1 / (2 * (1 + s))
    check(alpha == F(1, 2) - F(1, 9999) < F(4999, 10000), "left endpoint")
    check(F(41, 4) * gamma * (2 * alpha)**2 > F(51, 1000), "physical gap")
    print(f"Left endpoint {alpha} < 0.4999. Physical gap > 0.051.")
    # Theorem 9. Check the exponent at the smallest ring. For larger
    # rings, 2/(N log 2) < 4/N bounds the derivative of 2 log_2 N.
    N = 2**30
    check(256 + 6 <= 4 * 66 and 66 <= 2**7, "Gaussian prefactor")
    for delta, k in ((F("0.00656"), 2503), (F("0.051"), 324)):
        check(delta / (F("8.2") + delta) > F(2, k), "decay rate")
        check(7 + 2 * 30 + F(4, k) <= F(N, k * (k+1)), "initial exponent")
        check(exp_bound(F(1, 2)) < 2 and F(4, N) <= F(1, k * (k+1)), "slope")
        print(f"Exponential bound E_N <= 2^(-N/{k+1}) for N >= 2^30.")
    print("All rational inequalities passed.")


if __name__ == "__main__":
    main()
