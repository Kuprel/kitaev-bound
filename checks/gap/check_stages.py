"""Cross-check the continuation data with exact rational arithmetic.

Read the five integers per step from the Lean certificate. Reconstruct the
states directly from the real-variable bounds in Parameters.lean and compare
all nine endpoints with Milestones.lean. No Lean installation is required.
"""

from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import re


STAGES = Path(__file__).resolve().parents[2] / "Kitaev" / "Stages"
INITIAL = (0, 41100, 0, 0, 0, 0, 10**8)
GAP = Q("0.123874")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def step(previous, record):
    """Return the next fixed-point state and the radius it requires."""
    ticks, scale, d, b, c = record
    t, old_scale, j, k, u, v, retained = previous
    s, h, a = Q(t + ticks, 10**9), Q(ticks, 10**9), Q(scale, 10**5)
    require(0 <= h <= Q(1, 1000000) and s <= Q(1, 620), "time")
    require(0 < old_scale <= scale <= 10**6, "scale")
    require(210 <= d <= 6500 and 400 <= b <= 22000, "multiplier or taper")
    require(c >= 0, "reserve")

    j += ceil(10**6 * h * (33228*a**2 + 2800*a))
    k += ceil(10**6 * h * (37080*a**3 + 2720*a**2))
    u += ceil(10**6 * h * (40000*a**5 + 2291*a**4))
    v += ceil(10**12 * h * 21907*a**17)
    J, K, U, V = Q(j, 10**6), Q(k, 10**6), Q(u, 10**6), Q(v, 10**12)
    require(3*s/4 + J/100000 <= Q(47, 20000), "exposure")

    broad = (106 + b + 975*(a*(29 + J) + K) - 4096)/3
    tail = Q("0.979")*J + Q("0.87")*K/a + U/a**3 + V/a**15
    short = 110 + b + 585*a*(Q(c, 20) + tail/2)
    radius = max(2500, ceil(broad), ceil(short))
    require(radius <= 850000, "radius")
    # exp(1/20) is at least 1.05127.
    leakage = Q(51, 10**9) + Q("1.71") / Q("1.05127")**c
    require(d*leakage <= Q("0.02"), "leakage")

    curvature = Q(1521, 4000) + Q(31, 10*d)
    charge = (curvature*(h/d + h**2 + d*h**3/3)
              + d*Q(5, 16*(2*b)**2)*h + Q(1, 10**14))
    loss = (Q("33.370")*radius + 2714 + 12280*a)*charge
    rest = floor((retained - 10**8 * loss)/(1 + d*h))
    require(0 <= rest <= retained, "retained coefficient")
    require(GAP*a*rest >= Q("0.050001")*10**8, "filter separation")
    return (t + ticks, scale, j, k, u, v, rest), radius


def numbers(text):
    return tuple(map(int, text.split(",")))


def check(data, claims):
    stops = re.findall(r"def stop(\d+) : Mark := ⟨([\d, ]+)⟩", data)
    segments = re.findall(r"def inputs_stop(\d+) : List Input :=\s*\[([^\]]+)\]", data)
    bounds = re.findall(r"theorem span_(\d+) : Span \((\d+/\d+)\) (0\.\d+)", claims)
    require(len(stops) == len(segments) == len(bounds) == 9, "missing segment")
    state = INITIAL
    count = 0
    for (label, stop), (name, rows), (tag, end, gap) in zip(stops, segments, bounds):
        require(label == name == tag, "mismatched segment names")
        entries = re.findall(r"⟨([\d, ]+)⟩", rows)
        require(entries and not re.sub(r"⟨[\d, ]+⟩|[,\s]", "", rows), "unreadable rows")
        for entry in entries:
            count += 1
            try:
                state, _ = step(state, numbers(entry))
            except ValueError as exc:
                raise ValueError(f"step {count} in {label}: {exc}") from exc
        require(state == numbers(stop), f"wrong endpoint in {label}")
        left = 1/(2*(1 + Q(state[0], 10**9)))
        require(left == Q(end) < Q("0." + tag), f"coupling {label}")
        require(0 < Q(gap) < (2*left)**2 * GAP * state[-1]/10**8, f"gap {label}")
        yield count, left, gap
    require(count == 4073, "wrong number of steps")


if __name__ == "__main__":
    certificate = (STAGES / "ProofData.lean").read_text(encoding="utf-8")
    results = (STAGES / "Milestones.lean").read_text(encoding="utf-8")
    for n, alpha, delta in check(certificate, results):
        print(f"{n:4d} steps   left = {str(alpha):>17}   gap > {delta}")
