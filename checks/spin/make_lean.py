#!/usr/bin/env python3
"""Build the spin witness module from spin words and compare it to the Lean source."""

import argparse
from math import isqrt
from operator import mul
from pathlib import Path

SCALE = 1 << 32
TOL = 1 << 53
BIAS = 1 << 51
DEN = 100000
HERE = Path(__file__).resolve().parent


def zero(d):
    return [[0] * d for _ in range(d)]


def matrices(path):
    lines = Path(path).read_text().splitlines()
    n, den, lo, hi = map(int, lines[0].split())
    if not (den == DEN and 2 <= n <= 11 and 0 <= lo < hi <= DEN // 2):
        raise ValueError("invalid length, denominator or interval")
    d = 1 << n
    a, b0, b1 = zero(d), zero(d // 2), zero(d // 2)
    for line in lines[1:]:
        name, x, z, *values = line.split()
        x, z = int(x, 16), int(z, 16)
        if name == "A":
            targets = [a]
            if x.bit_count() % 2 != 1 or x >= d // 2 or not z & 1:
                raise ValueError("odd witness fails a boundary test")
        elif name == "B":
            targets = [b0, b1]
            if x.bit_count() % 2:
                raise ValueError("odd boundary correction")
        else:
            raise ValueError("unexpected operator name")
        size = len(targets[0])
        if min(x, z) < 0 or max(x, z) >= size or (x & z).bit_count() % 2:
            raise ValueError("invalid or nonsymmetric spin word")
        for target, c in zip(targets, map(int, values), strict=True):
            for j in range(size):
                target[j ^ x][j] += -c if (j & z).bit_count() % 2 else c
    return n, a, [(lo, b0), (hi, b1)]


def charge(n, t):
    d = 1 << n
    q = zero(d)
    for j in range(d):
        for i in range(n):
            s = 1 << i
            a = DEN - t
            if (j & (s - 1)).bit_count() % 2:
                a = -a
            if i:
                a += -t if (j & (s // 2 - 1)).bit_count() % 2 else t
            q[j ^ s][j] = a
    return q


def endpoint(n, a, t, b):
    d = 1 << n
    q = charge(n, t)
    qa = zero(d)
    for i, row in enumerate(q):
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(a[k]):
                    qa[i][j] += x * y
    g = zero(d)
    worst = 0
    for p in range(2):
        sector = [j for j in range(d) if j.bit_count() % 2 == p]
        rows = []
        for i in sector:
            r = []
            for j, prev in zip(sector, rows):
                diff = residual(qa, b, i, j) - sum(map(mul, r, prev))
                e = (diff + prev[-1] // 2) // prev[-1]
                worst = max(worst, abs(diff - prev[-1] * e))
                g[i][j] = e
                r.append(e)
            value = residual(qa, b, i, i) - sum(x * x for x in r)
            if value <= 0:
                raise ValueError(f"pivot {i} failed at {t}/{DEN}")
            g[i][i] = isqrt(value)
            r.append(g[i][i])
            rows.append(r)
            worst = max(worst, value - r[-1] ** 2)
    print(
        "Gram",
        t,
        "largest residual",
        worst,
        "max G",
        max(max(map(abs, row)) for row in g),
        flush=True,
    )
    if worst > TOL:
        raise ValueError("Gram tolerance exceeded")
    return q, g


def residual(qa, b, i, j):
    k = len(b)
    left = b[i % k][j % k] if i // k == j // k else 0
    right = b[i // 2][j // 2] if i % 2 == j % 2 else 0
    h = qa[i][j] + qa[j][i] + 2 * DEN * (left - right - (i == j))
    return SCALE * (h - SCALE * (i == j))


def encode(row):
    if any(abs(x) >= BIAS for x in row):
        raise ValueError("entry exceeds field width")
    mask = sum(1 << j for j, x in enumerate(row) if x)
    values = (x + BIAS for x in row if x)
    return mask + sum(x << (len(row) + 52 * j) for j, x in enumerate(values))


def packed(name, a, rows=False, local=True):
    data = ",\n    ".join(hex(encode(row)) for row in a)
    ty, fn = ("Rows", "rows") if rows else ("Code", "code")
    return (
        ("private " if local else "")
        + f"def {name} : {ty} := by_elab\n"
        + f"  return Data.{fn} #[\n    {data}]\n\n"
    )


def chunks(d):
    """Use separate kernel reductions for groups of 16 rows."""
    if d <= 16:
        return "(by decide +kernel)"
    branch = chunks(d // 2)
    return f"(splitRows {d // 2} (by rfl)\n      {branch}\n      {branch})"


def test(name, term, d):
    if d <= 128:
        return f"theorem {name} : {term} = true := by decide +kernel\n\n"
    kind = term.split()[0]
    text = f"theorem {name} : {term} = true := by\n  unfold {kind} square\n"
    if kind == "testData":
        return text + (
            "  rw [Bool.and_eq_true]\n  exact ⟨" + chunks(d // 2) + ",\n    " + chunks(d) + "⟩\n\n"
        )
    return text + "  exact " + chunks(d) + "\n\n"


def generate(path, name="Spin"):
    n, a, data = matrices(path)
    k = n - 1
    out = f"""import Kitaev.Chunks

/-!
# A spin witness on {n} sites

Generated from {Path(path).name}. All five tests use kernel reduction.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.Kitaev{name}
open KitaevPacking KitaevCheck

"""
    if n in (6, 7):
        # Keep the original modules byte-identical, including their provenance.
        out = out.replace("import Kitaev.Chunks", "import Kitaev.Check")
        out = out.replace(f"A spin witness on {n} sites", f"{name}-site witness for U6")
        out = out.replace(
            f"Generated from {Path(path).name}. All five tests use kernel reduction.",
            f"Generated by checks/kitaev/make_lean.py from kitaev_{data[1][0]}.txt.\n"
            "Each numeral encodes a sparse row. All tests use kernel reduction.",
        )
    out += packed("witness", a, rows=True, local=False)
    out += test("witness_ok", f"testA {k} witness", 1 << n)
    for tag, (t, b) in zip(("lo", "hi"), data):
        q, g = endpoint(n, a, t, b)
        out += packed(tag + "Q", q) + packed(tag + "B", b) + packed(tag + "G", g, rows=True)
        out += f"def {tag} : Endpoint := ⟨{tag}Q, {tag}B, {tag}G⟩\n\n"
        out += test(tag + "_data", f"testData {k} {t} {tag}", 1 << n)
        out += test(tag + "_gram", f"testGram {k} witness {tag}", 1 << n)
    out += f"end Theory.Kitaev{name}\n"
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    for last, name in [
        (44000, "Four"),
        (45500, "Six"),
        (45700, "Seven"),
        (45840, "Spin"),
        (45860, "SpinTen"),
    ]:
        src = HERE / f"spin_{last}.txt"
        # The overlapping ten-site check is an optional, separate Lean target.
        base = HERE if name == "SpinTen" else HERE.parents[1]
        target = base / "Kitaev" / f"{name}.lean"
        if not args.check:
            target.parent.mkdir(parents=True, exist_ok=True)
        data = generate(src, name).encode("utf-8")
        if args.check:
            if not target.is_file() or target.read_bytes() != data:
                raise SystemExit(f"Regenerate {target.name} using {Path(__file__).name}")
            print(f"Verified {target.name} ({len(data)} bytes)")
        else:
            target.write_bytes(data)
            print(f"Wrote {target.name} ({len(data)} bytes)")


if __name__ == "__main__":
    main()
