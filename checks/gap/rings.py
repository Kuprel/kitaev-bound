"""Write the Lean files that check the certificates for whole rings.

They have the form of the noise certificates in checks/cut, but a ring has no ends.
The files R* bound the cost of a localization on a ring. The files I* show that a
state of low energy has many runs of empty sites or many runs of bonds with J = 1.
Lean checks every statement written here.
"""

from pathlib import Path

from certificates import KERNEL, Tests, full, literal, read, tensors, tree

HERE = Path(__file__).resolve().parent
NOISE = ["R0000", "R0220", "R0400", "R0525", "R0620"]
COUNT = ["I0000", "I0350", "I0620"]
ROOT = 46341  # close to 2^16 / sqrt(2)


def data(writer, name, c, kind, numbers):
    """The matrices S, N, P and Q and the constants."""
    levels, body = len(c["P"]), ""
    single = [("S", 72)] + [("N", 14)] * ("N" in c)
    for label, width in single:
        body += f"def {name}{label} : Code := {literal(full(c[label]), width, width - 1)}\n"
    for k in range(levels):
        for label, key in [("P", "P"), ("R", "Q")]:
            body += f"def {name}{label}_{k} : Code := {literal(full(c[key][k]), 92, 91)}\n"
    body += f"def {name} : KitaevGap.Raw.{kind} where\n"
    body += f"  K := {levels}\n  D := {c['D']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2", *(label for label, _ in single)):
        body += f"  {label} := {name}{label}\n"
    for label in "PR":
        names = [f"{name}{label}_{k}" for k in range(levels)]
        body += f"  {label} := fun k => {tree(names, 'k')}\n"
    for label, key in [("C", "C"), *numbers]:
        body += f"  {label} := {c[key]}\n"
    writer.write(f"{name}Data", [f"Kitaev.Gap.{kind}", f"{name}Tensors"], body)


def good(writer, name, c, special, fields):
    """All tests together. The theorems `special` belong to only one of the two kinds."""
    order, count = 4 * len(c["R"]), len(c["P"])
    tests, kinds = Tests(writer, name, c["tests"]), {"lev": (order, "lev {}")}
    files = tests.levels(kinds, count, 10)
    files.append(f"{name}Ends")
    body = tests.one("bot", 0, 320, "(2^6)", "bot") + special
    writer.write(files[-1], [f"{name}Data"], body)
    body = tests.collected(kinds, count)
    body += f"theorem {name}_good : {name}.Good where\n  D0 := {KERNEL}\n  K13 := {KERNEL}\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by norm_num) {name}_rows\n"
    body += f"  u0 := one_of {name}_u0\n  z0 := one_row (z := 12) {name}_z0\n"
    for label, value in fields:
        body += f"  {label} := {value}\n"
    body += f"  bot := {name}_bot_0\n  lev := {name}k_lev\n"
    writer.write(f"{name}Good", [f"{name}Shift", f"{name}Rows", *files], body)


def noise(writer, name):
    c = read(name, HERE)
    tensors(writer, name, c, 5, 81, 2)
    data(writer, name, c, "RawR", [("νq", "nu"), ("dν", "dnu")])
    sizes = "21 12 5 256 17 320 81 16 12 16 14 13"
    use = " ".join(f"{name}.{label}" for label in ("gn", "gd", "Rc", "Uc", "N"))
    claim = f"cover {sizes} {use} KitaevGap.Raw.RawR.ij (v+2^18*q) j = true"
    body = f"theorem {name}_pn : pnB 84 42 12 14 13 {name}.N = true := {KERNEL}\n"
    body += f"theorem {name}_cv : ∀ v < 4, ∀ q < 2, ∀ j < 17, {claim} := {KERNEL}\n"
    fields = [("C0", KERNEL), ("u1", f"one_of {name}_u1"), ("z1", f"one_row (z := 13) {name}_z1")]
    fields += [("fp", f"fp_of {name}_fp"), ("pN", f"pn_of {name}_pn"), ("cN", f"{name}_cv")]
    good(writer, name, c, body, fields)


def count(writer, name):
    c = read(name, HERE)
    tensors(writer, name, c, 5, 81, 1)
    data(writer, name, c, "RawI", [("θ", "theta")])
    body, fields = "", []
    for label, v, odd in [("E", 13, "false"), ("O", 14, "true")]:  # words of even and odd parity
        word = f"iM 320 81 {name}Uc {v} x = if KitaevGap.Ring.pb 5 x = {odd} then {ROOT}^5 else 0"
        body += f"theorem {name}_u{label} : ∀ x < 2^5, {word} := {KERNEL}\n"
        step = f"(q = 0 ∧ o = {v}) ∨ (q = 1 ∧ o = {27 - v})"
        step = f"iM 256 17 {name}Rc {v} (2*o+q) = if {step} then {ROOT} else 0"
        body += f"theorem {name}_z{label} : ∀ q < 2, ∀ o < 15, {step} := {KERNEL}\n"
        fields += [(f"{a}{label}", f"{name}_{a}{label}") for a in "uz"]
    good(writer, name, c, body, fields)
