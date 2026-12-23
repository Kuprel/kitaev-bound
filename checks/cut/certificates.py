"""Write the Lean files that check the cut certificates, the noise certificates and the tables.

A certificate consists of integer matrices. Lean stores each of them as one number
and proves the matrix inequalities listed below with one kernel computation each.
That computation needs three small numbers (b, t, c), which the certificate also
contains. Nothing in this script has to be trusted, because Lean checks every
statement it writes.
"""

import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CUT = ["W062", "W058", "W047", "W032", "W016", "W000"]
NOISE = ["N062", "N043", "N000"]
KERNEL = "by decide +kernel"
STYLE = """set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.all false
"""


def read(name, folder=HERE):
    with gzip.open(folder / f"{name}.json.gz", "rt") as f:
        return json.load(f)


def full(rows):
    """A symmetric matrix from the rows of its upper triangle."""
    n = len(rows)
    return [[rows[min(i, j)][abs(i - j)] for j in range(n)] for i in range(n)]


def gram(a):
    """The product of the transpose of a with a."""
    columns = list(zip(*a))
    return [[sum(x * y for x, y in zip(r, s)) for s in columns] for r in columns]


def literal(matrix, width, shift):
    """All entries as one number, `width` bits each, with 2^shift added to every entry."""
    number, offset = 0, 1 << shift
    for row in reversed(matrix):
        for x in reversed(row):
            if not -offset <= x < offset:
                raise ValueError("an entry does not fit")
            number = number << width | x + offset
    return f"row {width * len(matrix[0])} (nat_lit {number:#x})"


def tree(items, variable, first=0):
    """Select items[variable - first] by comparisons."""
    if len(items) == 1:
        return items[0]
    half = (len(items) + 1) // 2
    small = tree(items[:half], variable, first)
    large = tree(items[half:], variable, first + half)
    return f"(cond (Nat.ble {first + half} {variable}) {large} {small})"


def cases(names, variable="k"):
    """A proof for every variable < len(names), given one name for each value."""
    lines = [f"fun {variable} h => match {variable}, h with"]
    lines += [f"  | {i}, _ => {name}" for i, name in enumerate(names)]
    lines += [f"  | m+{len(names)}, h => absurd h (by omega)"]
    return "\n".join(lines)


def corners(pattern):
    """The same for two variables with the values 0 and 1."""
    lines = ["fun s hs σ hσ => match s, hs, σ, hσ with"]
    lines += [f"  | {s}, _, {t}, _ => {pattern.format(s, t)}" for s in (0, 1) for t in (0, 1)]
    lines += [f"  | {s}, _, m+2, h => absurd h (by omega)" for s in (0, 1)]
    return "\n".join([*lines, "  | m+2, h, _, _ => absurd h (by omega)"])


class Writer:
    """Collects the names of the files it writes, each after the ones it imports."""

    def __init__(self, out):
        self.out, self.names = out, []

    def write(self, name, imports, body, space="Theory.KitaevCut.Cert", also="Block"):
        head = "".join(f"import {used}\n" for used in imports)
        text = f"{head}\n{STYLE}namespace {space}\nopen {also}\n\n{body}\nend {space}\n"
        (self.out / f"{name}.lean").write_text(text)
        self.names.append(name)


def tensors(writer, name, c, bits, shift, units):
    """The tensors L, R and the word matrix U, with the sparse matrices made from them.

    The first `units` rows of U from row 12 on hold a single word each.
    """
    left, right, words = c["L"], c["R"], c["U"]
    d, n = len(right), 1 << bits
    pairs = range(2 * d)
    rc = [[right[i][j % 2][j // 2] for j in pairs] for i in range(d)]
    lc = [[left[i][j // d][j % d] for j in pairs] for i in range(d)]
    rr = [[rc[p % d][a % (2 * d)] * (a // (2 * d) == p // d) for a in range(4 * d)] for p in pairs]
    ll = [
        [lc[p // 2][a // (2 * d) * d + a % (2 * d) // 2] * (a % 2 == p % 2) for a in range(4 * d)]
        for p in pairs
    ]
    e1 = [[words[p % d][x // 2] * (x % 2 == p // d) for x in range(2 * n)] for p in pairs]
    e2 = [[words[p // 2][x % n] * (x // n == p % 2) for x in range(2 * n)] for p in pairs]
    body = ""
    for label, matrix in [("Rc", rc), ("Lc", lc), ("RR", rr), ("LL", ll)]:
        body += f"def {name}{label} : Code := {literal(matrix, 256, 17)}\n"
    for label, matrix in [("Uc", words), ("E1", e1), ("E2", e2)]:
        body += f"def {name}{label} : Code := {literal(matrix, 320, shift)}\n"
    writer.write(f"{name}Tensors", ["Kitaev.Cut.Data"], body)

    use = f"{name}Rc {name}Lc {name}Uc"
    sizes = f"{d} {bits} 256 17 320 {shift}"
    body = f"theorem {name}_ten : tenB {sizes} {use} = true := {KERNEL}\n"
    writer.write(f"{name}Shift", [f"{name}Tensors"], body)
    more = f"{use} {name}RR {name}LL {name}E1 {name}E2"
    body = f"theorem {name}_rows : rowsB {sizes} {more} = true := {KERNEL}\n"
    for v in range(units):
        word = f"{n} {v} (Int.ofNat (Nat.pow 2 {16 * bits})) ({name}Uc {12 + v})"
        unit = f"{2 * d} (2*{12 + v}) (Int.ofNat (Nat.pow 2 16)) ({name}Rc {12 + v})"
        body += f"theorem {name}_u{v} : oneB 320 {shift} {word} = true := {KERNEL}\n"
        body += f"theorem {name}_z{v} : oneB 256 17 {unit} = true := {KERNEL}\n"
    if units == 2:
        sizes = "21 12 5 256 17 320 81"
        body += f"theorem {name}_fp : fpB {sizes} {name}Rc {name}Uc = true := {KERNEL}\n"
    writer.write(f"{name}Rows", [f"{name}Tensors"], body)


class Tests:
    """The matrix inequalities of one certificate, as statements `Ok w m T`."""

    def __init__(self, writer, name, numbers):
        self.writer, self.name, self.numbers = writer, name, numbers

    def one(self, label, k, width, order, statement):
        b, t, c = self.numbers[label][k]
        claim = f"theorem {self.name}_{label}_{k} : Ok {width} {order} ({self.name}.{statement})"
        return f"{claim} := ⟨{b}, {t}, {c}, {KERNEL}⟩\n"

    def levels(self, kinds, count, step):
        """The inequalities at every level, `step` levels to a file."""
        files = []
        for first in range(0, count, step):
            body = ""
            for k in range(first, min(count, first + step)):
                for label, (order, statement) in kinds.items():
                    body += self.one(label, k, 256, order, statement.format(k))
            files.append(f"{self.name}Level{first // step}")
            self.writer.write(files[-1], [f"{self.name}Data"], body)
        return files

    def collected(self, kinds, count):
        """One statement for all levels of each kind."""
        body = ""
        for label, (order, statement) in kinds.items():
            claim = f"∀ k < {count}, Ok 256 {order} ({self.name}.{statement.format('k')})"
            names = [f"{self.name}_{label}_{k}" for k in range(count)]
            body += f"theorem {self.name}k_{label} : {claim} := {cases(names)}\n"
        return body


def cut(writer, name):
    c = read(name)
    levels = len(c["CL"])
    s = [full(a) for a in c["S"]]
    lam = [full(a) for a in c["Lambda"]]
    tensors(writer, name, c, 6, 97, 1)

    def define(label, matrix, width):
        return f"def {name}{label} : Code := {literal(matrix, width, width - 1)}\n"

    body = ""
    for z in range(3):
        body += define(f"S{z}", s[z], 60) + define(f"L{z}", lam[z], 48)
        body += define(f"Y{z}", gram(lam[z]), 96)
    for k in range(levels):
        for label, key in [("P", "P"), ("R", "Q")]:
            for z in range(3):
                body += define(f"{label}{z}_{k}", full(c[key][z][k]), 80)
        for key in ("CL", "CR", "X"):
            body += define(f"{key}_{k}", full(c[key][k]), 80)
    body += f"def {name} : RawW where\n  K := {levels}\n  q := {c['q']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2"):
        body += f"  {label} := {name}{label}\n"
    for label, key in [("S", "S"), ("Λ", "L"), ("Y", "Y")]:
        body += f"  {label} := fun q => {tree([f'{name}{key}{z}' for z in range(3)], 'q')}\n"
    for key in "PR":
        rows = [tree([f"{name}{key}{z}_{k}" for k in range(levels)], "k") for z in range(3)]
        body += f"  {key} := fun q k => {tree(rows, 'q')}\n"
    for key in ("CL", "CR", "X"):
        body += f"  {key} := fun k => {tree([f'{name}{key}_{k}' for k in range(levels)], 'k')}\n"
    body += f"  E := {c['E']}\n  c := {c['c']}\n  c' := {c['c_hard']}\n  d0 := {c['d0']}\n"
    body += "  dr := fun s => cond (Nat.beq s 0) ({}) ({})\n".format(*c["d"])
    writer.write(f"{name}Data", [f"{name}Tensors"], body)

    tests = Tests(writer, name, c["tests"])
    kinds = {"flat": (52, "tFlat {}")}
    for a in (0, 1):
        for b in (0, 1):
            kinds[f"seg{a}{b}"] = (52, f"tSeg {a} {b} {{}}")
    kinds |= {"lcl": (26, "tCL {}"), "lcr": (26, "tCR {}"), "lx": (26, "tX {}")}
    kinds |= {"sh": (13, "tSh {}")}
    files = tests.levels(kinds, levels, 8)
    ends = [("bflat", "bFlat"), ("bseg00", "bSeg 0 0"), ("bseg01", "bSeg 0 1")]
    ends += [("bseg10", "bSeg 1 0"), ("bseg11", "bSeg 1 1")]
    ends = [(label, "(2^7)", statement) for label, statement in ends]
    ends += [("left", "(2^6)", "cLeft"), ("right", "(2^6)", "cRight"), ("hard", "(2^6)", "cHard")]
    for i, part in enumerate([ends[:2], ends[2:4], ends[4:]]):
        body = "".join(tests.one(label, 0, 320, order, text) for label, order, text in part)
        for q in range(3) if i == 2 else ():
            y, a = f"({name}.Y {q})", f"({name}.Λ {q})"
            body += f"theorem {name}_sy{q} : symB 48 47 32 {a} = true := {KERNEL}\n"
            body += f"theorem {name}_yy{q} : squB 96 95 48 47 32 {y} {a} = true := {KERNEL}\n"
        files.append(f"{name}Ends{i}")
        writer.write(files[-1], [f"{name}Data"], body)

    body = tests.collected(kinds, levels)
    body += f"theorem {name}_good : {name}.Good where\n"
    body += f"  q0 := {KERNEL}\n  K5 := {KERNEL}\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by norm_num) {name}_rows\n"
    body += f"  sy := {cases([f'sym_of {name}_sy{q}' for q in range(3)], 'q')}\n"
    body += f"  yy := {cases([f'squ_of {name}_yy{q}' for q in range(3)], 'q')}\n"
    body += f"  u0 := one_of {name}_u0\n  z0 := one_row (z := 12) {name}_z0\n"
    body += f"  bflat := {name}_bflat_0\n  bseg := {corners(name + '_bseg{}{}_0')}\n"
    body += f"  flat := {name}k_flat\n  seg := {corners(name + 'k_seg{}{}')}\n"
    for label in ("left", "right", "hard"):
        body += f"  {label} := {name}_{label}_0\n"
    for label in ("lcl", "lcr", "lx", "sh"):
        body += f"  {label} := {name}k_{label}\n"
    body += f"theorem {name}_node : NodeW {name}.num := NodeW.of {name}_good ({KERNEL})\n"
    writer.write(f"{name}Good", ["Kitaev.Cut.Range", f"{name}Shift", f"{name}Rows", *files], body)


def noise(writer, name):
    c = read(name)
    levels = len(c["P"])
    tensors(writer, name, c, 5, 81, 2)
    la, lb = full(c["La"]), full(c["Lb"])
    body = ""
    single = [("S", full(c["S"]), 72), ("SL", full(c["SL"]), 52), ("SR", full(c["SR"]), 52)]
    single += [("La", la, 52), ("Lb", lb, 52), ("Ya", gram(la), 104), ("Yb", gram(lb), 104)]
    single += [("N", full(c["N"]), 14)]
    for label, matrix, width in single:
        body += f"def {name}{label} : Code := {literal(matrix, width, width - 1)}\n"
    family = [("P", "P"), ("R", "Q"), ("CL", "CL"), ("CR", "CR")]
    for k in range(levels):
        for label, key in family:
            body += f"def {name}{label}_{k} : Code := {literal(full(c[key][k]), 92, 91)}\n"
    body += f"def {name} : RawN where\n  K := {levels}\n  D := {c['D']}\n  u := {c['u']}\n"
    for label in ("Rc", "Lc", "Uc", "RR", "LL", "E1", "E2", *(label for label, _, _ in single)):
        body += f"  {label} := {name}{label}\n"
    for label, _ in family:
        names = [f"{name}{label}_{k}" for k in range(levels)]
        body += f"  {label} := fun k => {tree(names, 'k')}\n"
    for label, key in [("C", "C"), ("νq", "nu"), ("dν", "dnu"), ("c1", "c1"), ("c2", "c2")]:
        body += f"  {label} := {c[key]}\n"
    writer.write(f"{name}Data", [f"{name}Tensors"], body)

    tests = Tests(writer, name, c["tests"])
    kinds = {"lev": (84, "lev {}"), "lcl": (42, "tCL {}"), "lcr": (42, "tCR {}")}
    files = tests.levels(kinds, levels, 6)
    files += [f"{name}Ends0", f"{name}Ends1"]
    writer.write(files[-2], [f"{name}Data"], tests.one("sr", 0, 192, "(2^8)", "sr"))
    body = tests.one("bot", 0, 320, "(2^6)", "bot") + tests.one("left", 0, 320, "(2^5)", "left")
    body += tests.one("right", 0, 320, "(2^5)", "right") + tests.one("sl", 0, 192, "(2^6)", "sl")
    for label, claim in [("C0", f"0 < {name}.C"), ("K9", f"9 ≤ {name}.K"), ("D0", f"0 < {name}.D")]:
        body += f"theorem {name}_{label} : {claim} := {KERNEL}\n"
    for i, n in [("a", 4), ("b", 8)]:
        a, y = f"{name}.L{i}", f"{name}.Y{i}"
        body += f"theorem {name}_s{i} : symB 52 51 {n} {a} = true := {KERNEL}\n"
        body += f"theorem {name}_y{i} : squB 104 103 52 51 {n} {y} {a} = true := {KERNEL}\n"
    body += f"theorem {name}_pn : pnB 84 42 12 14 13 {name}.N = true := {KERNEL}\n"
    sizes = "21 12 5 256 17 320 81 16 8 12 14 13"
    use = " ".join(f"{name}.{label}" for label in ("gn", "gd", "Rc", "Uc", "N"))
    claim = f"cover {sizes} {use} RawN.ij (v+2^14*q) j = true"
    body += f"theorem {name}_cv : ∀ v < 4, ∀ q < 2, ∀ j < 13, {claim} := {KERNEL}\n"
    writer.write(files[-1], [f"{name}Data"], body)

    body = tests.collected(kinds, levels)
    body += f"theorem {name}_good : {name}.Good where\n"
    body += f"  D0 := {name}_D0\n  K9 := {name}_K9\n  C0 := {name}_C0\n"
    body += f"  ten := ten_of {name}_ten\n  rows := rows_of (by norm_num) {name}_rows\n"
    body += f"  u0 := one_of {name}_u0\n  u1 := one_of {name}_u1\n"
    body += f"  z0 := one_row (z := 12) {name}_z0\n  z1 := one_row (z := 13) {name}_z1\n"
    body += f"  fp := fp_of {name}_fp\n  pN := pn_of {name}_pn\n  cN := {name}_cv\n"
    body += f"  sa := sym_of {name}_sa\n  sb := sym_of {name}_sb\n"
    body += f"  ya := squ_of {name}_ya\n  yb := squ_of {name}_yb\n"
    for label in ("bot", "left", "right", "sl", "sr"):
        body += f"  {label} := {name}_{label}_0\n"
    for label in kinds:
        body += f"  {label} := {name}k_{label}\n"
    good = f"NodeN.of {name}_good ({KERNEL}) ({KERNEL})"
    body += f"theorem {name}_node : NodeN {name}.num := {good}\n"
    writer.write(f"{name}Good", ["Kitaev.Cut.Range", f"{name}Shift", f"{name}Rows", *files], body)
