"""Write the Lean files that check the certificates for chains between two empty runs.

A chain with n sites is described by n+1 spins, and a site is empty exactly when its
two spins agree. Every matrix keeps the first and the last spin of a word, so it splits
into blocks. The files W* bound the energy of a chain, and the files N* bound the cost
of a localization. As in checks/cut, Lean proves each matrix inequality with one kernel
computation, and nothing in this script has to be trusted.
"""

from pathlib import Path

from certificates import KERNEL, cases, full, gram, literal, read, tree

HERE = Path(__file__).resolve().parent
ENERGY = ["W0000", "W0165", "W0245", "W0325", "W0400", "W0470", "W0525", "W0580", "W0620"]
NOISE = ["N0000", "N0200", "N0430", "N0530", "N0620"]
SPACE = "Theory.KitaevGap.LCert"
ALSO = "KitaevCut KitaevCut.Cert\nopen KitaevCut.Block (Code)"
EVEN = 10  # the vectors with an even number of filled sites come first
TENSOR, WORD, LEVEL = (256, 17), (320, 97), (80, 79)  # bits of an entry, position of its sign
TWO = (0, 1)


def stack(blocks, change=lambda a: a):
    """Symmetric blocks, given by their upper triangles, one below the other."""
    return [row for block in blocks for row in change(full(block))]


def table(entry, rows, columns):
    return [[entry(i, j) for j in range(columns)] for i in range(rows)]


def pairs(term):
    """A proof for two variables with the values 0 and 1."""
    lines = ["fun s hs t ht => match s, hs, t, ht with"]
    lines += [f"  | {s}, _, {t}, _ => {term(s, t)}" for s in TWO for t in TWO]
    lines += ["  | m+2, h, _, _ => absurd h (by omega)", "  | _, _, m+2, h => absurd h (by omega)"]
    return "\n".join(lines)


def single(term):
    return cases([term(s) for s in TWO], "s")


class Files:
    """What the two kinds of certificates have in common."""

    def __init__(self, writer, name, sites, library):
        self.writer, self.name, self.library = writer, name, library
        self.c = read(name, HERE)
        self.n, self.d, self.levels = sites, len(self.c["R"]), len(self.c["CL"])
        self.body = ""

    def write(self, part, imports):
        self.writer.write(self.name + part, imports, self.body, SPACE, ALSO)
        self.body = ""
        return self.name + part

    def matrix(self, label, matrix, size):
        self.body += f"def {self.name}{label} : Code := {literal(matrix, *size)}\n"

    def theorem(self, label, claim, proof=KERNEL):
        self.body += f"theorem {self.name}_{label} : {claim} := {proof}\n"

    def choose(self, label, count, variable):
        return tree([f"{self.name}{label}_{k}" for k in range(count)], variable)

    def tensors(self):
        """The tensors on spins, made from those on sites, and their blocks."""
        left, right, words, d, n = self.c["L"], self.c["R"], self.c["U"], self.d, self.n
        parity, m, name = [int(a >= EVEN) for a in range(d)], 2 * d, self.name

        def last(t, p):
            """Vector p among those with last spin t."""
            return EVEN + p if t else p + d * (p >= EVEN)

        def rc(i, j):
            (s, a), (r, o) = divmod(i, d), divmod(j // 2, d)
            return right[a][j % 2 ^ s ^ parity[o]][o] if r == s else 0

        def lc(i, j):
            (s, a), (r, o) = divmod(i, d), divmod(j, d)
            return left[a][s ^ r % 2][o] if r // 2 == s else 0

        def uc(i, x):
            s, a = divmod(i, d)
            return words[a][(x ^ x >> 1) % 2**n] if x % 2 == s else 0

        self.matrix("Rc", table(rc, m, 2 * m), TENSOR)
        self.matrix("Lc", table(lc, m, 2 * m), TENSOR)
        self.matrix("Uc", table(uc, m, 2 ** (n + 1)), WORD)
        ends = table(lambda p, i: lc(last(1, p), i // d * m + last(1, i % d)), d, m)
        self.matrix("LX", ends, TENSOR)
        blocks = [
            ("RR", m, TENSOR, lambda t, p, i: rc(last(t, p), 2 * i + t)),
            ("LL", m, TENSOR, lambda s, p, i: lc(s * d + p, s * m + i)),
            ("RL", m, TENSOR, lambda s, p, i: rc(s * d + p, 2 * (s * d + i % d) + i // d)),
            ("E1", 2**n, WORD, lambda t, p, x: uc(last(t, p), x + 2**n * t)),
            ("E2", 2**n, WORD, lambda s, p, x: uc(s * d + p, s + 2 * x)),
        ]
        for label, columns, size, entry in blocks:
            for t in TWO:
                rows = table(lambda p, i, t=t, entry=entry: entry(t, p, i), d, columns)
                self.matrix(f"{label}_{t}", rows, size)
            choice = f"cond (Nat.beq t 0) {name}{label}_0 {name}{label}_1"
            self.body += f"def {name}{label} : ℕ → Code := fun t => {choice}\n"
        return self.write("Tensors", [self.library])

    def shifts(self, special, positive=False, parts=3):
        """Words can be extended on both sides, and the blocks are the stated ones."""
        name, d, files = self.name, self.d, []
        size, use = f"({self.n - 1}+2) 256 17 320 97", f"{name}Rc {name}Lc {name}Uc"
        for part in range(parts):
            for i in range(part, 2 * d, parts):
                self.theorem(f"tA{i}", f"ten1B (2*{d}) {size} {use} {i} = true")
                self.theorem(f"tB{i}", f"ten2B (2*{d}) 256 17 {name}Rc {name}Lc {i} = true")
            if part == 0:
                more = " ".join(name + a for a in ("RR", "LL", "RL", "LX", "E1", "E2"))
                self.theorem("ends", f"endsB {EVEN} {d} {size} {name}Rc {name}Uc = true")
                self.theorem("rows", f"rowsLB {EVEN} {d} {size} {use} {more} = true")
                if positive:
                    self.theorem("pos", f"posLB (2*{d}) {size} Jn {name}Rc {name}Uc = true")
                for i, (row, word) in enumerate(special):  # these vectors hold a single word
                    one = f"(Int.ofNat (Nat.pow 2 {16 * self.n})) ({name}Uc {row})"
                    self.theorem(f"u{i}", f"oneB 320 97 (2^({self.n - 1}+2)) {word} {one} = true")
                    one = f"(Int.ofNat (Nat.pow 2 16)) ({name}Rc {row})"
                    self.theorem(f"z{i}", f"oneB 256 17 (2*(2*{d})) (2*{row}) {one} = true")
            files.append(self.write(f"Shift{part}", [name + "Tensors"]))
        return files

    def structure(self, kind, singles, families, numbers):
        """The certificate as one object."""
        self.body += f"def {self.name} : {kind} where\n  K := {self.levels - 1}\n"
        self.body += f"  D := {self.c['D']}\n  u := {self.c['u']}\n"
        for label in ("Rc", "Lc", "Uc", "LX", "RR", "LL", "RL", "E1", "E2", *singles):
            self.body += f"  {label} := {self.name}{label}\n"
        for label, value in families:
            self.body += f"  {label} := {value}\n"
        for label, key in numbers:
            self.body += f"  {label} := {self.c[key]}\n"

    def tests(self, kinds, parts, more):
        """One theorem for every test, distributed over several files."""
        files, labels = [], list(self.c["tests"])
        for part in range(parts):
            for label in labels[part::parts]:
                b, t, c = self.c["tests"][label]
                kind, *arguments = label.split("_")
                width, order, term = kinds[kind]
                claim = f"Ok {width} {order} ({' '.join([f'{self.name}.{term}', *arguments])})"
                self.theorem(label, claim, f"⟨{b}, {t}, {c}, {KERNEL}⟩")
            if part == 0:
                more()
            files.append(self.write(f"Level{part}", [self.name + "Data"]))
        return files

    def every(self, label, claim, term):
        """One statement for all levels."""
        names = [term(k) for k in range(self.levels)]
        self.theorem(label, f"∀ k < {self.levels}, {claim}", cases(names))

    def good(self, special):
        """The start of the proof that all tests hold."""
        name, m = self.name, 2 * self.d
        ten = [f"({cases([f'{name}_{a}{i}' for i in range(m)], 'i')})" for a in ("tA", "tB")]
        self.body += f"theorem {name}_good : {name}.Good where\n  D0 := {KERNEL}\n"
        self.body += f"  ten := ten_of' {ten[0]} {ten[1]}\n"
        self.body += f"  ends := ends_of {name}_ends\n  rows := rowsL_of {name}_rows\n"
        for i, (row, _) in enumerate(special):
            self.body += f"  u{i} := one_of {name}_u{i}\n"
            self.body += f"  z{i} := one_row (z := {row}) {name}_z{i}\n"

    def fields(self, items):
        for label, value in items:
            self.body += f"  {label} := {value}\n"


def energy(writer, name):
    f = Files(writer, name, 6, "Kitaev.Gap.LData")
    c, d, count, special = f.c, f"(2*{f.d})", f.levels, [(9, 0)]
    f.tensors()
    files = f.shifts(special)
    for q in range(3):
        f.matrix(f"S_{q}", stack(c["S"][q]), (52, 51))
        f.matrix(f"Λ_{q}", stack(c["Lambda"][q]), (48, 47))
        f.matrix(f"Y_{q}", stack(c["Lambda"][q], gram), (96, 95))
        for k in range(count):
            f.matrix(f"P_{q}_{k}", stack(c["P"][q][k]), LEVEL)
            f.matrix(f"R_{q}_{k}", stack(c["Q"][q][k]), LEVEL)
    for k in range(count):
        f.matrix(f"CL_{k}", full(c["CL"][k]), LEVEL)
        f.matrix(f"CR_{k}", stack(c["CR"][k]), LEVEL)
        f.matrix(f"X_{k}", full(c["X"][k]), LEVEL)
    families = [(a, f"fun q => {f.choose(a, 3, 'q')}") for a in ("S", "Λ", "Y")]
    for a in ("P", "R"):
        parts = [f.choose(f"{a}_{q}", count, "k") for q in range(3)]
        families.append((a, f"fun q k => {tree(parts, 'q')}"))
    families += [(a, f"fun k => {f.choose(a, count, 'k')}") for a in ("CL", "CR", "X")]
    families.append(("dr", "fun v => cond (Nat.beq v 0) ({}) ({})".format(*c["d"])))
    f.structure("RawW", [], families, [("E", "E"), ("c", "c"), ("c'", "c_hard"), ("d0", "d0")])
    f.write("Data", [name + "Tensors"])

    def more():
        for q in range(3):
            y, a = f"{name}Y_{q}", f"{name}Λ_{q}"
            f.theorem(f"sy{q}", f"symL 48 47 (2^4) {a} = true")
            f.theorem(f"yy{q}", f"squL 96 95 48 47 (2^4) {y} {a} = true")

    word, level = ("320", "(2^6)"), ("256", d)
    kinds = {"bflat": (*word, "bFlat"), "bseg": (*word, "bSeg"), "left": (*word, "cLeft")}
    kinds |= {"right": (*word, "cRight"), "hard": (*word, "cHard"), "flat": (*level, "tFlat")}
    kinds |= {"seg": (*level, "tSeg"), "cl": (*level, "tCL"), "cr": (*level, "tCR")}
    kinds |= {"x": (*level, "tX"), "sh": ("256", f.d, "tSh"), "meet": ("256", f.d, "tM")}
    files += f.tests(kinds, 8, more)

    both, own = "∀ s < 2, ∀ t < 2, Ok", name + "_"
    for k in range(count):
        proof = pairs(lambda s, t, k=k: f"{own}flat_{k}_{s}_{t}")
        f.theorem(f"flat{k}", f"{both} 256 {d} ({name}.tFlat {k} s t)", proof)
        f.theorem(
            f"cr{k}",
            f"∀ s < 2, Ok 256 {d} ({name}.tCR {k} s)",
            single(lambda s, k=k: f"{own}cr_{k}_{s}"),
        )
    f.every("flat", f"{both} 256 {d} ({name}.tFlat k s t)", lambda k: f"{own}flat{k}")
    for v in TWO:
        for e in TWO:
            for k in range(count):
                proof = pairs(lambda s, t, k=k, a=f"{own}seg_{v}_{e}": f"{a}_{k}_{s}_{t}")
                claim = f"{both} 256 {d} ({name}.tSeg {v} {e} {k} s t)"
                f.theorem(f"seg{v}{e}_{k}", claim, proof)
            claim = f"{both} 256 {d} ({name}.tSeg {v} {e} k s t)"
            f.every(f"seg{v}{e}", claim, lambda k, a=f"{own}seg{v}{e}": f"{a}_{k}")
            proof = pairs(lambda s, t, a=f"{own}bseg_{v}_{e}": f"{a}_{s}_{t}")
            f.theorem(f"bseg{v}{e}", f"{both} 320 (2^6) ({name}.bSeg {v} {e} s t)", proof)
    f.every("lcl", f"Ok 256 {d} ({name}.tCL 0 k)", lambda k: f"{own}cl_0_{k}")
    f.every("lcr", f"∀ s < 2, Ok 256 {d} ({name}.tCR k s)", lambda k: f"{own}cr{k}")
    f.every("lx", f"Ok 256 {d} ({name}.tX k)", lambda k: f"{own}x_{k}")
    f.every("lsh", f"Ok 256 {f.d} ({name}.tSh k)", lambda k: f"{own}sh_{k}")
    f.good(special)
    three = range(3)
    items = [("K5", KERNEL)]
    items += [("sy", cases([f"symL_of {own}sy{q}" for q in three], "q"))]
    items += [("yy", cases([f"squL_of {own}yy{q}" for q in three], "q"))]
    items += [("bflat", pairs(lambda s, t: f"{own}bflat_{s}_{t}")), ("flat", own + "flat")]
    items += [(a, pairs(lambda v, e, a=a: f"{own}{a}{v}{e}")) for a in ("bseg", "seg")]
    items += [(a, own + a) for a in ("left", "hard", "lcl", "lcr", "lx", "meet")]
    items += [("sh", own + "lsh"), ("right", single(lambda s: f"{own}right_{s}"))]
    items += [("lcK", cases([f"{own}cl_{q}_{count - 1}" for q in three], "q"))]
    f.fields(items)
    f.write("Good", files)


def noise(writer, name):
    f = Files(writer, name, 5, "Kitaev.Gap.NData")
    c, d, count, special = f.c, f"(2*{f.d})", f.levels, [(6, 0), (37, 1)]
    f.tensors()
    files = f.shifts(special, positive=True)
    for label in ("S", "SL", "SR"):
        f.matrix(label, stack(c[label]), (64, 63))
    f.matrix("Λl", full(c["La"]), (64, 63))
    f.matrix("Yl", gram(full(c["La"])), (128, 127))
    f.matrix("Λr", stack(c["Lb"]), (64, 63))
    f.matrix("Yr", stack(c["Lb"], gram), (128, 127))
    for label, key in [("P", "P"), ("R", "Q"), ("CL", "CL"), ("CR", "CR")]:
        for k in range(count):
            f.matrix(f"{label}_{k}", stack(c[key][k]), LEVEL)
    families = [(a, f"fun k => {f.choose(a, count, 'k')}") for a in ("P", "R", "CL", "CR")]
    numbers = [("νq", "nu"), ("dν", "dnu"), ("c0", "c0"), ("c1", "c1"), ("c2", "c2")]
    f.structure("RawN", ["S", "SL", "SR", "Λl", "Yl", "Λr", "Yr"], families, numbers)
    f.write("Data", [name + "Tensors"])

    def more():
        f.theorem("sl", f"sym1 64 63 (2^3) {name}Λl = true")
        f.theorem("yl", f"squ1 128 127 64 63 8 {name}Yl {name}Λl = true")
        f.theorem("syr", f"symL 64 63 (2^2) {name}Λr = true")
        f.theorem("yr", f"squL 128 127 64 63 (2^2) {name}Yr {name}Λr = true")
        f.theorem("pN", f"pnB {d} {name}.lo {name}.hi = true")
        use = " ".join(f"{name}.{a}" for a in ("Rc", "Uc", "gn", "gd", "lo", "hi"))
        f.theorem("cN", f"cnB {d} (4+2) 256 17 320 97 16 (2^80) 8 {use} = true")

    word, level = ("320", "(2^5)"), ("256", d)
    kinds = {"bot": (*word, "bBot"), "sl": (*word, "sLeft"), "sr": ("320", "(2^7)", "sRight")}
    kinds |= {"left": (*word, "cLeft"), "right": (*word, "cRight"), "lev": (*level, "tLev")}
    kinds |= {"cl": (*level, "tCL"), "cr": (*level, "tCR"), "meet": ("256", f.d, "tM")}
    files += f.tests(kinds, 6, more)

    both, own = "∀ s < 2, ∀ t < 2, Ok", name + "_"
    for k in range(count):
        proof = pairs(lambda s, t, k=k: f"{own}lev_{k}_{s}_{t}")
        f.theorem(f"lev{k}", f"{both} 256 {d} ({name}.tLev {k} s t)", proof)
    f.every("lev", f"{both} 256 {d} ({name}.tLev k s t)", lambda k: f"{own}lev{k}")
    for label, term in [("cl", "tCL"), ("cr", "tCR")]:
        for k in range(count):
            proof = single(lambda s, a=f"{own}{label}_{k}": f"{a}_{s}")
            f.theorem(f"{label}{k}", f"∀ s < 2, Ok 256 {d} ({name}.{term} {k} s)", proof)
        claim = f"∀ s < 2, Ok 256 {d} ({name}.{term} k s)"
        f.every(label, claim, lambda k, a=own + label: f"{a}{k}")
    f.good(special)
    proofs = [("pos", "pos_of", "pos"), ("pN", "pn_of", "pN"), ("cN", "cn_of", "cN")]
    proofs += [("sl", "sym1_of", "sl"), ("yl", "squ1_of", "yl")]
    proofs += [("sr", "symL_of", "syr"), ("yr", "squL_of", "yr")]
    items = [("K9", KERNEL), *((a, f"{use} {own}{b}") for a, use, b in proofs)]
    items += [("bot", pairs(lambda s, t: f"{own}bot_{s}_{t}"))]
    items += [("softL", pairs(lambda s, t: f"{own}sl_{s}_{t}"))]
    for field, label in [("left", "left"), ("right", "right"), ("meet", "meet"), ("softR", "sr")]:
        items.append((field, single(lambda s, a=own + label: f"{a}_{s}")))
    items += [("lev", own + "lev"), ("lcl", own + "cl"), ("lcr", own + "cr")]
    f.fields(items)
    f.write("Good", files)
