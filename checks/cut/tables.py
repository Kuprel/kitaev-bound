"""Write the Lean files that check the integer tables of the doubling step.

An entry x stands for the lower bound x / 2^17 - 1/2 on a cell of width 1/200. A row
is packed into one number with 32 bits per entry, so the kernel compares a whole row
with one subtraction. Lean checks every statement written here. The tables of
checks/gap have the same form and use the same functions.
"""

from typing import NamedTuple

from certificates import KERNEL, read, tree

SIZE = 200  # cells
PARTS = 8  # every table is checked in eight parts, 25 rows each


class Kind(NamedTuple):
    """What differs between the tables for positivity and those for the gap."""

    data: dict
    prefix: str  # of the names of the files
    space: str  # namespace of the definitions and theorems
    also: str  # opened namespaces
    library: str  # file with the tests for the first table
    final: str  # file with the bound for all levels after the last table
    numbers: str  # constants of the noise certificate
    ends: str  # constants of the energy certificate, besides E₀, w₁ and w₂


def pack(row):
    return sum(x << 32 * i for i, x in enumerate(row))


def select(name, numbers):
    return f"def {name} : Code := fun i => {tree([f'(nat_lit {x:#x})' for x in numbers], 'i')}\n"


def every(name, claim, n=SIZE):
    return f"theorem {name} : every (fun p => {claim}) {n} = true := {KERNEL}\n"


def entries(writer, kind):
    """The packed tables, by rows (R) and by columns (C), and the constants."""
    data, count = kind.data, len(kind.data["V"])

    def module(name, body):
        writer.write(kind.prefix + name, [kind.library], body, kind.space, kind.also)

    for j in range(count):
        body = ""
        for label in ("V", "W") if j < count - 1 else ("V",):
            table = data[label][j]
            body += select(f"{label}R{j}", [pack(row) for row in table])
            body += select(f"{label}C{j}", [pack(column) for column in zip(*table)])
        module(f"Table{j}", body)
    constants = [
        ("ones", 1, "1"),
        ("high", 1 << 31, "2^31"),
        ("mask", (1 << 17) - 1, "2^17-1"),
        ("cap", 104857, "104857"),
    ]
    body = "".join(select(f"row{label}", data[label]) for label in "ABL")
    for name, x, text in constants:
        body += f"def {name} : ℕ := {pack([x] * SIZE):#x}\n"
        body += f"theorem {name}_eq : {name} = pk (fun _ => {text}) {SIZE} := {KERNEL}\n"
    module("TableConstants", body)


def cell(data):
    """The test of an entry of the first table."""
    v0, v1, v2, _ = data["v"]
    return f"cellOK VC0 rowA rowB rowL {v0} {v1} {v2} {data['factor']}"


def tests(writer, kind):
    """All computations with the tables. Returns the names of the files."""
    data, levels, count = kind.data, len(kind.data["levels"]), SIZE // PARTS
    names = []

    def part(name, imports, body):
        names.append(kind.prefix + name)
        imports = [kind.prefix + used for used in ("TableConstants", *imports)]
        if name == "TableEnds":
            imports.append(kind.final)
        writer.write(names[-1], imports, body, kind.space, kind.also)

    # Entries are in range, and rows and columns describe the same table.
    for j in range(levels + 1):
        body = ""
        for a in ("V", "W") if j < levels else ("V",):
            for b in "RC":
                body += every(f"small{a}{b}{j}", f"small mask ({a}{b}{j} p)")
            body += every(f"turn{a}{j}", f"every (turn {a}R{j} {a}C{j} p) {SIZE}")
        body += every(f"cap{j}", f"lane high (VR{j} p) cap")
        part(f"TableRange{j}", [f"Table{j}"], body)

    # From one table to the next.
    for j, (tl, wl, tr, wr, a0, a1, b0, b1) in enumerate(data["levels"]):
        for k in range(PARTS):
            row = f"(Nat.add {k * count} p)"
            claim = f"right ones high {tr} {wr} {a0} {a1} VC{j} WC{j} {row}"
            body = every(f"right{j}_{k}", f"every ({claim}) {SIZE}", count)
            claim = f"left ones high {tl} {wl} {b0} {b1} VC{j} WR{j} VR{j + 1} {row}"
            body += every(f"left{j}_{k}", f"every ({claim}) {SIZE}", count)
            part(f"TableStep{j}_{k}", [f"Table{j}", f"Table{j + 1}"], body)

    # The first table and the closed bound for all levels after the last one.
    _, v1, _, v3 = data["v"]
    for k in range(PARTS):
        claim = f"every ({cell(data)} (Nat.add {k * count} p)) {SIZE}"
        part(f"TableBase{k}", ["Table0"], every(f"base{k}", claim, count))
    body = ""
    for k in range(PARTS):
        body += every(f"row{k}", f"rowOK rowA rowB rowL (Nat.add {k * count} p)", count)
    claim = f"decide (1099511627776*facQ ≤ ({data['factor']}:ℚ)) = true"
    body += f"theorem factor_ok : {claim} := {KERNEL}\n"
    part("TableRows", [], body)
    last = SIZE - 1
    body = f"theorem first_ok : Nat.ble (dig (VC0 0) 0) 65536 = true := {KERNEL}\n"
    body += f"theorem last_ok : Nat.ble (dig (VC0 {last}) {last}) 65536 = true := {KERNEL}\n"
    left = f"Nat.add (Nat.mul (dig (VC0 q) {last}) 8388608) (Nat.mul q {v1})"
    claim = f"Nat.ble ({left}) (Nat.add {v3} (Nat.mul 65536 8388608))"
    body += f"theorem edge_ok : every (fun q => {claim}) {SIZE} = true := {KERNEL}\n"
    body += every("closed_ok", f"every (fitOK VC{levels} {data['closed']} p) {SIZE}")
    part("TableEnds", ["Table0", f"Table{levels}"], body)
    return names


def joined(kind):
    """One theorem for each level."""
    body, parts = "", range(PARTS)
    unfold = f"simp only [{kind.numbers}]; norm_num"
    for j, numbers in enumerate(kind.data["levels"]):
        tl, wl, tr, wr, a0, a1, b0, b1 = numbers
        body += f"""theorem level{j} : Lev {j} VC{j} WR{j} WC{j} VR{j + 1} VC{j + 1}
    {" ".join(map(str, numbers))} where
  hL := by norm_num
  hR := by norm_num
  vV := rows_ok mask_eq smallVC{j}
  vR := rows_ok mask_eq smallWR{j}
  vC := rows_ok mask_eq smallWC{j}
  vV' := rows_ok mask_eq smallVR{j + 1}
  cap := cap_ok high_eq cap_eq (rows_ok mask_eq smallVR{j + 1}) cap{j + 1}
  tW := ev2 turnW{j}
  tV := ev2 turnV{j + 1}
  hr := by
    rw [← ones_eq, ← high_eq]
    exact chunks (F := right ones high {tr} {wr} {a0} {a1} VC{j} WC{j})
      {" ".join(f"right{j}_{k}" for k in parts)}
  hl := by
    rw [← ones_eq, ← high_eq]
    exact chunks (F := left ones high {tl} {wl} {b0} {b1} VC{j} WR{j} VR{j + 1})
      {" ".join(f"left{j}_{k}" for k in parts)}
  sa := by norm_num
  sb := by norm_num
  ka0 := by {unfold}
  ka1 := by {unfold}
  kb0 := by {unfold}
  kb1 := by {unfold}

"""
    return body


def scales(kind):
    """The end of the proof for all lengths: the first table and the steps between tables."""
    v0, v1, v2, v3 = kind.data["v"]
    chain = "h"
    for j in range(len(kind.data["levels"])):
        chain = f"level_step HN hs hM level{j} {chain if j == 0 else f'({chain})'}"
    rows = " ".join(f"row{k}" for k in range(PARTS))
    base = " ".join(f"base{k}" for k in range(PARTS))
    return f"""  · exact pairs HW HN (by simp only [E₀]; norm_num) (by simp only [d₀]; norm_num) hs hs' hB hM
      (v0 := {v0}) (v1 := {v1}) (v2 := {v2}) (v3 := {v3}) (fa := {kind.data["factor"]})
      (by simp only [E₀, w₂, {kind.ends}]; norm_num) (by simp only [E₀]; norm_num)
      (by simp only [d₀]; norm_num) (by simp only [E₀, w₁, {kind.ends}]; norm_num) factor_ok
      (chunks1 (F := rowOK rowA rowB rowL) {rows})
      (chunks (F := {cell(kind.data)}) {base})
      (Nat.le_of_ble_eq_true first_ok) (Nat.le_of_ble_eq_true last_ok)
      (fun q hq => Nat.le_of_ble_eq_true (every_eq.1 edge_ok q hq)) k
  · exact {chain}
"""


def write(writer):
    """The tables of this folder. Together they show that every chain is positive."""
    data = read("tables")
    kind = Kind(
        data=data,
        prefix="",
        space="Theory.KitaevCut.Tables",
        also="Pack BaseTab",
        library="Kitaev.Cut.Tab",
        final="Kitaev.Cut.Final",
        numbers="N0, N1, Nγ, nuq, dnu, cQ, c12, CQ",
        ends="w₀, d₀",
    )
    entries(writer, kind)
    names = tests(writer, kind)
    body = f"""{joined(kind)}/-- The chain is positive at every coupling `e ≤ 31/500` where the two certificates hold. -/
theorem lower {{e : ℝ}} (he : 0 < e) (h1 : e ≤ 31/500) (HW : HeldW e E₀ w₁ w₂ d₀)
    (HN : HeldN e he) (n : ℕ) (v : Cube n → ℝ) :
    1/1000 * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC{len(data["levels"])}) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
{scales(kind)}"""
    imports = ["Kitaev.Cut.Range", kind.final, *names]
    writer.write("Tables", imports, body, kind.space, "Pack BaseTab Window Cert")
