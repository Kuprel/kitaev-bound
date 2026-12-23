"""Write the Lean files that check the nine integer tables of the doubling step.

An entry x stands for the lower bound x / 2^17 - 1/2 on a cell of width 1/200. A row
is packed into one number with 32 bits per entry, so the kernel compares a whole row
with one subtraction. Lean checks every statement written here.
"""

from certificates import KERNEL, read, tree

SIZE = 200  # cells
PARTS = 8  # every table is checked in eight parts, 25 rows each
SPACE = "Theory.KitaevCut.Tables"


def pack(row):
    return sum(x << 32 * i for i, x in enumerate(row))


def select(name, numbers):
    return f"def {name} : Code := fun i => {tree([f'(nat_lit {x:#x})' for x in numbers], 'i')}\n"


def write(writer):
    data = read("tables")
    levels = len(data["levels"])
    count = SIZE // PARTS

    def module(name, imports, body, also="Pack BaseTab"):
        writer.write(name, imports, body, SPACE, also)

    def every(name, claim, n=SIZE):
        return f"theorem {name} : every (fun p => {claim}) {n} = true := {KERNEL}\n"

    # The packed tables, by rows (R) and by columns (C).
    for j in range(levels + 1):
        body = ""
        for label in ("V", "W") if j < levels else ("V",):
            table = data[label][j]
            body += select(f"{label}R{j}", [pack(row) for row in table])
            body += select(f"{label}C{j}", [pack(column) for column in zip(*table)])
        module(f"Table{j}", ["Kitaev.Cut.Tab"], body)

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
    module("TableConstants", ["Kitaev.Cut.Tab"], body)

    parts = []

    def part(name, imports, body, **more):
        parts.append(name)
        module(name, ["TableConstants", *imports], body, **more)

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
    v0, v1, v2, v3 = data["v"]
    factor, closed = data["factor"], data["closed"]
    cell = f"cellOK VC0 rowA rowB rowL {v0} {v1} {v2} {factor}"
    for k in range(PARTS):
        body = every(f"base{k}", f"every ({cell} (Nat.add {k * count} p)) {SIZE}", count)
        part(f"TableBase{k}", ["Table0"], body)
    body = ""
    for k in range(PARTS):
        body += every(f"row{k}", f"rowOK rowA rowB rowL (Nat.add {k * count} p)", count)
    body += f"theorem factor_ok : decide (1099511627776*facQ ≤ ({factor}:ℚ)) = true := {KERNEL}\n"
    part("TableRows", [], body)
    body = f"theorem first_ok : Nat.ble (dig (VC0 0) 0) 65536 = true := {KERNEL}\n"
    last = SIZE - 1
    body += f"theorem last_ok : Nat.ble (dig (VC0 {last}) {last}) 65536 = true := {KERNEL}\n"
    left = f"Nat.add (Nat.mul (dig (VC0 q) {last}) 8388608) (Nat.mul q {v1})"
    claim = f"Nat.ble ({left}) (Nat.add {v3} (Nat.mul 65536 8388608))"
    body += f"theorem edge_ok : every (fun q => {claim}) {SIZE} = true := {KERNEL}\n"
    body += every("closed_ok", f"every (fitOK VC{levels} {closed} p) {SIZE}")
    part("TableEnds", ["Kitaev.Cut.Final", "Table0", f"Table{levels}"], body)

    # All tables together, at any coupling where the certificates hold.
    unfold = "simp only [N0, N1, Nγ, nuq, dnu, cQ, c12, CQ]; norm_num"
    body = ""
    for j, numbers in enumerate(data["levels"]):
        tl, wl, tr, wr, a0, a1, b0, b1 = numbers
        right = " ".join(f"right{j}_{k}" for k in range(PARTS))
        left = " ".join(f"left{j}_{k}" for k in range(PARTS))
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
    exact chunks (F := right ones high {tr} {wr} {a0} {a1} VC{j} WC{j}) {right}
  hl := by
    rw [← ones_eq, ← high_eq]
    exact chunks (F := left ones high {tl} {wl} {b0} {b1} VC{j} WR{j} VR{j + 1}) {left}
  sa := by norm_num
  sb := by norm_num
  ka0 := by {unfold}
  ka1 := by {unfold}
  kb0 := by {unfold}
  kb1 := by {unfold}

"""
    chain = "h"
    for j in range(levels):
        chain = f"level_step HN hs hM level{j} ({chain})"
    chain = chain.replace("(h)", "h")
    rows = " ".join(f"row{k}" for k in range(PARTS))
    base = " ".join(f"base{k}" for k in range(PARTS))
    body += f"""/-- The chain is positive at every coupling `e ≤ 31/500` where the two certificates hold. -/
theorem lower {{e : ℝ}} (he : 0 < e) (h1 : e ≤ 31/500) (HW : HeldW e E₀ w₁ w₂ d₀)
    (HN : HeldN e he) (n : ℕ) (v : Cube n → ℝ) :
    1/1000 * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC{levels}) (m := {closed})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
  · exact pairs HW HN (by simp only [E₀]; norm_num) (by simp only [d₀]; norm_num) hs hs' hB hM
      (v0 := {v0}) (v1 := {v1}) (v2 := {v2}) (v3 := {v3}) (fa := {factor})
      (by simp only [E₀, w₂, w₀, d₀]; norm_num) (by simp only [E₀]; norm_num)
      (by simp only [d₀]; norm_num) (by simp only [E₀, w₁, w₀, d₀]; norm_num) factor_ok
      (chunks1 (F := rowOK rowA rowB rowL) {rows})
      (chunks (F := {cell}) {base})
      (Nat.le_of_ble_eq_true first_ok) (Nat.le_of_ble_eq_true last_ok)
      (fun q hq => Nat.le_of_ble_eq_true (every_eq.1 edge_ok q hq)) k
  · exact {chain}
"""
    imports = ["Kitaev.Cut.Range", "Kitaev.Cut.Final", *parts]
    module("Tables", imports, body, also="Pack BaseTab Window Cert")
