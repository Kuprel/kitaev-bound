"""Write the Lean files that check the tables for the gap.

They have the form of the tables in checks/cut and belong to the certificates W* and
N* of this folder. Lean checks every statement written here.
"""

from fractions import Fraction
from pathlib import Path

from certificates import read
from tables import Kind, entries, joined, scales, tests

HERE = Path(__file__).resolve().parent
LOSS = Fraction(1, 195)  # of the closed bound over all levels after the last table


def write(writer):
    data = read("tables", HERE)
    kind = Kind(
        data=data,
        prefix="Gap",
        space="Theory.KitaevGap.Tables",
        also="BaseTab KitaevCut KitaevCut.Pack",
        library="Kitaev.Gap.BaseTab",
        final="Kitaev.Gap.Final",
        numbers="N0, N1, Nγ, nuq, dnu, cQ, CQ",
        ends="d₀",
    )
    entries(writer, kind)
    names = tests(writer, kind)
    low = Fraction((Fraction(data["closed"], 2**17) - LOSS) * 10**4 // 1, 10**4)
    constants = [("E₀", data["E"]), ("w₁", data["w1"]), ("w₂", data["w2"]), ("d₀", data["d0"])]
    constants += [("κ₀", "1/10")]
    body = "".join(f"def {label} : ℚ := {value}\n" for label, value in constants)
    body += f"""/-- The bound for all chains. -/
def low : ℚ := {low}

{joined(kind)}/-- **The bound for chains** at every coupling `0 < e ≤ 31/500` where the two certificates hold. -/
theorem chains {{e : ℝ}} (he : 0 < e) (h1 : e ≤ 31/500) (HW : HeldW e E₀ w₁ w₂ d₀ κ₀)
    (HN : HeldN e he) : ChainLow e low := by
  refine chainLow_of (by linarith) fun n n2 ψ hψ => ?_
  refine chain_lower he h1 HW HN (V0 := VC0) (V12 := VC{len(data["levels"])}) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by simp only [low]; norm_num) (by simp only [low]; norm_num)
    (by simp only [low, κ₀]; norm_num) (ev2 closed_ok) n2 ψ hψ
{scales(kind)}"""
    also = f"Finset Ring {kind.also}"
    imports = [kind.final, "Kitaev.Cut.Tab", "Kitaev.Gap.RingLow", *names]
    writer.write("GapTables", imports, body, kind.space, also)
