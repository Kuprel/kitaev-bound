import ProofAudit
import Kitaev.Gap.Nodes
import GapTables
import W0000Good
import W0165Good
import W0245Good
import W0325Good
import W0400Good
import W0470Good
import W0525Good
import W0580Good
import W0620Good
import N0000Good
import N0200Good
import N0430Good
import N0530Good
import N0620Good

/-!
# Chains between two empty runs

Write `e = 1/α - 2`. Nine energy certificates and five noise certificates hold at the
couplings listed below. Each pair of neighbors gives a certificate at every coupling
between them. The six numbers in each statement are square roots in units of 10^-6,
rounded down. The tables then apply at all couplings with `0 < e ≤ 31/500`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevGap.Tables
open Theory.KitaevGap.Ring LCert

/-- Six numbers in units of 10^-6. -/
def mil (y : Fin 3 → Fin 2 → ℕ) : Fin 3 → Fin 2 → ℚ := fun i j => y i j / 10^6

theorem energy_0 : W0000.e < W0165.e ∧ Num.OK W0000.num W0165.num W0000.e W0165.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![340543, 309780], ![264143, 239529], ![184932, 168105]]) := by decide +kernel
theorem energy_1 : W0165.e < W0245.e ∧ Num.OK W0165.num W0245.num W0165.e W0245.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![309780, 288583], ![239529, 222792], ![168105, 157919]]) := by decide +kernel
theorem energy_2 : W0245.e < W0325.e ∧ Num.OK W0245.num W0325.num W0245.e W0325.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![288583, 262207], ![222792, 202143], ![157919, 146463]]) := by decide +kernel
theorem energy_3 : W0325.e < W0400.e ∧ Num.OK W0325.num W0400.num W0325.e W0400.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![262207, 231676], ![202143, 178680], ![146463, 135099]]) := by decide +kernel
theorem energy_4 : W0400.e < W0470.e ∧ Num.OK W0400.num W0470.num W0400.e W0470.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![231676, 194934], ![178680, 150307], ![135099, 122630]]) := by decide +kernel
theorem energy_5 : W0470.e < W0525.e ∧ Num.OK W0470.num W0525.num W0470.e W0525.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![194934, 158035], ![150307, 122526], ![122630, 113416]]) := by decide +kernel
theorem energy_6 : W0525.e < W0580.e ∧ Num.OK W0525.num W0580.num W0525.e W0580.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![158035, 106070], ![122526, 84388], ![113416, 104179]]) := by decide +kernel
theorem energy_7 : W0580.e < W0620.e ∧ Num.OK W0580.num W0620.num W0580.e W0620.e E₀ w₁ w₂ d₀ κ₀
    (mil ![![106070, 32365], ![84388, 37506], ![104179, 98072]]) := by decide +kernel

theorem noise_0 : N0000.e < N0200.e ∧ NumN.OK N0000.num N0200.num N0000.e N0200.e
    (mil ![![87755, 81213], ![287925, 274597], ![1052512, 936931]]) := by decide +kernel
theorem noise_1 : N0200.e < N0430.e ∧ NumN.OK N0200.num N0430.num N0200.e N0430.e
    (mil ![![81213, 63770], ![274597, 212597], ![936931, 664952]]) := by decide +kernel
theorem noise_2 : N0430.e < N0530.e ∧ NumN.OK N0430.num N0530.num N0430.e N0530.e
    (mil ![![63770, 47865], ![212597, 155058], ![664952, 473116]]) := by decide +kernel
theorem noise_3 : N0530.e < N0620.e ∧ NumN.OK N0530.num N0620.num N0530.e N0620.e
    (mil ![![47865, 3880], ![155058, 8675], ![473116, 45274]]) := by decide +kernel

/-- The energy certificate at every coupling. -/
theorem energy {e : ℝ} (he : 0 < e) (h1 : e ≤ 31/500) : HeldW e E₀ w₁ w₂ d₀ κ₀ := by
  have l0 : ((W0000.e : ℚ):ℝ) ≤ e := by
    rw [show W0000.e = 0 by decide +kernel]; push_cast; exact he.le
  have h1 : e ≤ ((W0620.e : ℚ):ℝ) := by
    rw [show W0620.e = 31/500 by decide +kernel]; push_cast; exact h1
  rcases le_total e ((W0165.e : ℚ):ℝ) with h | l1
  · exact W0000_good.between W0165_good rfl rfl energy_0 he l0 h
  rcases le_total e ((W0245.e : ℚ):ℝ) with h | l2
  · exact W0165_good.between W0245_good rfl rfl energy_1 he l1 h
  rcases le_total e ((W0325.e : ℚ):ℝ) with h | l3
  · exact W0245_good.between W0325_good rfl rfl energy_2 he l2 h
  rcases le_total e ((W0400.e : ℚ):ℝ) with h | l4
  · exact W0325_good.between W0400_good rfl rfl energy_3 he l3 h
  rcases le_total e ((W0470.e : ℚ):ℝ) with h | l5
  · exact W0400_good.between W0470_good rfl rfl energy_4 he l4 h
  rcases le_total e ((W0525.e : ℚ):ℝ) with h | l6
  · exact W0470_good.between W0525_good rfl rfl energy_5 he l5 h
  rcases le_total e ((W0580.e : ℚ):ℝ) with h | l7
  · exact W0525_good.between W0580_good rfl rfl energy_6 he l6 h
  exact W0580_good.between W0620_good rfl rfl energy_7 he l7 h1

/-- The noise certificate at every coupling. -/
theorem noise {e : ℝ} (he : 0 < e) (h1 : e ≤ 31/500) : HeldN e he := by
  have l0 : ((N0000.e : ℚ):ℝ) ≤ e := by
    rw [show N0000.e = 0 by decide +kernel]; push_cast; exact he.le
  have h1 : e ≤ ((N0620.e : ℚ):ℝ) := by
    rw [show N0620.e = 31/500 by decide +kernel]; push_cast; exact h1
  rcases le_total e ((N0200.e : ℚ):ℝ) with h | l1
  · exact N0000_good.between N0200_good rfl rfl noise_0 he l0 h
  rcases le_total e ((N0430.e : ℚ):ℝ) with h | l2
  · exact N0200_good.between N0430_good rfl rfl noise_1 he l1 h
  rcases le_total e ((N0530.e : ℚ):ℝ) with h | l3
  · exact N0430_good.between N0530_good rfl rfl noise_2 he l2 h
  exact N0530_good.between N0620_good rfl rfl noise_3 he l3 h1

/-- **The energy of every chain is at least `low = 239/5000`, at every coupling.** This is
Theorem C. -/
theorem chain_all (e : ℝ) (he : 0 < e) (h1 : e ≤ 31/500) : ChainLow e low :=
  chains he h1 (energy he h1) (noise he h1)

end Theory.KitaevGap.Tables

#audit_theorem Theory.KitaevGap.Tables.chain_all
