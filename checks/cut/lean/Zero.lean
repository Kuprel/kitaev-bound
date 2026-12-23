import ProofAudit
import Kitaev.SpinTests
import Tables
import W062Good
import W058Good
import W047Good
import W032Good
import W016Good
import W000Good
import N062Good
import N043Good
import N000Good

/-!
# Zero energy density from 500/1031 to 1/2

Write `e = 1/α - 2`. Six cut certificates and three noise certificates hold at the
couplings listed below. Each pair of neighbors gives a certificate at every coupling
between them. The tables then apply at all couplings with `0 < e ≤ 31/500`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut
open Cert

theorem W062_e : W062.num.e = 31/500 := by decide +kernel
theorem W058_e : W058.num.e = 29/500 := by decide +kernel
theorem W047_e : W047.num.e = 47/1000 := by decide +kernel
theorem W032_e : W032.num.e = 13/400 := by decide +kernel
theorem W016_e : W016.num.e = 33/2000 := by decide +kernel
theorem W000_e : W000.num.e = 0 := by decide +kernel
theorem N062_e : N062.num.e = 31/500 := by decide +kernel
theorem N043_e : N043.num.e = 43/1000 := by decide +kernel
theorem N000_e : N000.num.e = 0 := by decide +kernel

theorem W062_W058 : PairW W062.num W058.num := by decide +kernel
theorem W058_W047 : PairW W058.num W047.num := by decide +kernel
theorem W047_W032 : PairW W047.num W032.num := by decide +kernel
theorem W032_W016 : PairW W032.num W016.num := by decide +kernel
theorem W016_W000 : PairW W016.num W000.num := by decide +kernel
theorem N062_N043 : PairN N062.num N043.num := by decide +kernel
theorem N043_N000 : PairN N043.num N000.num := by decide +kernel

variable {e α p : ℝ}

/-- The cut certificate at every coupling. -/
theorem heldW (he : 0 < e) (h1 : e ≤ 31/500) : HeldW e E₀ w₁ w₂ d₀ := by
  rcases le_total (29/500) e with b | b
  · exact W062_node.between W058_node W062_W058 he (by rw [W058_e]; push_cast; linarith)
      (by rw [W062_e]; push_cast; linarith)
  rcases le_total (47/1000) e with c | c
  · exact W058_node.between W047_node W058_W047 he (by rw [W047_e]; push_cast; linarith)
      (by rw [W058_e]; push_cast; linarith)
  rcases le_total (13/400) e with b | b
  · exact W047_node.between W032_node W047_W032 he (by rw [W032_e]; push_cast; linarith)
      (by rw [W047_e]; push_cast; linarith)
  rcases le_total (33/2000) e with c | c
  · exact W032_node.between W016_node W032_W016 he (by rw [W016_e]; push_cast; linarith)
      (by rw [W032_e]; push_cast; linarith)
  exact W016_node.between W000_node W016_W000 he (by rw [W000_e]; push_cast; linarith)
    (by rw [W016_e]; push_cast; linarith)

/-- The noise certificate at every coupling. -/
theorem heldN (he : 0 < e) (h1 : e ≤ 31/500) : HeldN e he := by
  rcases le_total (43/1000) e with b | b
  · exact N062_node.between N043_node N062_N043 he (by rw [N043_e]; push_cast; linarith)
      (by rw [N062_e]; push_cast; linarith)
  exact N043_node.between N000_node N043_N000 he (by rw [N000_e]; push_cast; linarith)
    (by rw [N043_e]; push_cast; linarith)

/-- **The square of the signed charge is at least 1/1000 at every size.** This is Theorem B. -/
theorem square_lower (he : 0 < e) (h1 : e ≤ 31/500) (n : ℕ) (v : Cube n → ℝ) :
    1/1000 * (v ⬝ᵥ v) ≤ q (D e n) v :=
  Tables.lower he h1 (heldW he h1) (heldN he h1) n v

/-- **The energy density of the interacting Kitaev chain vanishes on [500/1031, 1/2].** -/
theorem density_zero_range (h1 : 500/1031 ≤ α) (h2 : α ≤ 1/2) : KitaevLimit.densityE α = 0 := by
  rcases h2.lt_or_eq with h2 | rfl
  · have h0 : 0 < α := by linarith
    have he : 0 < (1-2*α)/α := div_pos (by linarith) h0
    have he1 : (1-2*α)/α ≤ 31/500 := by rw [div_le_iff₀ h0]; linarith
    exact density_zero (by linarith) h2 (κ := 1/1000) (by nlinarith) (square_lower he he1)
  · exact KitaevLimit.density_half

/-- The first zero is at most 500/1031, which is less than 0.485. -/
theorem least_zero_le
    (hp : IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ KitaevLimit.densityE α = 0} p) :
    p ≤ 500/1031 :=
  hp.2 ⟨⟨by norm_num, by norm_num⟩, density_zero_range le_rfl (by norm_num)⟩

/-- The spin chain restores its supersymmetry on the same interval. -/
theorem restored_range (h1 : 500/1031 ≤ α) (h2 : α ≤ 1/2) : KitaevPauli.restored α :=
  (KitaevPauli.restored_iff ⟨by linarith, h2⟩).mpr (density_zero_range h1 h2)

end Theory.KitaevCut

#audit_theorem Theory.KitaevCut.square_lower
#audit_theorem Theory.KitaevCut.density_zero_range
#audit_theorem Theory.KitaevCut.least_zero_le
#audit_theorem Theory.KitaevCut.restored_range
