import Kitaev.Stages.Grouping
import Kitaev.Stages.SpinAngle

/-!
# Local term of the additional generator
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

theorem piece_tail (hN : 7 < N) {s : ℝ} (hs : s ∈ Icc 0 (1/620))
    (u : ℝ) (k : ℕ) :
    tail (reach u + 15*k) (evolve (H N s) u (piece N)) ≤
      (1/2000)*(1/16:ℝ)^k := by
  let m := reach u + 15*k - 2
  have he : 2+m = reach u + 15*k := by unfold m reach;omega
  have e := Half.block_light (w:=2) (by omega) hs piece_off (piece_bound (show 1 < N by omega))
    (show 6 ≤ m by unfold m reach; omega) u
  have w : tail (reach u + 15*k) (evolve (H N s) u (piece N))*(9/5)^(reach u+15*k+1) ≤
      (17/2*(9/5)^2)*(177/1000)*exp (573/250*|u|) := by
    rw [← he,show 2+m+1=m+1+2 by omega,pow_add]
    linarith only [e]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (9/5)^(reach u + 15*k+1))
  apply w.trans
  apply (mul_le_mul_of_nonneg_left (Half.front_exp u) (by norm_num : (0:ℝ) ≤ (17/2*(9/5)^2)*(177/1000))).trans
  rw [reach,pow_succ _ (_+15*k),pow_add _ _ (15*k),pow_add _ 15,pow_mul]
  have p : 1 ≤ (1/16:ℝ)^k * ((9/5)^15:ℝ)^k := by
    rw [← mul_pow];exact one_le_pow₀ (by norm_num)
  have v := mul_le_mul_of_nonneg_right p
    (by positivity : 0 ≤ ((9/5):ℝ)^⌈39/10 * |u|⌉₊)
  linarith [show (0:ℝ) ≤ (9/5)^⌈39/10 * |u|⌉₊ by positivity]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {c : ℕ → ℝ} {A : ℝ}

theorem piece_test (p : Probe L A c) (hN : 7 < N) {s : ℝ}
    (hs : s ∈ Icc 0 (1/620)) (u : ℝ) :
    ‖L (evolve (H N s) u (piece N))‖ ≤ 361/500*A*c (reach u) := by
  apply (p.localize (v:=177/1000) (n:=reach u) (ε:=1/2000) (by norm_num) (by unfold reach;omega)
    (evolve_sa (piece_sa (by omega)) _ _)
    (evolve_comm (Hself (by omega) _) (PiH (by omega) _) piece_even _)
    _ (piece_tail hN hs u)).trans_eq
  · ring
  · rw [evolve_norm (Hself (by omega) _)]
    exact piece_bound (by omega)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
