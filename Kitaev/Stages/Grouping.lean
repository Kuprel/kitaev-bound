import Kitaev.Stages.HalfLight
import Kitaev.Stages.FineTail

/-!
# Radius and tail of a centered nine-site operator

The propagation bound uses a geometric cut every seven sites, starting
at the same radius for all coefficients of the corrected driving term.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {s : ℝ}

def reach (u : ℝ) := 15 + ⌈39/10 * |u|⌉₊

theorem reach_hi (u : ℝ) : (reach u:ℝ) ≤ 16 + 39/10 * |u| := by
  unfold reach
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 39/10 * |u|)]

theorem block_tail {x : Register N} (off : Off 0 4 x) (nx : ‖x‖ ≤ 203/800) (hN : 7 < N) {s : ℝ} (hs : s ∈ Icc 0 (1/620))
    (u : ℝ) (k : ℕ) :
    tail (reach u + 7*k) (evolve (H N s) u x) ≤
      (1/1125)*(1/60:ℝ)^k := by
  let m := reach u + 7*k - 2
  have he : 2+m = reach u + 7*k := by unfold m reach;omega
  have e := Half.block_light (w:=2) (by omega) hs off nx
    (show 6 ≤ m by unfold m reach; omega) u
  have w : tail (reach u + 7*k) (evolve (H N s) u x)*(9/5)^(reach u+7*k+1) ≤
      (17/2*(9/5)^2)*(203/800)*exp (573/250*|u|) := by
    rw [← he,show 2+m+1=m+1+2 by omega,pow_add]
    linarith only [e]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (9/5)^(reach u + 7*k+1))
  apply w.trans
  apply (mul_le_mul_of_nonneg_left (Half.front_exp u) (by norm_num : (0:ℝ) ≤ (17/2*(9/5)^2)*(203/800))).trans
  rw [reach,pow_succ _ (_+7*k),pow_add _ _ (7*k),pow_add _ 15,pow_mul]
  have p : 1 ≤ (1/60:ℝ)^k * ((9/5)^7:ℝ)^k := by
    rw [← mul_pow];exact one_le_pow₀ (by norm_num)
  have v := mul_le_mul_of_nonneg_right p
    (by positivity : 0 ≤ ((9/5):ℝ)^⌈39/10 * |u|⌉₊)
  linarith [show (0:ℝ) ≤ (9/5)^⌈39/10 * |u|⌉₊ by positivity]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {c : ℕ → ℝ} {D : ℝ}

theorem block_test {x : Register N} (off : Off 0 4 x) (nx : ‖x‖ ≤ 203/800)
    (sa : IsSelfAdjoint x) (ev : EvenOp x) (p : Probe L D c) (g : Fine.Gentle c) (hN : 18 < N)
    (hs : s ∈ Set.Icc 0 (1/620)) (u : ℝ) :
    ‖L (evolve (H N s) u x)‖ ≤ 5123/5000*D*c (reach u) := by
  apply (Fine.localize (v:=203/800) (n:=reach u) (ε:=1/1125) p g (by norm_num) (by unfold reach;omega)
    (evolve_sa sa _ _)
    (evolve_comm (Hself (by omega) _) (PiH (by omega) _) ev _)
    _ (block_tail off nx (by omega) hs u)).trans_eq
  · ring
  · rw [evolve_norm (Hself (by omega) _)]
    exact nx

end
end Theory.KitaevStrict.JW.Stages
