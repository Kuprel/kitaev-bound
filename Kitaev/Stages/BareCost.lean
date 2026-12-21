import Kitaev.Stages.CurrentPath
import Kitaev.Upper.CutRate

/-! The unfiltered auxiliary angle costs a fixed amount for each of the two weights. -/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

namespace Feed

theorem cross_four {q : ℝ} (hq : 1/8 ≤ q) : crossCost q 4 ≤ 10 := by
  have h : 0 < q := by linarith
  have v : 0 < 1300*q-8 := by linarith
  let x := 8/(1300*q)
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at a
  have b : exp x * (1300*q-8) ≤ 1300*q := by
    apply le_trans _ (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1300*q) |>.trans_eq
      (one_mul _))
    unfold x
    field_simp
    exact le_of_eq (by ring)
  unfold crossCost
  push_cast
  rw [show (2:ℝ)*4 = 8 by norm_num]
  change (1300*q+1)*(exp x-1) ≤ 10
  apply le_of_mul_le_mul_right _ v
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1300*q+1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {A q a : ℝ}

theorem bare_test (p : Probe L A (crossCost q)) (hq : 1/8 ≤ q) (ha : 411/1000 ≤ a) :
    ‖L (bare N)‖ ≤ 40*a*A := by
  have d := p.pos
  apply (p.bound 4 _ bare_off bare_even bare_sa).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cross_four hq) (show 0 ≤ 4*A by positivity)) (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left bare_bound (by positivity : 0 ≤ 4*A*10)).trans
  linarith [mul_le_mul_of_nonneg_right ha d]

theorem with_bare {x : Register N} {b : ℝ} (p : Probe L A (crossCost q)) (hq : 1/8 ≤ q)
    (ha : 411/1000 ≤ a) (h : ‖L x‖ ≤ b*A) :
    ‖L (bare N+x)‖ ≤ (40*a+b)*A := by
  rw [map_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add (bare_test p hq ha) h)

end Feed
end Rotor
end
end Theory.KitaevStrict.JW.Stages
