import Kitaev.Stages.Rates
import Kitaev.Stages.Rebate
import Kitaev.Stages.ThreeCosts

/-!
# Fixed contribution to the radius

For both spatial weights, subtract a polynomial lower bound for
the excess incurred by scaling the fixed sixteen-site allowance.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Window
open Rebate

variable {a l q : ℝ} (w : Window a q l)
include w

theorem slack : 0 ≤ shiftCost a := sub_nonneg.mpr w.lo

theorem reach_offsets (u : ℝ) : a*(39/10*|u|) ≤ (reach (a*u):ℝ) ∧
    2*(reach (a*u):ℝ)+78*shiftCost a ≤ a*(78+78/10*|u|) := by
  have h := reach_hi (a*u)
  have v : 39/10*|a*u| ≤ (reach (a*u):ℝ) :=
    (Nat.le_ceil _).trans (by unfold reach;push_cast;linarith)
  rw [abs_mul,abs_of_pos w.pos] at h v
  unfold shiftCost
  constructor <;> linarith

theorem long_offset (u : ℝ) :
    crossCost (width l q) (reach (a*u)) + 78*shiftCost a*value (a/l) (a/l) 4 (|u|/400) ≤
      783*a*rise (a/l) (|u|/400) := by
  let y := 2*(reach (a*u):ℝ)/(780*a)
  let x := 1/10+4*(|u|/400)
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have p := one_pos.trans_le w.unit
  have hy : 4*(|u|/400) ≤ y := by
    unfold y;field_simp;linarith only [(w.reach_offsets u).1]
  have g : 78*shiftCost a ≤ 780*a*(x-y) := by
    rw [mul_sub,show 780*a*y=2*(reach (a*u):ℝ) by unfold y;field_simp]
    unfold x
    linarith only [(w.reach_offsets u).2]
  have h : y ≤ x := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) w.slack).trans g) (by positivity)
  have xq : 2*(reach (a*u):ℝ)/(780*l*q) = a/(l*q)*y := by unfold y;field_simp
  have k : a/(l*q) ≤ a/l := by
    field_simp
    exact w.unit
  have z := slope_chord xq.le (by unfold y;positivity) (by positivity) k w.ratio.2
  have m : 780*l*q+1 ≤ 783*l*q := by
    linarith [le_mul_of_one_le_right hl.le w.unit,w.lower,w.lo]
  have b : 0 ≤ exp (2*(reach (a*u):ℝ)/(780*l*q))-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have f : crossCost (width l q) (reach (a*u)) ≤ 783*a*slope (a/l) y := by
    unfold crossCost
    rw [show 1300*width l q=780*l*q by unfold width;ring]
    apply (mul_le_mul m z b (by positivity)).trans_eq
    field_simp
  have e := slope_diff w.ratio.1 h hy (by positivity)
  have i := value_nn w.ratio.1 w.ratio.1 (by norm_num : (0:ℝ) ≤ 4)
    (by positivity : 0 ≤ |u|/400)
  change _ ≤ 783*a*slope (a/l) x
  linarith only [f,mul_le_mul_of_nonneg_right g i,mul_le_mul_of_nonneg_left e ha.le,
    mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h)) i]

theorem short_offset (u : ℝ) :
    crossCost (9/20*l) (reach (a*u)) +
      78*shiftCost a*value (a/l) ((a/l)^3) (16/3) (|u|/400) ≤
      588*a*Burst.rise (a/l) (|u|/400) := by
  let y := 2*(reach (a*u):ℝ)/(585*l)
  let x := a/l*(2/15+16/3*(|u|/400))
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have hy : a/l*(16/3*(|u|/400)) ≤ y := by
    unfold y;field_simp;linarith only [(w.reach_offsets u).1]
  have g : 78*shiftCost a ≤ 585*l*(x-y) := by
    rw [mul_sub,show 585*l*y=2*(reach (a*u):ℝ) by unfold y;field_simp,
      show 585*l*x=a*(78+78/10*|u|) by unfold x;field_simp;ring]
    linarith only [(w.reach_offsets u).2]
  have h : y ≤ x := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) w.slack).trans g) (by positivity)
  have z := (quick_diff (v:=16/3) (u:=|u|/400) w.ratio h).trans (exp_diff h hy (by positivity))
  have i := value_nn w.ratio.1 (pow_nonneg w.ratio.1 3)
    (by norm_num : (0:ℝ) ≤ 16/3) (by positivity : 0 ≤ |u|/400)
  have b : 0 ≤ exp y - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by unfold y;positivity))
  have j : exp x-1 ≤ a/l*Burst.rise (a/l) (|u|/400) :=
    Burst.slope_chord le_rfl (by positivity) w.ratio
  unfold crossCost
  rw [show 1300*(9/20*l)=585*l by ring]
  change (585*l+1)*(exp y-1)+_ ≤ _
  apply le_trans _ (show 588*l*(exp x-1) ≤ _ from
    (mul_le_mul_of_nonneg_left j (by positivity : (0:ℝ) ≤ 588*l)).trans_eq (by field_simp))
  have m : 585*l+1 ≤ 588*l := by linarith [w.lower,w.lo]
  linarith only [mul_le_mul_of_nonneg_right m b,mul_le_mul_of_nonneg_right g i,
    mul_le_mul_of_nonneg_left z hl.le,mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr h)) i]

end Window

end
end Theory.KitaevStrict.JW.Stages
