import Kitaev.Stages.Convex

/-!
# Separating the fixed radius from the propagation speed

When the scale grows, only the time-dependent part of the radius
grows with it. The first four terms of the exponential give a lower
bound for the difference between the two cost estimates.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Rebate

def shiftCost (a : ℝ) := a-411/1000

def cubic (z : ℝ) := z^2/2+z^3/6

theorem cubic_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ cubic z := by unfold cubic;positivity

theorem exp_diff {x y z : ℝ} (hx : y ≤ x) (hy : z ≤ y) (hz : 0 ≤ z) :
    (x-y)*(1+z+cubic z) ≤ exp x - exp y := by
  have e : 1+z+cubic z ≤ exp y := by
    apply le_trans _ (exp_le_exp.mpr hy)
    apply le_trans _ (sum_le_exp_of_nonneg hz 4)
    unfold cubic
    norm_num [Finset.sum_range_succ,Nat.factorial]
    linarith
  have w := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at w
  linarith only [w,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hx)]

def value (r b v u : ℝ) := 1+r*(v*u)+b*cubic (v*u)

theorem value_nn {r b v u : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    0 ≤ value r b v u := by unfold value cubic;positivity

def area (r b v u : ℝ) := u + r*v/2*u^2 + b*v^2/6*u^3 + b*v^3/24*u^4

theorem area_cont (r b v : ℝ) : Continuous (area r b v) := by unfold area;fun_prop

theorem area_deriv (r b v t : ℝ) : HasDerivAt (area r b v) (value r b v t) t := by
  have h := hasDerivAt_id' t
  unfold area value cubic
  convert (((h.add ((h.pow 2).const_mul (r*v/2))).add
    ((h.pow 3).const_mul (b*v^2/6))).add ((h.pow 4).const_mul (b*v^3/24))) using 1 <;>
    first | rfl | ring

theorem value_cont (r b v : ℝ) : Continuous (value r b v) := by unfold value cubic;fun_prop

theorem area_nn {r b v u : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    0 ≤ area r b v u := by unfold area;positivity

theorem slope_diff {r y x v u : ℝ} (hr : 0 ≤ r) (hx : y ≤ x)
    (hy : v*u ≤ y) (hz : 0 ≤ v*u) :
    (x-y)*value r r v u ≤ slope r x-slope r y := by
  unfold slope value
  linarith only [mul_le_mul_of_nonneg_left (exp_diff hx hy hz) hr]

theorem quick_diff {r y x v u : ℝ} (hr : r ∈ Icc 0 1) (hx : y ≤ x) :
    (x-y)*value r (r^3) v u ≤ (x-y)*(1+r*(v*u)+cubic (r*(v*u))) := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx)
  unfold value cubic
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr.2)) (sq_nonneg (v*u))]

end Rebate

end
end Theory.KitaevStrict.JW.Stages
