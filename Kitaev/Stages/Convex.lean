import Kitaev.Stages.Profile
import Kitaev.Upper.CoreTime

/-!
# A bound that remembers the scale of an earlier interval

Convexity applied to the derivative of the exponential gives a quadratic
remainder after the linear term is removed. This allows a lower cost for
earlier stages when they are estimated at a later scale.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

def slope (r x : ℝ) := (1-r)*x + r*(exp x-1)
def rise (r u : ℝ) := slope r (1/10+4*u)
def primitive (r t : ℝ) := (1-r)*Pulse.simple t+r*Pulse.area t

theorem slope_chord {b r x y : ℝ} (hx : x ≤ b*y) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hbr : b ≤ r) (hr : r ≤ 1) : exp x - 1 ≤ b*slope r y := by
  have e : 0 ≤ b*slope r y - (exp (b*y)-1) := by
    apply no_drop (F:=fun t => b*slope r t - (exp (b*t)-1))
      (D:=fun t => b*((1-r) + r*exp t) - b*exp (b*t)) _
      (by simp [slope]) _ _ hy
    · intro t
      have a := hasDerivAt_id' t
      unfold slope
      convert ((((a.const_mul (1-r)).add (((hasDerivAt_exp t).sub_const 1).const_mul r)).const_mul b).sub
        ((a.const_mul b).exp.sub_const 1)) using 1 <;> first | rfl | ring
    intro t ht
    have z := chord (le_refl (b*t)) hb (hbr.trans hr)
    have w := mul_le_mul_of_nonneg_right hbr (sub_nonneg.mpr (one_le_exp_iff.mpr ht))
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  exact (sub_le_sub (exp_le_exp.mpr hx) le_rfl).trans (sub_nonneg.mp e)

theorem primitive_zero (r : ℝ) : primitive r 0 = 0 := by simp [primitive,Pulse.simple,Pulse.area]

theorem primitive_deriv (r t : ℝ) : HasDerivAt (primitive r) (rise r t) t := by
  have a := hasDerivAt_id' t
  unfold primitive rise slope Pulse.simple
  convert ((((a.div_const 10).add ((a.pow 2).const_mul 2)).const_mul (1-r)).add
    ((Pulse.area_deriv t).const_mul r)) using 1 <;> first | rfl | ring

theorem rise_cont (r : ℝ) : Continuous (rise r) := by unfold rise slope;fun_prop

theorem primitive_nn {r t : ℝ} (h : r ∈ Icc 0 1) (ht : 0 ≤ t) :
    0 ≤ primitive r t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (Pulse.simple_nn ht))
    (mul_nonneg h.1 (Pulse.area_nn ht))

theorem primitive_cap {r : ℝ} (h : r ∈ Icc 0 1) :
    primitive r 9 ≤ 1200000000000000 := by
  have a : Pulse.simple 9 ≤ 1200000000000000 := by norm_num [Pulse.simple]
  unfold primitive
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left Pulse.area_cap h.1]

end
end Theory.KitaevStrict.JW.Stages
