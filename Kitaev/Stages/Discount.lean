import Kitaev.Stages.Offset

/-!
# Integrating the fixed contribution over the physical-time window
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Rebate
variable {a D t r b v W B : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem window_le {R P : ℝ → ℝ} (cr : Continuous R)
    (der : ∀ s, HasDerivAt P (R s) s) (zero : P 0 = 0)
    {F : ℝ → E} (p : ∀ u, ‖F u‖ ≤ W/400*R (|u|/400) - B/400*value r b v (|u|/400)) (t : ℝ) :
    ‖∫ u in 0..timeScale*t, F u‖ ≤ W*P |t| - B*area r b v |t| := by
  let g (u : ℝ) := W/400*R (u/400)-B/400*value r b v (u/400)
  have cg : Continuous g :=
    (continuous_const.mul (cr.comp (continuous_id.div_const _))).sub
      (continuous_const.mul ((value_cont _ _ _).comp (continuous_id.div_const _)))
  have d (u : ℝ) : HasDerivAt (fun s => W*P (s/400)-B*area r b v (s/400)) (g u) u := by
    have h := (hasDerivAt_id' u).div_const (400:ℝ)
    unfold g
    convert (((der _).comp u h).const_mul W).sub (((area_deriv _ _ _ _).comp u h).const_mul B)
      using 1 <;> first | rfl | ring
  apply (norm_symmetric cg p _).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u) (cg.intervalIntegrable _ _),
    abs_mul,abs_of_pos timeScale_pos,timeScale,show (400:ℝ)*|t|/400=|t| by ring,zero_div,zero]
  simp [area]

theorem compare {S C P Z g : ℝ}
    (price : 5123/5000*g*400 ≤ S) (hz : 0 ≤ Z) (hd : 0 ≤ D) (hp : 0 ≤ P)
    (h : C+78*Z ≤ g*P) :
    5123/5000*D*C ≤ S*D/400*P - 31960*D/400*Z := by
  linarith only [mul_le_mul_of_nonneg_left h hd,mul_nonneg hd hz,
    mul_le_mul_of_nonneg_right price (mul_nonneg hd hp)]

end Rebate

end
end Theory.KitaevStrict.JW.Stages
