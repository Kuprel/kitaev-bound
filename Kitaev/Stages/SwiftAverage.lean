import Kitaev.Stages.Narrower

/-!
# Integrated costs for the shorter window
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Burst

theorem primitive_cont (r : ℝ) : Continuous (primitive r) :=
  (((continuous_const.mul (continuous_const.mul Pulse.simple_cont)).add
    (continuous_const.mul lowPoly_cont)).add (continuous_const.mul highPoly_cont)).add
      (continuous_const.mul Faster.area_cont)

theorem first_int : (∫ t in (-6:ℝ)..6, f t * Pulse.simple |t|) ≤ 13/100 := by
  have k : Continuous (fun t : ℝ => f t * Pulse.simple |t|) :=
    f_cont.mul (Pulse.simple_cont.comp continuous_id.abs)
  apply le_trans _ Pulse.integral_simple
  apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num) _
    (k.intervalIntegrable _ _)
  exact ae_of_all _ fun _ => mul_nonneg (f_nn _) (Pulse.simple_nn (abs_nonneg _))

structure Bounds : Prop where
  small_cost : (∫ t in (-6:ℝ)..6, f t * lowPoly |t|) ≤ 166/500
  large_cost : (∫ t in (-6:ℝ)..6, f t * highPoly |t|) ≤ 271/500
  exp_cost : (∫ t in (-6:ℝ)..6, f t * Faster.area |t|) ≤ 643/1000

theorem average (cert : Bounds) {r : ℝ} (hr : r ∈ Icc 0 1) :
    241000*(∫ t in (-6:ℝ)..6, f t * primitive r |t|) ≤ 41774 + 38239*r + 50610*r^3 + 24341*r^15 := by
  have a : Continuous (fun t : ℝ => f t * Pulse.simple |t|) :=
    f_cont.mul (Pulse.simple_cont.comp continuous_id.abs)
  have b : Continuous (fun t : ℝ => f t * lowPoly |t|) :=
    f_cont.mul (lowPoly_cont.comp continuous_id.abs)
  have c : Continuous (fun t : ℝ => f t * Faster.area |t|) :=
    f_cont.mul (Faster.area_cont.comp continuous_id.abs)
  have z : Continuous (fun t : ℝ => f t * highPoly |t|) :=
    f_cont.mul (highPoly_cont.comp continuous_id.abs)
  have d : Continuous (fun t : ℝ => linear r*(4/3*(f t * Pulse.simple |t|))) :=
    continuous_const.mul (continuous_const.mul a)
  have e : Continuous (fun t : ℝ => quadratic r*(f t * lowPoly |t|)) := continuous_const.mul b
  have j : Continuous (fun t : ℝ => lighter r*(f t * highPoly |t|)) := continuous_const.mul z
  have g : Continuous (fun t : ℝ => r^15*(f t * Faster.area |t|)) := continuous_const.mul c
  have de : Continuous (fun t : ℝ => linear r*(4/3*(f t * Pulse.simple |t|)) +
      quadratic r*(f t * lowPoly |t|)) := d.add e
  have dej : Continuous (fun t : ℝ => linear r*(4/3*(f t * Pulse.simple |t|)) +
      quadratic r*(f t * lowPoly |t|) + lighter r*(f t * highPoly |t|)) := de.add j
  simp only [primitive,mul_add,mul_left_comm (f _)]
  rw [intervalIntegral.integral_add (dej.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_add (de.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    intervalIntegral.integral_add (d.intervalIntegrable _ _) (e.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coeffs hr
  have m := mul_le_mul_of_nonneg_left first_int h₁
  have n := mul_le_mul_of_nonneg_left cert.small_cost h₂
  have o := mul_le_mul_of_nonneg_left cert.large_cost h₃
  simp only [linear,quadratic,lighter] at m n o ⊢
  linarith only [m,n,o,mul_le_mul_of_nonneg_left cert.exp_cost h₄,hr.1,pow_nonneg hr.1 3,h₄]

theorem short_box : box (2/3) = Ioc (-6) 6 := by norm_num [box]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r D : ℝ} {Y : ℝ → E}

theorem mean {R : ℝ} (cert : Bounds) (hr : r ∈ Icc 0 1) (hd : 0 ≤ D) (hs : 0 ≤ R)
    (main : ∀ t, ‖Y t‖ ≤ 241000*D*primitive r |t| - 31960*R*Rebate.area r (r^3) (16/3) |t|) :
    ‖∫ t in box (2/3), f t • Y t‖ ≤
      (41774 + 38239*r + 50610*r^3 + 24341*r^15)*D - (5797 + 4338*r + 4080*r^3)*R := by
  have b (t : ℝ) (_ht : t ∈ Ioc (-6:ℝ) 6) :
      ‖f t • Y t‖ ≤ 241000*D*(f t * primitive r |t|) - 31960*R*(f t * Rebate.area r (r^3) (16/3) |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (main t) (f_nn _)).trans_eq
    ring
  rw [short_box,← intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6)]
  apply (offset_mean (by norm_num) hr.1 (pow_nonneg hr.1 3) (by norm_num) (by positivity)
      _ (primitive_cont r) b).trans
  unfold Rebate.income
  linarith only [mul_le_mul_of_nonneg_right (average cert hr) hd,hs,mul_nonneg hr.1 hs,
    mul_nonneg (pow_nonneg hr.1 3) hs]

theorem late_mean (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (far : ∀ t : ℝ, 6 ≤ |t| → ‖Y t‖ ≤ 140000000*D*t^2) :
    ‖∫ t in (box (2/3))ᶜ, f t • Y t‖ ≤ 249/10^7*D := by
  rw [short_box]
  have e := outer (show 0 < (6:ℝ) by norm_num) (by decide : 0 < 17) hy
    (fun t ht => sharp_window (by linarith) (far t ht))
  apply e.trans
  push_cast
  linarith

end Burst

end
end Theory.KitaevStrict.JW.Stages
