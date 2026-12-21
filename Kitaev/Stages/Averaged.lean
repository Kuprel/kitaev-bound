import Kitaev.Stages.TailPolynomial
import Kitaev.Stages.Integrated
import Kitaev.Stages.Quadrature
import Kitaev.Stages.FourMoments

/-!
# Averaging the integrated bounds

The window of retained times is [-9q,9q]. We keep separate accounts for
the linear and nonlinear parts of the exponential on [-9,9].
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

theorem primitive_cont (r : ℝ) : Continuous (primitive r) :=
  (continuous_const.mul Pulse.simple_cont).add (continuous_const.mul Pulse.area_cont)

theorem average_primitive {r : ℝ} (hr : r ∈ Icc 0 1) :
    (∫ t in (-9:ℝ)..9, f t * primitive r |t|) ≤ (1-r)*(13/100)+r*(11/40) := by
  have a : Continuous (fun t => (1-r)*(f t * Pulse.simple |t|)) :=
    continuous_const.mul (f_cont.mul (Pulse.simple_cont.comp continuous_id.abs))
  have b : Continuous (fun t => r*(f t * Pulse.area |t|)) :=
    continuous_const.mul (f_cont.mul (Pulse.area_cont.comp continuous_id.abs))
  simp only [primitive,mul_add,mul_left_comm (f _)]
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left Pulse.integral_simple (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left Pulse.integral_area hr.1)

def box (q : ℝ) := Ioc (-(9*q)) (9*q)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q r D : ℝ} {Y : ℝ → E}

theorem offset_mean {T W Z b v : ℝ} (hT : 5/4 ≤ T)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hv : 0 ≤ v) (hz : 0 ≤ Z)
    (P : ℝ → ℝ) (cp : Continuous P)
    (h : ∀ t ∈ Ioc (-T) T, ‖Y t‖ ≤ W*(f t * P |t|) - Z*(f t * Rebate.area r b v |t|)) :
    ‖∫ t in -T..T, Y t‖ ≤
      W*(∫ t in -T..T, f t * P |t|) - Z*Rebate.income r b v := by
  have x : Continuous (fun t => W*(f t * P |t|)) :=
    continuous_const.mul (f_cont.mul (cp.comp continuous_id.abs))
  have y : Continuous (fun t => Z*(f t * Rebate.area r b v |t|)) :=
    continuous_const.mul (f_cont.mul ((Rebate.area_cont r b v).comp continuous_id.abs))
  apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (ae_of_all _ h) ((x.sub y).intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_sub (x.intervalIntegrable _ _) (y.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (Rebate.income_le hT hr hb hv) hz)

theorem short_mean {R : ℝ} (hr : r ∈ Icc 0 1) (hq : 1 ≤ q) (hd : 0 ≤ D) (hs : 0 ≤ R)
    (hy : Integrable (fun t => f t • Y t) volume)
    (main : ∀ t, ‖Y t‖ ≤ 321000*D*primitive r |t| - 31960*R*Rebate.area r r 4 |t|)
    (far : ∀ t : ℝ, 9 ≤ |t| → |t| ≤ 9*q → ‖Y t‖ ≤ 558*10^16*D*t^2) :
    ‖∫ t in box q, f t • Y t‖ ≤ (42715+46545*r)*D - (5797+5350*r)*R := by
  let Z := (box q).indicator fun t => f t • Y t
  have hz : Integrable Z volume := hy.indicator measurableSet_Ioc
  have l : ‖∫ t in Ioc (-9:ℝ) 9, Z t‖ ≤
      321000*D*((1-r)*(13/100)+r*(11/40)) - 31960*R*Rebate.income r r 4 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-9:ℝ) ≤ 9)]
    have b (t : ℝ) (ht : t ∈ Ioc (-9:ℝ) 9) :
        ‖Z t‖ ≤ 321000*D*(f t * primitive r |t|) - 31960*R*(f t * Rebate.area r r 4 |t|) := by
      have v : t ∈ box q := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [show Z t = _ from indicator_of_mem v _,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (f_nn _)]
      apply (mul_le_mul_of_nonneg_left (main t) (f_nn _)).trans_eq
      ring
    apply (offset_mean (by norm_num) hr.1 hr.1 (by norm_num) (by positivity)
      _ (primitive_cont r) b).trans
    exact sub_le_sub (mul_le_mul_of_nonneg_left (average_primitive hr) (by positivity)) le_rfl
  have a : ‖∫ t in (Ioc (-9:ℝ) 9)ᶜ, Z t‖ ≤
      2*(25*(558*10^16*D)) / ((17:ℕ) * (9:ℝ)^17) := by
    apply outer (by norm_num) (by decide) hz
    intro t ht
    by_cases h : t ∈ box q
    · rw [show Z t = _ from indicator_of_mem h _]
      exact sharp_window (by linarith) (far t ht (abs_le.mpr ⟨h.1.le,h.2⟩))
    rw [show Z t = _ from indicator_of_notMem h _,norm_zero,zero_mul]
    positivity
  rw [← integral_indicator (show MeasurableSet (box q) from measurableSet_Ioc),
    ← integral_add_compl (s:=Ioc (-9:ℝ) 9) measurableSet_Ioc hz]
  apply (norm_add_le ..).trans ((add_le_add l a).trans _)
  push_cast
  unfold Rebate.income
  linarith only [hd,mul_nonneg hr.1 hd,hs,mul_nonneg hr.1 hs]

theorem late_mean (hq : 1 ≤ q) (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (far : ∀ t : ℝ, 9*q ≤ |t| → ‖Y t‖ ≤ 96000000*q*D*t^2) :
    ‖∫ t in (box q)ᶜ, f t • Y t‖ ≤ 22/10^9*D/q^16 := by
  have hp : 0 < q := by linarith
  have e := outer (show 0 < 9*q by positivity) (by decide : 0 < 17) hy
    (fun t ht => sharp_window (by linarith) (far t ht))
  apply e.trans
  push_cast
  field_simp
  linarith

end
end Theory.KitaevStrict.JW.Stages
