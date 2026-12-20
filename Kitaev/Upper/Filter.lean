import Kitaev.Upper.Sinc

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real

/-! ### A normalized band-limited weight with an explicit moment bound -/

def mass := ∫ t : ℝ, sinc t ^ 20

theorem mass_lo : 1/8 ≤ mass := by
  have e : IntegrableOn (fun _ : ℝ => (1/4:ℝ)) (Icc 0 (1/2:ℝ)) volume :=
    continuous_const.integrableOn_Icc
  have h (x : ℝ) (hx : x ∈ Icc 0 (1/2:ℝ)) : 1/4 ≤ sinc x ^ 20 := by
    have u : 23/24 ≤ sinc x := by
      rcases hx.1.eq_or_lt with t|t
      · rw [← t,sinc_zero];norm_num
      rw [sinc_of_ne_zero t.ne',le_div_iff₀ t]
      nlinarith [sin_ge_sub_cube hx.1,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) hx.1]
    exact (show (1/4:ℝ) ≤ (23/24:ℝ)^20 by norm_num).trans (pow_le_pow_left₀ (by norm_num) u _)
  have t := setIntegral_mono_on e (sinc_int 20 (by omega)).integrableOn measurableSet_Icc h
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at t
  unfold mass
  apply le_trans _ (setIntegral_le_integral (sinc_int 20 (by omega))
    (ae_of_all _ fun _ => Even.pow_nonneg (by decide : Even 20) _) (s := Icc 0 (1/2:ℝ)))
  linarith

theorem mass_pos : 0 < mass := lt_of_lt_of_le (by norm_num) mass_lo

def f (t : ℝ) := mass⁻¹ * sinc t ^ 20
theorem f_nn (t : ℝ) : 0 ≤ f t :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (Even.pow_nonneg (by decide : Even 20) _)

theorem f_cont : Continuous f := by unfold f;fun_prop
theorem f_int : Integrable f volume := (sinc_int 20 (by omega)).const_mul _
theorem f_total : (∫ t, f t) = 1 := by
  unfold f
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem f_band {w : ℝ} (h : 20 ≤ |w|) :
    (∫ t : ℝ, f t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  simp only [f,mul_smul]
  rw [integral_smul,band_complex _ (by decide) w (by exact_mod_cast h),smul_zero]

theorem f_moment_bound (t : ℝ) : f t * (max 1 |t|)^17 ≤ 16 * (1+t^2)⁻¹ := by
  have v : |sinc t| * max 1 |t| ≤ 1 := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,mul_comm _ |t|,← abs_mul,sinc_mul]
    exact max_le (abs_sinc_le_one _) (abs_sin_le_one _)
  have u : mass⁻¹ ≤ 8 := by
    rw [inv_le_iff_one_le_mul₀ mass_pos]
    linarith [mass_lo]
  have b : sinc t ^ 20 = |sinc t|^20 := by rw [Even.pow_abs (by decide : Even 20)]
  calc
    _ = mass⁻¹ * (|sinc t| * (max 1 |t|))^17 * |sinc t| * sinc t^2 := by
      rw [f,b,← sq_abs (sinc t)];ring
    _ ≤ 8 * 1^17 * 1 * (2 * (1+t^2)⁻¹) := by
      have := mass_pos
      gcongr
      · exact abs_sinc_le_one _
      · exact sinc_base _
    _ = _ := by ring

def moment (t : ℝ) := f t * (max 1 |t|)^17
theorem moment_nn (t : ℝ) : 0 ≤ moment t :=
  mul_nonneg (f_nn t) (by positivity)
theorem moment_cont : Continuous moment := by unfold moment;have := f_cont;fun_prop
theorem moment_int : Integrable moment volume := by
  apply (integrable_inv_one_add_sq.const_mul (16)).mono' moment_cont.aestronglyMeasurable
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (moment_nn t)];exact f_moment_bound t

theorem moment_bound : (∫ t, moment t) ≤ 64 := by
  apply (integral_mono moment_int (integrable_inv_one_add_sq.const_mul (16))
    f_moment_bound).trans
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith [pi_lt_four]

def timeScale : ℝ := 1024
theorem timeScale_pos : 0 < timeScale := by unfold timeScale;positivity
theorem timeScale_ge : 1 ≤ timeScale := by unfold timeScale;norm_num

def gap : ℝ := 1/512
theorem gap_pos : 0 < gap := by unfold gap;positivity
theorem gap_width : 20 ≤ timeScale*(10*gap) := by norm_num [gap,timeScale]

theorem zero_mean {w : ℝ} (h : 10*gap ≤ |w|) :
    (∫ t : ℝ, f t • Complex.exp (↑(timeScale*t*w)*Complex.I)) = 0 := by
  simp_rw [mul_right_comm timeScale _ w]
  apply f_band
  rw [abs_mul,abs_of_pos timeScale_pos]
  exact gap_width.trans (mul_le_mul_of_nonneg_left h timeScale_pos.le)

theorem moment_one (t : ℝ) : f t*|t| ≤ moment t := by
  have h : 1 ≤ max (1:ℝ) |t| := le_max_left ..
  exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_self_pow₀ h (by decide :
    17 ≠ 0))) (f_nn t)

theorem first_dom (t : ℝ) : f t * |t| ≤ 2*f t + (1/64)*moment t := by
  rcases le_total |t| 2 with h|h
  · linarith [mul_le_mul_of_nonneg_left h (f_nn t),moment_nn t]
  have k : 64*|t| ≤ (max 1 |t|)^17 := by
    rw [pow_succ]
    have b : (64:ℝ) ≤ (max 1 |t|)^16 :=
      (by norm_num : (64:ℝ) ≤ 2^16).trans (pow_le_pow_left₀ (by norm_num) (h.trans (le_max_right ..)) _)
    exact mul_le_mul b (le_max_right ..) (abs_nonneg _) (by positivity)
  rw [moment]
  linarith [f_nn t, mul_le_mul_of_nonneg_left k (f_nn t)]

end Band

end
end Theory.KitaevStrict
