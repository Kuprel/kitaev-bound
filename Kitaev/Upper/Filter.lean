import Kitaev.Upper.Moment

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

theorem mass_pos : 0 < mass := lt_of_lt_of_le (by norm_num) mass_lo

def mixedWeight (t : ℝ) := mass⁻¹ * profile t

theorem mixedWeight_nn (t : ℝ) : 0 ≤ mixedWeight t :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (profile_nn _)

theorem mixedWeight_neg (t : ℝ) : mixedWeight (-t) = mixedWeight t := by rw [mixedWeight,profile_neg,mixedWeight]
theorem mixedWeight_cont : Continuous mixedWeight := continuous_const.mul profile_cont
theorem mixedWeight_int : Integrable mixedWeight volume := profile_int.const_mul _
theorem mixedWeight_total : (∫ t, mixedWeight t) = 1 := by
  unfold mixedWeight
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem mixedWeight_band {w : ℝ} (h : 20 ≤ |w|) :
    (∫ t : ℝ, mixedWeight t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  simp only [mixedWeight,mul_smul]
  rw [integral_smul,profile_band w h,smul_zero]

theorem inv_mass : mass⁻¹ ≤ 50/33 := by
  rw [inv_le_iff_one_le_mul₀ mass_pos]
  linarith [mass_lo]

theorem profile_abs (t : ℝ) :
    profile t = |sinc (3*t)|^4 * |sinc (t/2)|^16 := by
  rw [profile,Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 16)]

theorem factors (t : ℝ) :
    |t| * |sinc (3*t)| ≤ 1/3 ∧ |t| * |sinc (t/2)| ≤ 2 := by
  have e (x : ℝ) : |x| * |sinc x| ≤ 1 := by rw [← abs_mul,sinc_mul];exact abs_sin_le_one _
  have a := e (3*t)
  have b := e (t/2)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at a
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  constructor <;> linarith

theorem mixedWeight_decay (t : ℝ) : mixedWeight t * |t|^20 ≤ 1235 := by
  have ht := mass_pos
  calc
    _ = mass⁻¹ * ((|t| * |sinc (3*t)|)^4 * (|t| * |sinc (t/2)|)^16) := by
      rw [mixedWeight,profile_abs]; ring
    _ ≤ 50/33 * ((1/3:ℝ)^4 * 2^16) := by
      gcongr
      · exact inv_mass
      · exact (factors t).1
      · exact (factors t).2
    _ ≤ _ := by norm_num

theorem mixedWeight_moment_bound (t : ℝ) : mixedWeight t * (max 1 |t|)^7 ≤ 16 * (1+t^2)⁻¹ := by
  have ht := mass_pos
  have h := mixedWeight_nn t
  have u : mixedWeight t * (max 1 |t|)^9 ≤ 8 := by
    rw [mixedWeight,profile_abs]
    rcases le_total |t| 1 with a|a
    · rw [max_eq_left a,one_pow,mul_one]
      calc
        _ ≤ 50/33 * ((1:ℝ)^4 * 1^16) := by
          gcongr
          · exact inv_mass
          · exact abs_sinc_le_one _
          · exact abs_sinc_le_one _
        _ ≤ _ := by norm_num
    rw [max_eq_right a]
    calc
      _ = mass⁻¹ * ((|t| * |sinc (3*t)|)^4 * (|t| * |sinc (t/2)|)^5 * |sinc (t/2)|^11) := by ring
      _ ≤ 50/33 * ((1/3:ℝ)^4 * 2^5 * 1^11) := by
        gcongr
        · exact inv_mass
        · exact (factors t).1
        · exact (factors t).2
        · exact abs_sinc_le_one _
      _ ≤ _ := by norm_num
  have k : 1+t^2 ≤ 2 * (max 1 |t|)^2 := by
    have v := pow_le_pow_left₀ (abs_nonneg t) (le_max_right 1 |t|) 2
    rw [sq_abs] at v
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_max_left 1 |t|) 2]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ mixedWeight t * (max 1 |t|)^7)).trans
    (by linarith)

/-- Assumptions used by the spectral averaging and commutator estimates.
The fixed-scale argument uses the mixed sinc powers. The continuation
with changing scales uses a different normalized band-limited weight. -/
class SpectralWeight where
  val : ℝ → ℝ
  nn : ∀ t, 0 ≤ val t
  even : ∀ t, val (-t) = val t
  cont : Continuous val
  int : Integrable val volume
  total : (∫ t, val t) = 1
  band : ∀ {w : ℝ}, 20 ≤ |w| →
    (∫ t : ℝ, val t • Complex.exp (↑(w*t)*Complex.I)) = 0
  bound : ∀ t, val t * (max 1 |t|)^7 ≤ 16 * (1+t^2)⁻¹

instance (priority := low) mixedFilter : SpectralWeight where
  val := mixedWeight
  nn := mixedWeight_nn
  even := mixedWeight_neg
  cont := mixedWeight_cont
  int := mixedWeight_int
  total := mixedWeight_total
  band := mixedWeight_band
  bound := mixedWeight_moment_bound

def f [k : SpectralWeight] := k.val

theorem f_mixed (t : ℝ) : f t = mass⁻¹ * profile t := rfl
theorem f_decay (t : ℝ) : f t * |t|^20 ≤ 1235 := mixedWeight_decay t

variable [k : SpectralWeight]

theorem f_nn (t : ℝ) : 0 ≤ f t := k.nn _
theorem f_neg (t : ℝ) : f (-t) = f t := k.even _
theorem f_cont : Continuous f := k.cont
theorem f_int : Integrable f volume := k.int
theorem f_total : (∫ t, f t) = 1 := k.total
theorem f_band {w : ℝ} (h : 20 ≤ |w|) :
    (∫ t : ℝ, f t • Complex.exp (↑(w*t)*Complex.I)) = 0 := k.band h
theorem f_moment_bound (t : ℝ) : f t * (max 1 |t|)^7 ≤ 16 * (1+t^2)⁻¹ :=
  k.bound t

def moment (t : ℝ) := f t * (max 1 |t|)^7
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

def timeScale : ℝ := 400
theorem timeScale_pos : 0 < timeScale := by unfold timeScale;positivity
theorem timeScale_ge : 1 ≤ timeScale := by unfold timeScale;norm_num

def gap : ℝ := 1/200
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
    7 ≠ 0))) (f_nn t)

theorem first_dom (t : ℝ) : f t * |t| ≤ 2*f t + (1/64)*moment t := by
  rcases le_total |t| 2 with h|h
  · linarith [mul_le_mul_of_nonneg_left h (f_nn t),moment_nn t]
  have k : 64*|t| ≤ (max 1 |t|)^7 := by
    rw [pow_succ]
    have b : (64:ℝ) ≤ (max 1 |t|)^6 :=
      (by norm_num : (64:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) (h.trans (le_max_right ..)) _)
    exact mul_le_mul b (le_max_right ..) (abs_nonneg _) (by positivity)
  rw [moment]
  linarith [f_nn t, mul_le_mul_of_nonneg_left k (f_nn t)]

end Band

end
end Theory.KitaevStrict
