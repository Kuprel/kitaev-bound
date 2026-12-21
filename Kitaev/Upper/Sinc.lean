import Kitaev.Limit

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

/-! ### The compact frequency support of a power of sinc -/

open Real

theorem sinc_mul (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero h];field

theorem sinc_base (x : ℝ) : sinc x ^ 2 ≤ 2 * (1+x^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one,mul_comm _ (x^2),
    ← mul_pow, sinc_mul]
  have h := abs_sinc_le_one x
  have u := abs_sin_le_one x
  nlinarith [sq_abs (sinc x),sq_abs (sin x),abs_nonneg (sinc x),abs_nonneg (sin x)]

theorem sinc_int (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun t : ℝ => sinc t ^ n) volume := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ ?_)
  intro t
  rw [Real.norm_eq_abs, abs_pow]
  apply (pow_le_pow_of_le_one (abs_nonneg _) (abs_sinc_le_one _) hn).trans
  rw [sq_abs]
  exact sinc_base _

theorem sinc_cos_int (n : ℕ) (hn : 2 ≤ n) (w : ℝ) :
    Integrable (fun t : ℝ => cos (w*t) * sinc t ^ n) volume := by
  apply (sinc_int n hn).bdd_mul (c := 1) (by fun_prop)
  exact ae_of_all _ fun _ => abs_cos_le_one _

def dil (a t : ℝ) := a^2 * sinc (a*t)^2

theorem int_dil (a : ℝ) : Integrable (dil a) volume := by
  by_cases h : a = 0
  · unfold dil; simp [h]
  exact ((integrable_comp_mul_left_iff (fun t => sinc t^2) h).2 (sinc_int 2 le_rfl)).const_mul _

theorem eq_dil (a : ℝ) :
    (∫ t, dil a t) = |a| * ∫ t : ℝ, sinc t ^ 2 := by
  unfold dil
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => sinc t ^ 2) a,
    smul_eq_mul]
  by_cases h : a = 0
  · simp [h]
  rw [abs_inv,← sq_abs a]
  field_simp

theorem dil_sin (a t : ℝ) : dil a t * t^2 = sin (a*t)^2 := by
  rw [← sinc_mul (a*t),dil];ring

theorem cos_base (a t : ℝ) :
    cos ((2*a)*t) * sinc t^2 =
      (dil (a+1) t + dil (a-1) t - 2*dil a t)/2 := by
  by_cases h : t=0
  · simp [h,dil];ring
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [div_mul_eq_mul_div,sub_mul,add_mul,dil_sin,dil_sin,mul_assoc (2:ℝ) (dil a t),dil_sin,
    mul_assoc,mul_comm (sinc t ^ 2), ← mul_pow,sinc_mul]
  simp only [sin_sq_eq_half_sub]
  rw [show 2*((a+1)*t)=2*a*t+2*t by ring,show 2*((a-1)*t)=2*a*t-2*t by ring,
    cos_add,cos_sub,mul_assoc (2:ℝ) a]
  ring

theorem band_two (w : ℝ) (h : 2 ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ 2) = 0 := by
  let a := w/2
  have b : |a+1| + |a-1| = 2*|a| := by
    have u : 1 ≤ |a| := by norm_num [a,abs_div];linarith
    rcases le_total 0 a with t|t
    · rw [abs_of_nonneg t] at u
      rw [abs_of_nonneg t,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];ring
    · rw [abs_of_nonpos t] at u
      rw [abs_of_nonpos t,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];ring
  rw [show w=2*a by unfold a;ring]
  simp_rw [cos_base]
  rw [integral_div,integral_sub (f := fun t => dil (a+1) t + dil (a-1) t)
    ((int_dil _).add (int_dil _)) ((int_dil _).const_mul _),
    integral_add (int_dil _) (int_dil _),integral_const_mul,eq_dil,eq_dil,eq_dil,← add_mul,b]
  ring

theorem average (w t : ℝ) :
    (∫ u in Ioc (-1:ℝ) 1, cos ((w+u)*t)) = 2*cos (w*t)*sinc t := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases h : t=0
  · simp [h];norm_num
  rw [intervalIntegral.integral_comp_add_left (fun u => cos (u*t)) w,
    intervalIntegral.integral_comp_mul_right cos h,integral_cos,smul_eq_mul,
    add_mul,add_mul,one_mul,neg_one_mul,← sub_eq_add_neg,sin_add,sin_sub,sinc_of_ne_zero h]
  field_simp
  ring

theorem band (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * sinc t ^ n) = 0 := by
  induction n, hn using Nat.le_induction generalizing w with
  | base => exact band_two w (by exact_mod_cast h)
  | succ n hn ih =>
    let μ := volume.restrict (Ioc (-1:ℝ) 1)
    let f (t u : ℝ) := cos ((w+u)*t) * sinc t ^ n
    have hz : Integrable (fun _ : ℝ => (1:ℝ)) μ := by
      exact integrableOn_const (measure_Ioc_lt_top ..).ne
    have hf : Integrable (Function.uncurry f) (volume.prod μ) := by
      apply ((sinc_int n hn).mul_prod hz).bdd_mul (f := fun p : ℝ × ℝ => cos ((w+p.2)*p.1))
        (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _) |>.congr
      exact ae_of_all _ fun p => by simp [f,Function.uncurry]
    have e (t : ℝ) : ∫ u, f t u ∂μ = 2*(cos (w*t)*sinc t^(n+1)) := by
      dsimp only [μ,f]
      rw [integral_mul_const, average,pow_succ];ring
    have v : (∫ u, ∫ t, f t u ∂volume ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      apply ih
      push_cast at h
      have k : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
      have s := abs_sub (w+u) u
      rw [add_sub_cancel_right] at s
      linarith
    rw [← integral_integral_swap hf] at v
    simp_rw [e] at v
    rw [integral_const_mul] at v
    linarith

theorem band_complex (n : ℕ) (hn : 2 ≤ n) (w : ℝ) (h : (n:ℝ) ≤ |w|) :
    (∫ t : ℝ, sinc t ^ n • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  have v : (∫ t : ℝ, sin (w*t)*sinc t^n) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => sin (w*t) * sinc t^n) volume
    simp only [mul_neg, sin_neg,sinc_neg,neg_mul,integral_neg] at z
    linarith
  have u : Integrable (fun t : ℝ => sin (w*t) * sinc t^n) volume :=
    (sinc_int n hn).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have e (t : ℝ) : sinc t ^ n • Complex.exp (↑(w*t)*Complex.I) =
      ↑(cos (w*t)*sinc t^n) + ↑(sin (w*t)*sinc t^n)*Complex.I := by
    simp only [Complex.real_smul,Complex.exp_mul_I,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  simp_rw [e]
  rw [integral_add (f := fun t => (↑(cos (w*t)*sinc t^n):ℂ))
    (g := fun t => ↑(sin (w*t)*sinc t^n)*Complex.I)
    ((sinc_cos_int n hn w).ofReal (𝕜 := ℂ)) (u.ofReal.mul_const Complex.I),integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal,band n hn w h,v]
  simp


/-! ### Four wider factors and sixteen narrower factors -/

def mixed (k : ℕ) (t : ℝ) := sinc (6*t)^k * sinc t^16

theorem mixed_int (k : ℕ) : Integrable (mixed k) volume := by
  apply (sinc_int 16 (by decide)).bdd_mul (c:=1) (f:=fun t => sinc (6*t)^k) (by fun_prop)
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)

theorem mixed_band (k : ℕ) (w : ℝ) (h : 16+6*(k:ℝ) ≤ |w|) :
    (∫ t : ℝ, cos (w*t) * mixed k t) = 0 := by
  induction k generalizing w with
  | zero =>
    simpa only [mixed,pow_zero,one_mul] using band 16 (by decide) w (by norm_num at h ⊢; exact h)
  | succ k ih =>
    let μ := volume.restrict (Ioc (-1:ℝ) 1)
    let g (t u : ℝ) := cos ((w+6*u)*t) * mixed k t
    have hz : Integrable (fun _ : ℝ => (1:ℝ)) μ :=
      integrableOn_const (measure_Ioc_lt_top ..).ne
    have hg : Integrable (Function.uncurry g) (volume.prod μ) := by
      apply ((mixed_int k).mul_prod hz).bdd_mul (f := fun p : ℝ × ℝ => cos ((w+6*p.2)*p.1))
        (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _) |>.congr
      exact ae_of_all _ fun p => by simp [g,Function.uncurry]
    have e (t : ℝ) : ∫ u, g t u ∂μ = 2*(cos (w*t)*mixed (k+1) t) := by
      dsimp only [μ,g]
      have a := average (w/6) (6*t)
      simp_rw [show ∀ u : ℝ, (w/6+u)*(6*t) = (w+6*u)*t by intro u; ring,
        show w/6*(6*t)=w*t by ring] at a
      rw [integral_mul_const,a,mixed,mixed,pow_succ]
      ring
    have v : (∫ u, ∫ t, g t u ∂volume ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
      apply ih
      push_cast at h
      have b : |6*u| ≤ 6 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
      have s := abs_sub (w+6*u) (6*u)
      rw [add_sub_cancel_right] at s
      linarith
    rw [← integral_integral_swap hg] at v
    simp_rw [e] at v
    rw [integral_const_mul] at v
    linarith

def profile (t : ℝ) := sinc (3*t)^4 * sinc (t/2)^16

theorem profile_eq (t : ℝ) : profile t = mixed 4 ((1/2)*t) := by
  rw [profile,mixed,show 6*(1/2*t)=3*t by ring,show (1/2:ℝ)*t=t/2 by ring]

theorem profile_int : Integrable profile volume := by
  simp_rw [funext profile_eq]
  exact (integrable_comp_mul_left_iff (mixed 4) (by norm_num : (1/2:ℝ) ≠ 0)).2 (mixed_int 4)

theorem profile_nn (t : ℝ) : 0 ≤ profile t := by unfold profile; positivity
theorem profile_neg (t : ℝ) : profile (-t) = profile t := by
  simp only [profile,mul_neg,neg_div,sinc_neg]

theorem profile_band (w : ℝ) (h : 20 ≤ |w|) :
    (∫ t : ℝ, profile t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  have c : (∫ t : ℝ, cos (w*t)*profile t) = 0 := by
    have z := Measure.integral_comp_mul_left (fun t => cos (2*w*t)*mixed 4 t) (1/2:ℝ)
    simp_rw [show ∀ t : ℝ, 2*w*(1/2*t)=w*t by intro t; ring,← profile_eq] at z
    rw [z,mixed_band 4 _ (by rw [abs_mul]; norm_num;linarith),smul_zero]
  have v : (∫ t : ℝ, sin (w*t)*profile t) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => sin (w*t)*profile t) volume
    simp only [mul_neg,sin_neg,profile_neg,neg_mul,integral_neg] at z
    linarith
  have hi : Integrable (fun t : ℝ => cos (w*t)*profile t) volume :=
    profile_int.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  have u : Integrable (fun t : ℝ => sin (w*t)*profile t) volume :=
    profile_int.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have e (t : ℝ) : profile t • Complex.exp (↑(w*t)*Complex.I) =
      ↑(cos (w*t)*profile t) + ↑(sin (w*t)*profile t)*Complex.I := by
    simp only [Complex.real_smul,Complex.exp_mul_I,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  simp_rw [e]
  rw [integral_add (f := fun t => (↑(cos (w*t)*profile t):ℂ))
    (g := fun t => ↑(sin (w*t)*profile t)*Complex.I)
    (hi.ofReal (𝕜 := ℂ)) (u.ofReal.mul_const Complex.I),integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal,c,v]
  simp

end Band

end
end Theory.KitaevStrict
