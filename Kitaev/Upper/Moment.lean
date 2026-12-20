import Kitaev.Upper.Generator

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

/-! ### Explicit bounds on the sinc kernel -/


theorem mass_better : 4/5 ≤ mass := by
  let d (x : ℝ) := (1-5/3*x^2)^2
  let F (x : ℝ) := x-10/9*x^3+5/9*x^5
  have der (x : ℝ) : HasDerivAt F (d x) x := by
    unfold F d
    convert ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).const_mul (10/9:ℝ))).add
      (((hasDerivAt_id' x).pow 5).const_mul (5/9:ℝ)) using 1 <;> first | rfl | norm_num; ring
  have e : Continuous d := by unfold d;fun_prop
  have t : (∫ x : ℝ in Ioc (-(3/4)) (3/4), d x) = F (3/4) - F (-(3/4)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : -(3/4:ℝ) ≤ 3/4)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (e.intervalIntegrable _ _)
  have low (x : ℝ) (hx : x ∈ Ioc (-(3/4)) (3/4)) :
      d x ≤ sinc x ^ 20 := by
    have b : |x| ≤ 3/4 := abs_le.mpr ⟨hx.1.le,hx.2⟩
    have q : x^2 ≤ (3/4:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
    have u : 1-x^2/6 ≤ sinc x := by
      have e : sinc |x| = sinc x := by
        rcases le_total 0 x with g|g
        · rw [abs_of_nonneg g]
        · rw [abs_of_nonpos g,sinc_neg]
      rw [← e]
      rcases (abs_nonneg x).eq_or_lt with h|h
      · rw [← h, sinc_zero];nlinarith
      rw [sinc_of_ne_zero h.ne', le_div_iff₀ h]
      have g := sin_ge_sub_cube h.le
      rw [pow_succ, sq_abs] at g
      linarith
    have h := one_add_mul_le_pow (a:=-x^2/6) (by linarith) 10
    norm_num at h
    rw [show (20:ℕ) = 10*2 by rfl, pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    exact (show 1-5/3*x^2 ≤ (1-x^2/6)^10 by
      rw [show 1-x^2/6=1+ -x^2/6 by ring];linarith).trans
      (pow_le_pow_left₀ (by linarith) u 10)
  apply le_trans _ (setIntegral_le_integral (sinc_int 20 (by omega))
    (ae_of_all _ fun _ => Even.pow_nonneg (by decide : Even 20) _)
    (s := Ioc (-(3/4:ℝ)) (3/4)))
  apply le_trans _ (setIntegral_mono_on (e.integrableOn_Ioc ..) (sinc_int 20 (by omega)).integrableOn
    measurableSet_Ioc low)
  rw [t]
  norm_num [F]

theorem moment_dom (t : ℝ) : f t * (max 1 |t|)^17 ≤ 5/2 * (1+t^2)⁻¹ := by
  have v : |sinc t| * max 1 |t| ≤ 1 := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,mul_comm _ |t|,← abs_mul,sinc_mul]
    exact max_le (abs_sinc_le_one _) (abs_sin_le_one _)
  have u : mass⁻¹ ≤ 5/4 := by
    rw [inv_le_iff_one_le_mul₀ mass_pos]
    linarith [mass_better]
  have b : sinc t ^ 20 = |sinc t|^20 := by rw [Even.pow_abs (by decide : Even 20)]
  calc
    _ = mass⁻¹ * (|sinc t| * (max 1 |t|))^17 * |sinc t| * sinc t^2 := by
      rw [f,b,← sq_abs (sinc t)];ring
    _ ≤ 5/4 * 1^17 * 1 * (2 * (1+t^2)⁻¹) := by
      have := mass_pos
      gcongr
      · exact abs_sinc_le_one _
      · exact sinc_base _
    _ = _ := by ring


theorem moment_sharp : (∫ t, moment t) ≤ 8 := by
  apply (integral_mono moment_int (integrable_inv_one_add_sq.const_mul (5/2))
    moment_dom).trans
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith [pi_lt_d2]

theorem sinc_poly {t : ℝ} (h : t ∈ Ioc 0 1) :
    |t| * sinc t^20 ≤ t*(1-3/20*t^2)^20 := by
  have p := h.1
  have q := h.2
  have r := sin_bound (show |t| ≤ 1 by rw [abs_of_pos p];exact q)
  rw [abs_of_pos p] at r ⊢
  apply mul_le_mul_of_nonneg_left _ p.le
  have l : 0 ≤ sinc t := by
    rw [sinc_of_ne_zero p.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le
  apply pow_le_pow_left₀ l
  rw [sinc_of_ne_zero p.ne',div_le_iff₀ p]
  have b : t^5 ≤ t^3 := pow_le_pow_of_le_one p.le q (by decide)
  linarith [(abs_le.mp r).2,show 0 ≤ t^3 by positivity]

theorem sinc_local_integral :
    (∫ t in Ioc (0:ℝ) 1, |t| * sinc t^20) ≤ 10/63 := by
  let G (t : ℝ) := -(10/63)*(1-3/20*t^2)^21
  let g (t : ℝ) := t*(1-3/20*t^2)^20
  have k : Continuous g := by unfold g; fun_prop
  have v : Continuous (fun t : ℝ => |t| * sinc t^20) := by fun_prop
  have a (x : ℝ) : HasDerivAt G (g x) x := by
    unfold G g
    have z := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).const_mul (3/20:ℝ))
    convert (z.pow 21).const_mul (-(10/63):ℝ) using 1 <;> first | rfl | norm_num; ring
  apply (setIntegral_mono_on (v.integrableOn_Ioc ..) (k.integrableOn_Ioc ..)
    measurableSet_Ioc (fun _ h => sinc_poly h)).trans
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => a x) (k.intervalIntegrable _ _)]
  norm_num [G]

theorem sinc_first_int : Integrable (fun t : ℝ => |t| * sinc t^20) volume := by
  have c : Continuous (fun t : ℝ => |t| * sinc t^20) := by fun_prop
  apply (moment_int.const_mul mass).mono' c.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have k := mul_le_mul_of_nonneg_left (moment_one t) mass_pos.le
  rw [f,← mul_assoc,← mul_assoc,mul_inv_cancel₀ mass_pos.ne',one_mul,mul_comm _ |t|] at k
  exact k

theorem sinc_outer_integral :
    (∫ t in Ioi (1:ℝ), |t| * sinc t^20) ≤ 1/18 := by
  have k : IntegrableOn (fun t : ℝ => t^(-19:ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have e (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) : |t| * sinc t^20 ≤ t^(-19:ℝ) := by
    have p : 0 < t := zero_lt_one.trans ht
    rw [abs_of_pos p,sinc_of_ne_zero p.ne',div_pow,
      show (-19:ℝ)=-(↑(19:ℕ):ℝ) by norm_num,rpow_neg p.le,rpow_natCast]
    have a : sin t^20 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 20)]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a (by positivity)) p.le).trans_eq
      (by field_simp)
  apply (setIntegral_mono_on sinc_first_int.integrableOn k measurableSet_Ioi e).trans
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

theorem mean_time : (∫ t : ℝ, f t * |t|) ≤ 11/20 := by
  let g (t : ℝ) := |t| * sinc t^20
  have de : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge h.2) k
  have e := setIntegral_union de measurableSet_Ioi sinc_first_int.integrableOn sinc_first_int.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at e
  have b : (∫ t : ℝ in Ioi 0, g t) ≤ 10/63 + 1/18 :=
    e.le.trans (add_le_add sinc_local_integral sinc_outer_integral)
  have z := integral_comp_neg_Iic 0 g
  simp only [g,sinc_neg,abs_neg,neg_zero] at z
  have w := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic sinc_first_int
  rw [compl_Iic,z] at w
  have bound : (∫ t : ℝ, g t) ≤ 3/7 := by
    dsimp [g] at b ⊢
    linarith
  have tf (x : ℝ) : f x * |x| = mass⁻¹ * g x := by unfold f g;ring
  simp_rw [tf]
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ mass_pos]
  linarith [mass_better]

end Band
open Band

section Sharper
variable {A : Type*} [CStarAlgebra A] {H : A}

theorem drive_first (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * (11/20) := by
  have k : Integrable (fun t : ℝ => f t * |t|) volume := by
    apply moment_int.mono' (f_cont.mul continuous_id.abs).aestronglyMeasurable
    exact ae_of_all _ fun t => by
      change ‖f t * |t|‖ ≤ moment t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (abs_nonneg _))]
      exact moment_one t
  have a (t : ℝ) : ‖f t • window H x t‖ ≤ ‖x‖ * timeScale * (f t * |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans_eq
    ring
  apply (norm_integral_le_of_norm_le (k.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left mean_time (mul_nonneg (norm_nonneg _) timeScale_pos.le)

end Sharper

end
end Theory.KitaevStrict

