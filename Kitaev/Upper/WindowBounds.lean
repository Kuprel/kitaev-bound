import Kitaev.Upper.Excess

/-!
# Bounds on the window integrals

The short evolution uses whole windows with |t| ≤ 10 q. We compare
the two tails using the integrable powers 18 and 20. The estimates
hold after applying a continuous real linear map into any normed space.
-/

open Filter Set MeasureTheory Real
open scoped Interval

namespace Theory.KitaevStrict.Band
set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b D q : ℝ} {k : ℕ} {Y : ℝ → E}

theorem outer_pos (ha : 0 < a) (hk : 0 < k)
    (h : ∀ t, a < t → ‖Y t‖ * t^(k+1) ≤ b) :
    ‖∫ t in Ioi a, Y t‖ ≤ b / (k*a^k) := by
  have v : -((k+1:ℕ):ℝ) < -1 := by exact_mod_cast (show -((k:ℤ)+1) < -1 by omega)
  have u := integrableOn_Ioi_rpow_of_lt v ha
  have e (t : ℝ) (ht : a < t) : ‖Y t‖ ≤ b * t^(-((k+1:ℕ):ℝ)) := by
    have p := ha.trans ht
    rw [rpow_neg p.le,rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h t ht
  apply (norm_integral_le_of_norm_le (u.const_mul b) (ae_restrict_of_forall_mem
    measurableSet_Ioi e)).trans_eq
  rw [integral_const_mul,integral_Ioi_rpow_of_lt v ha,
    show -((k+1:ℕ):ℝ)+1=-(k:ℝ) by push_cast;ring,rpow_neg ha.le,rpow_natCast]
  field_simp

theorem outer (ha : 0 < a) (hk : 0 < k) (hy : Integrable Y volume)
    (h : ∀ t, a ≤ |t| → ‖Y t‖ * |t|^(k+1) ≤ b) :
    ‖∫ t in (Ioc (-a) a)ᶜ, Y t‖ ≤ 2*b / (k*a^k) := by
  have d : Disjoint (Iic (-a)) (Ioi a) :=
    Set.disjoint_left.mpr fun _ l r => (not_lt_of_ge (l.trans (by linarith : -a ≤ a))) r
  rw [compl_Ioc,setIntegral_union d measurableSet_Ioi hy.integrableOn hy.integrableOn,
    ← integral_comp_neg_Ioi,two_mul,add_div]
  apply (norm_add_le ..).trans
  refine add_le_add (outer_pos ha hk ?_) (outer_pos ha hk ?_)
  · intro t ht
    simpa only [abs_neg,abs_of_pos (ha.trans ht)] using
      h (-t) (by rw [abs_neg,abs_of_pos (ha.trans ht)];exact ht.le)
  · intro t ht
    simpa only [abs_of_pos (ha.trans ht)] using
      h t (by rw [abs_of_pos (ha.trans ht)];exact ht.le)

theorem outer_filter (ha : 0 < a) : (∫ t in (Ioc (-a) a)ᶜ, f t) ≤ 130/a^19 := by
  have h := outer (Y:=f) (b:=1235) ha (by decide : 0 < 19) f_int (fun t _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    exact f_decay t)
  exact (le_abs_self _).trans (h.trans_eq (by push_cast;ring))

theorem decay_window {t : ℝ} (ht0 : 0 < |t|) (h : ‖Y t‖ ≤ b*t^2) :
    ‖f t • Y t‖ * |t|^(17+1:ℕ) ≤ 1235*b := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
  have : 0 ≤ b*t^2 := (norm_nonneg _).trans h
  have ht := abs_pos.mp ht0
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left this (sq_pos_of_ne_zero ht)
  calc
    _ ≤ f t * (b*t^2) * |t|^(17+1:ℕ) := by have := f_nn t; gcongr
    _ = f t * |t|^20 * b := by rw [← sq_abs t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (f_decay t) hb

theorem short_average_bound {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : A/4 + 2*(1235*B)/(17*10^17) ≤ C) (hq : 1 ≤ q) (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (main : ∀ t : ℝ, |t| ≤ 10 → ‖Y t‖ ≤ (A*D)*area |t|)
    (far : ∀ t : ℝ, 10 ≤ |t| → |t| ≤ 10*q → ‖Y t‖ ≤ (B*D)*t^2) :
    ‖∫ t in Ioc (-(10*q)) (10*q), f t • Y t‖ ≤ C*D := by
  let Z := (Ioc (-(10*q)) (10*q)).indicator fun t => f t • Y t
  have hz : Integrable Z volume := hy.indicator measurableSet_Ioc
  have l : ‖∫ t in Ioc (-10:ℝ) 10, Z t‖ ≤ A*D*(1/4) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-10:ℝ) ≤ 10)]
    have b (t : ℝ) (ht : t ∈ Ioc (-10:ℝ) 10) :
        ‖Z t‖ ≤ A*D*(f t * area |t|) := by
      have v : t ∈ Ioc (-(10*q)) (10*q) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [show Z t = _ from indicator_of_mem v _,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (f_nn _),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (main t (abs_le.mpr ⟨ht.1.le,ht.2⟩)) (f_nn _)
    have c : Continuous (fun t => A*D*(f t * area |t|)) :=
      continuous_const.mul (f_cont.mul (area_cont.comp continuous_id.abs))
    apply (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-10:ℝ) ≤ 10)
      (ae_of_all _ b) (c.intervalIntegrable _ _)).trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left rate_integral (by positivity)
  have r : ‖∫ t in (Ioc (-10:ℝ) 10)ᶜ, Z t‖ ≤
      2*(1235*(B*D)) / ((17:ℕ) * (10:ℝ)^17) := by
    apply outer (by norm_num) (by decide) hz
    intro t ht
    by_cases h : t ∈ Ioc (-(10*q)) (10*q)
    · rw [show Z t = _ from indicator_of_mem h _]
      exact decay_window (by linarith) (far t ht (abs_le.mpr ⟨h.1.le,h.2⟩))
    rw [show Z t = _ from indicator_of_notMem h _,norm_zero,zero_mul]
    positivity
  rw [← integral_indicator measurableSet_Ioc,← integral_add_compl
    (s:=Ioc (-10:ℝ) 10) measurableSet_Ioc hz]
  apply (norm_add_le ..).trans ((add_le_add l r).trans _)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc hd]

theorem late_average_bound {B C : ℝ}
    (hc : 2*(1235*B)/(17*10^17) ≤ C) (hq : 1 ≤ q) (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (far : ∀ t : ℝ, 10*q ≤ |t| → ‖Y t‖ ≤ (B*q*D)*t^2) :
    ‖∫ t in (Ioc (-(10*q)) (10*q))ᶜ, f t • Y t‖ ≤ C*D/q^16 := by
  have hp : 0 < q := by linarith
  have e := outer (show 0 < 10*q by positivity) (by decide : 0 < 17) hy
    (fun t ht => decay_window (by linarith) (far t ht))
  apply e.trans
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right hc hd]

theorem short_average (hq : 1 ≤ q) (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (main : ∀ t : ℝ, |t| ≤ 10 → ‖Y t‖ ≤ (1044000*D)*area |t|)
    (far : ∀ t : ℝ, 10 ≤ |t| → |t| ≤ 10*q → ‖Y t‖ ≤ (10^19*D)*t^2) :
    ‖∫ t in Ioc (-(10*q)) (10*q), f t • Y t‖ ≤ 280000*D := by
  exact short_average_bound (by norm_num) (by norm_num) (by norm_num) hq hd hy main far

theorem late_average (hq : 1 ≤ q) (hd : 0 ≤ D)
    (hy : Integrable (fun t => f t • Y t) volume)
    (far : ∀ t : ℝ, 10*q ≤ |t| → ‖Y t‖ ≤ (15000000*q*D)*t^2) :
    ‖∫ t in (Ioc (-(10*q)) (10*q))ᶜ, f t • Y t‖ ≤ 23/10^9*D/q^16 := by
  exact late_average_bound (by norm_num) hq hd hy far

end
end Theory.KitaevStrict.Band
