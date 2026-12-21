import Kitaev.Stages.Radii

/-!
# A time-dependent spatial radius for the low-frequency filter

The factor exp(2 |t| / q) need only be averaged on the short
window. On [-9,9] it is controlled by the same primitive as the
propagation rate. Outside use polynomial decay of the filter.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {q t : ℝ}

theorem time_core (hq : 1 ≤ q) (t : ℝ) : timeWeight q t ≤ 3/2 + 2*Pulse.area |t| := by
  let z := exp (2*|t|)
  have h : 2*|t| + 1 ≤ z := add_one_le_exp _
  have e : exp (1/10+4*|t|) - exp (1/10) ≥ z*z-1 := by
    rw [exp_add,show 4*|t|=2*|t|+2*|t| by ring,exp_add]
    have a : 1 ≤ z := one_le_exp_iff.mpr (by positivity)
    have b : 1 ≤ exp (1/10) := one_le_exp_iff.mpr (by norm_num)
    change z*z-1 ≤ exp _*(z*z)-exp _
    linarith [mul_nonneg (sub_nonneg.mpr b)
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le a a))]
  have k : timeWeight q t ≤ z := exp_le_exp.mpr (div_le_self (by positivity) hq)
  unfold Pulse.area
  linarith [sq_nonneg (z-2)]

theorem time_wide (hq : 1 ≤ q) (ht : |t| ≤ 9*q) : timeWeight q t ≤ 10^8 := by
  have hp := one_pos.trans_le hq
  have h : 2*|t|/q ≤ 18 := (div_le_iff₀ hp).mpr (by linarith)
  apply (exp_le_exp.mpr h).trans
  rw [show (18:ℝ)=↑(18:ℕ)*1 by norm_num,exp_nat_mul]
  apply (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 18).trans
  norm_num

def center := Ioc (-9:ℝ) 9

def piece := center.indicator (fun t => f t * Pulse.area |t|)

def major (t : ℝ) := 3/2*f t + 2*piece t + 10^8*centerᶜ.indicator f t

theorem center_ms : MeasurableSet center := measurableSet_Ioc

theorem piece_integrable : Integrable piece volume :=
  integrable_indicator_iff center_ms |>.mpr
    ((f_cont.mul (Pulse.area_cont.comp continuous_id.abs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem major_integrable : Integrable major volume :=
  ((f_int.const_mul _).add (piece_integrable.const_mul _)).add
    ((f_int.indicator center_ms.compl).const_mul _)

theorem major_nn (t : ℝ) : 0 ≤ major t := by
  have h := f_nn t
  have a := Pulse.area_nn (abs_nonneg t)
  unfold major piece
  by_cases ht : t ∈ center
  · rw [indicator_of_mem ht,indicator_of_notMem (notMem_compl_iff.mpr ht)]
    positivity
  rw [indicator_of_notMem ht,indicator_of_mem (mem_compl ht)]
  positivity

theorem major_le (hq : 1 ≤ q) (ht : |t| ≤ 9*q) : f t * timeWeight q t ≤ major t := by
  have h := f_nn t
  unfold major piece
  by_cases hj : t ∈ center
  · rw [indicator_of_mem hj,indicator_of_notMem (notMem_compl_iff.mpr hj)]
    linarith [mul_le_mul_of_nonneg_left (time_core hq t) h]
  rw [indicator_of_notMem hj,indicator_of_mem (mem_compl hj)]
  linarith [mul_le_mul_of_nonneg_left (time_wide hq ht) h]

theorem major_total : (∫ t, major t) ≤ 103/50 := by
  have ip : (∫ t, piece t) ≤ 11/40 := by
    rw [piece,integral_indicator center_ms,center,
      ← intervalIntegral.integral_of_le (by norm_num : (-9:ℝ) ≤ 9)]
    exact Pulse.integral_area
  have it : (∫ t, centerᶜ.indicator f t) ≤ 6/9^19 := by
    rw [integral_indicator center_ms.compl]
    exact pulse_outer (by norm_num)
  unfold major
  have m : Integrable (fun t => 3/2*f t + 2*piece t) volume :=
    (f_int.const_mul _).add (piece_integrable.const_mul _)
  rw [integral_add m
      ((f_int.indicator center_ms.compl).const_mul _),
    integral_add (f_int.const_mul _) (piece_integrable.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,f_total]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ℝ → E}

theorem average_tail (hq : 1 ≤ q)
    (bound : ∀ t, ‖Y t‖ ≤ 2)
    (small : ∀ t, |t| ≤ 9*q → ‖Y t‖ ≤ (17/10^13 + 33/10^14*timeWeight q t)/q^16) :
    ‖∫ t, f t • Y t‖ ≤ 25/10^13/q^16 := by
  have hp := one_pos.trans_le hq
  let B := box q
  have ms : MeasurableSet B := measurableSet_Ioc
  let X := fun t => 17/10^13*f t + 33/10^14*major t
  have ix : Integrable X volume := (f_int.const_mul _).add (major_integrable.const_mul _)
  have xt : (∫ t, X t) ≤ 24/10^13 := by
    unfold X
    rw [integral_add (f_int.const_mul _) (major_integrable.const_mul _),
      integral_const_mul,integral_const_mul,f_total]
    linarith [major_total]
  have h (t : ℝ) :
      ‖f t • Y t‖ ≤ X t / q^16 + 2 * Bᶜ.indicator f t := by
    have hn := f_nn t
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    by_cases ht : t ∈ B
    · rw [indicator_of_notMem (notMem_compl_iff.mpr ht),mul_zero,add_zero]
      have ha := abs_le.mpr ⟨ht.1.le,ht.2⟩
      apply (mul_le_mul_of_nonneg_left (small t ha) hn).trans
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold X
      linarith [major_le hq ha]
    rw [indicator_of_mem (mem_compl ht)]
    have z : 0 ≤ X t := by have := major_nn t; unfold X; positivity
    exact le_add_of_nonneg_of_le (by positivity) (by linarith [mul_le_mul_of_nonneg_left (bound t) hn])
  apply (norm_integral_le_of_norm_le ((ix.div_const _).add
    ((f_int.indicator ms.compl).const_mul _)) (ae_of_all _ h)).trans
  simp only [Pi.add_apply]
  rw [integral_add (ix.div_const _) ((f_int.indicator ms.compl).const_mul _),
    integral_div,integral_const_mul,integral_indicator ms.compl]
  apply (add_le_add (div_le_div_of_nonneg_right xt (by positivity))
    (mul_le_mul_of_nonneg_left (pulse_outer (show 0 < 9*q by positivity)) (by norm_num))).trans
  field_simp
  linarith [one_le_pow₀ hq (n:=3)]

end
end Theory.KitaevStrict.JW.Stages
