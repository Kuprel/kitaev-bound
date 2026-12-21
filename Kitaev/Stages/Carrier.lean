import Kitaev.Stages.Heights
import Kitaev.Stages.Passband

/-!
# Normalization and tail estimates for the new filter

A lower sum on the first 512 cells suffices for normalization.
No bound on the omitted mass is required.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse
open Finset

theorem mesh_le (i : ℕ) : mesh i ≤ mesh (i+1) := by unfold mesh;gcongr;omega
theorem mesh_diff (i : ℕ) : mesh (i+1) - mesh i = 1/512 := by unfold mesh;push_cast;ring

def integral := ∫ t, shape t

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower_sum : 1491*512*precision ≤ 2*tally lower 512*2500 := by decide +kernel

theorem integral_le : 1491/2500 ≤ integral := by
  have z : (1491:ℝ)*512*precision ≤ 2*tally lower 512*2500 := by exact_mod_cast lower_sum
  have v : (∑ i ∈ range 512, (1/512:ℝ)*((lower i:ℝ)/precision)) ≤
      ∫ t in mesh 0..mesh 512, shape t := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=mesh)
      (fun i _ => shape_cont.intervalIntegrable _ _)]
    apply sum_le_sum
    intro i hi
    have j := mem_range.mp hi
    have e := intervalIntegral.integral_mono_on (μ:=volume) (mesh_le i)
      (continuous_const.intervalIntegrable _ _) (shape_cont.intervalIntegrable _ _)
      (fun _ ht => lower_le (by omega) ht)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mesh_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show mesh 0=0 by norm_num [mesh],
    show mesh 512=1 by norm_num [mesh] ] at v
  apply le_trans _ (setIntegral_le_integral shape_int (ae_of_all _ shape_nonneg)
    (s:=Ioc (-1:ℝ) 1))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    both_sides shape_cont shape_even]
  apply le_trans _ (mul_le_mul_of_nonneg_left v (by norm_num))
  rw [← mul_assoc,← mul_div_assoc,le_div_iff₀ precision_pos]
  linarith

theorem integral_pos : 0 < integral := lt_of_lt_of_le (by norm_num) integral_le

theorem shape_band (w : ℝ) (h : 20 ≤ |w|) :
    (∫ t : ℝ, shape t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  have c : (∫ t : ℝ, cos (w*t)*shape t) = 0 := shape_support w h
  have v : (∫ t : ℝ, sin (w*t)*shape t) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => sin (w*t)*shape t) volume
    simp only [mul_neg,sin_neg,shape_even,neg_mul,integral_neg] at z
    linarith
  have hi : Integrable (fun t : ℝ => cos (w*t)*shape t) volume :=
    shape_int.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  have u : Integrable (fun t : ℝ => sin (w*t)*shape t) volume :=
    shape_int.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)
  have e (t : ℝ) : shape t • Complex.exp (↑(w*t)*Complex.I) =
      ↑(cos (w*t)*shape t) + ↑(sin (w*t)*shape t)*Complex.I := by
    simp only [Complex.real_smul,Complex.exp_mul_I,Complex.ofReal_mul,
      Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  simp_rw [e]
  rw [integral_add (f := fun t => (↑(cos (w*t)*shape t):ℂ))
    (g := fun t => ↑(sin (w*t)*shape t)*Complex.I)
    (hi.ofReal (𝕜 := ℂ)) (u.ofReal.mul_const Complex.I),integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal,c,v]
  simp


def weight (t : ℝ) := integral⁻¹ * shape t

theorem weight_nn (t : ℝ) : 0 ≤ weight t :=
  mul_nonneg (inv_nonneg.mpr integral_pos.le) (shape_nonneg _)

theorem weight_even (t : ℝ) : weight (-t) = weight t := by rw [weight,shape_even,weight]
theorem weight_cont : Continuous weight := continuous_const.mul shape_cont
theorem weight_int : Integrable weight volume := shape_int.const_mul _
theorem weight_total : (∫ t, weight t) = 1 := by
  unfold weight
  rw [integral_const_mul]
  exact inv_mul_cancel₀ integral_pos.ne'

theorem weight_band {w : ℝ} (h : 20 ≤ |w|) :
    (∫ t : ℝ, weight t • Complex.exp (↑(w*t)*Complex.I)) = 0 := by
  simp only [weight,mul_smul]
  rw [integral_smul,shape_band w h,smul_zero]

theorem weight_le (t : ℝ) : weight t ≤ 17/10 := by
  rw [weight,inv_mul_le_iff₀ integral_pos]
  linarith [shape_le t,integral_le]

theorem weight_decay (t : ℝ) : weight t * |t|^20 ≤ 50 := by
  have h := pow_le_pow_left₀ (by positivity) (amp_decay t) 2
  rw [mul_pow,← pow_mul,show 10*2=20 by decide,sq_abs,mul_comm] at h
  rw [weight,mul_assoc,inv_mul_le_iff₀ integral_pos,shape]
  linarith [integral_le]

theorem weight_moment (t : ℝ) :
    weight t * (max 1 |t|)^7 ≤ 16 * (1+t^2)⁻¹ := by
  have h := weight_nn t
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total |t| (6/5) with a|a
  · have k : max 1 |t| ≤ 6/5 := max_le (by norm_num) a
    rw [← sq_abs t]
    calc
      _ ≤ (17/10:ℝ) * (6/5)^7 * (1+(6/5)^2) := by gcongr;exact weight_le t
      _ ≤ _ := by norm_num
  have v : 0 < |t| := by linarith
  rw [max_eq_right (by linarith : 1 ≤ |t|),← sq_abs t]
  apply le_of_mul_le_mul_right _ (show 0 < |t|^13 by positivity)
  rw [show weight t * |t|^7 * (1+|t|^2) * |t|^13 =
    (weight t * |t|^20)*(1+|t|^2) by ring]
  apply (mul_le_mul_of_nonneg_right (weight_decay t) (by positivity : 0 ≤ 1+|t|^2)).trans
  have y := pow_le_pow_left₀ (by norm_num) a 13
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 11)
    (sq_nonneg |t|)
  linarith [sq_nonneg |t|]

end Pulse

end
end Theory.KitaevStrict.JW.Stages
