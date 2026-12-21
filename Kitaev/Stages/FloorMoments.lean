import Kitaev.Stages.TailPolynomial
import Kitaev.Stages.MassCeiling
import Kitaev.Stages.MomentRows

/-!
# Lower bounds for four moments of the averaging kernel

Integrate the existing lower rectangles over [0,5/4], where every
power used here is increasing. An upper bound on the total mass before
normalization comes from the central rectangles and the degree-20 tail.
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

theorem integral_ceiling : integral ≤ 603/1000 := by
  have z : 2*(tally upper 1536:ℝ)*10000 ≤ 6025*512*(precision:ℝ) := by exact_mod_cast mass_ceiling
  have v : (∫ t in mesh 0..mesh 1536, shape t) ≤
      ∑ i ∈ range 1536, (1/512:ℝ)*((upper i:ℝ)/precision) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=mesh)
      (fun i _ => shape_cont.intervalIntegrable _ _)]
    apply sum_le_sum
    intro i _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (mesh_le i)
      (shape_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun _ ht => upper_le ht)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mesh_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show mesh 0=0 by norm_num [mesh],
    show mesh 1536=3 by norm_num [mesh],← mul_div_assoc] at v
  have b : 1/512*(tally upper 1536:ℝ)/precision ≤ 6025/20000 := by
    rw [div_le_iff₀ precision_pos]
    linarith
  have t := outer (Y:=shape) (b:=15) (by norm_num : (0:ℝ) < 3) (by decide : 0 < 19)
    shape_int (fun u _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (shape_nonneg u),shape]
      have g := pow_le_pow_left₀ (by positivity) (amp_sharp u) 2
      rw [mul_pow,← pow_mul,show 10*2=20 by decide,sq_abs,mul_comm] at g
      rw [show (19:ℕ)+1 = 20 by decide]
      linarith only [g])
  have h := (le_abs_self _).trans t
  push_cast at h
  rw [integral,← integral_add_compl (s:=Ioc (-3:ℝ) 3) measurableSet_Ioc shape_int,
    ← intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ 3),both_sides shape_cont shape_even]
  linarith only [v,b,h]

theorem moment_floor {e : ℕ} {a T : ℝ} (ha : 0 ≤ a) (ht : 5/4 ≤ T)
    (h : a*(603/1000)*(512*precision*512^e) ≤ 2*(tally (momentRow e) 640:ℝ)) :
    a ≤ ∫ t in -T..T, f t * |t|^e := by
  have c : Continuous (fun t => shape t * |t|^e) := shape_cont.mul (continuous_id.abs.pow _)
  have v : (∑ i ∈ range 640, (1/512:ℝ)*((momentRow e i:ℝ)/(precision*512^e))) ≤
      ∫ t in mesh 0..mesh 640, shape t * |t|^e := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=mesh)
      (fun i _ => c.intervalIntegrable _ _)]
    apply sum_le_sum
    intro i hi
    have j := mem_range.mp hi
    have b (u : ℝ) (hu : u ∈ Set.Icc (mesh i) (mesh (i+1))) :
        (momentRow e i:ℝ)/(precision*512^e) ≤ shape u * |u|^e := by
      rw [momentRow,Nat.cast_mul,Nat.cast_pow,← div_mul_div_comm,← div_pow]
      exact mul_le_mul (lower_le (by omega) hu)
        (pow_le_pow_left₀ (by unfold mesh;positivity) (hu.1.trans (le_abs_self u)) e)
        (by positivity) (shape_nonneg u)
    have z := intervalIntegral.integral_mono_on (μ:=volume) (mesh_le i)
      (continuous_const.intervalIntegrable _ _) (c.intervalIntegrable _ _) b
    rwa [intervalIntegral.integral_const,smul_eq_mul,mesh_diff] at z
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show mesh 0=0 by norm_num [mesh],
    show mesh 640=5/4 by norm_num [mesh],← mul_div_assoc] at v
  have v' : (∫ t in (0:ℝ)..5/4, shape t * |t|^e) ≤ ∫ t in 0..T, shape t * |t|^e := by
    apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) ht _
      (c.intervalIntegrable _ _)
    exact ae_of_all _ (fun t => mul_nonneg (shape_nonneg t) (by positivity))
  change a ≤ ∫ t in -T..T, weight t * |t|^e
  rw [both_sides (F:=fun t => weight t * |t|^e) (weight_cont.mul (continuous_id.abs.pow _))
    (fun t => by rw [weight_even,abs_neg])]
  simp only [weight,mul_assoc]
  rw [intervalIntegral.integral_const_mul,mul_left_comm,← div_eq_inv_mul,le_div_iff₀ integral_pos]
  apply (mul_le_mul_of_nonneg_left integral_ceiling ha).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (v.trans v') (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc (2:ℝ),le_div_iff₀ (by have := precision_pos;positivity)]
  linarith only [h]

end Pulse

end
end Theory.KitaevStrict.JW.Stages
