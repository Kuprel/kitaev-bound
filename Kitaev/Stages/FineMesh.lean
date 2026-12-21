import Kitaev.Stages.Steep
import Kitaev.Stages.EdgeMesh

/-!
# Shorter integration interval

Use the same mesh and the same lower sum for the denominator.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Faster
open Pulse Finset

def row (cost : ℕ → ℕ) (i : ℕ) := exactUpper i * cost (i+1)

theorem quadrature {F : ℝ → ℝ} {cost : ℕ → ℕ} {den a : ℝ}
    (hc : Continuous F) (hm : MonotoneOn F (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ F t)
    (hd : 0 < den) (ha : 0 ≤ a)
    (hu : ∀ j, F (mesh j) ≤ (cost j:ℝ)/den)
    (h : 2*(tally (Faster.row cost) 3072:ℝ) ≤ a*(1491/2500)*512*(precision*den)) :
    (∫ t in (-6:ℝ)..6, weight t * F |t|) ≤ a := by
  have hp := precision_pos
  have k : Continuous (fun t => shape t * F |t|) :=
    shape_cont.mul (hc.comp continuous_id.abs)
  have b (i : ℕ) (t : ℝ) (v : t ∈ Icc (mesh i) (mesh (i+1))) :
      shape t * F |t| ≤ (Faster.row cost i:ℝ)/(precision*den) := by
    have z := cell_nn v
    rw [abs_of_nonneg z,Faster.row,Nat.cast_mul,← div_mul_div_comm]
    exact mul_le_mul (exactUpper_le v) ((hm z (z.trans v.2) v.2).trans (hu _))
      (hn t z) (by positivity)
  have z : (∫ t in mesh 0..mesh 3072, shape t * F |t|) ≤
      ∑ i ∈ range 3072, (1/512:ℝ)*((Faster.row cost i:ℝ)/(precision*den)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=mesh)
      (fun _ _ => k.intervalIntegrable _ _)]
    apply sum_le_sum
    intro i _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (mesh_le i)
      (k.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (b i)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mesh_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show mesh 0=0 by norm_num [mesh],
    show mesh 3072=6 by norm_num [mesh] ] at z
  rw [both_sides (F:=fun t => weight t * F |t|) (weight_cont.mul (hc.comp continuous_id.abs))
    (fun t => by simp only [weight_even,abs_neg])]
  simp only [weight,mul_assoc]
  rw [intervalIntegral.integral_const_mul,mul_left_comm,inv_mul_le_iff₀ integral_pos]
  apply (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right integral_le ha)
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Faster

end
end Theory.KitaevStrict.JW.Stages
