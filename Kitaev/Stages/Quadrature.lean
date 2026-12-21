import Kitaev.Stages.Carrier
import Kitaev.Stages.Charges

/-!
# Rigorous quadrature of the two transport costs

The sums use the right endpoint for each increasing cost and the
cell-wise enclosure of the squared amplitude. The common denominator
includes the cell width 1/512.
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

def row (cost : ℕ → ℕ) (i : ℕ) := upper i * cost (i+1)

theorem quadrature {F : ℝ → ℝ} {cost : ℕ → ℕ} {den a : ℝ}
    (hc : Continuous F) (hm : MonotoneOn F (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ F t)
    (hd : 0 < den) (ha : 0 ≤ a)
    (hu : ∀ j, F (mesh j) ≤ (cost j:ℝ)/den)
    (h : 2*(tally (row cost) 4608:ℝ) ≤ a*(1491/2500)*512*(precision*den)) :
    (∫ t in (-9:ℝ)..9, weight t * F |t|) ≤ a := by
  have hp := precision_pos
  have k : Continuous (fun t => shape t * F |t|) :=
    shape_cont.mul (hc.comp continuous_id.abs)
  have b (i : ℕ) (t : ℝ) (v : t ∈ Icc (mesh i) (mesh (i+1))) :
      shape t * F |t| ≤ (row cost i:ℝ)/(precision*den) := by
    have z := cell_nn v
    rw [abs_of_nonneg z,row,Nat.cast_mul,← div_mul_div_comm]
    exact mul_le_mul (upper_le v) ((hm z (z.trans v.2) v.2).trans (hu _))
      (hn t z) (by positivity)
  have z : (∫ t in mesh 0..mesh 4608, shape t * F |t|) ≤
      ∑ i ∈ range 4608, (1/512:ℝ)*((row cost i:ℝ)/(precision*den)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=mesh)
      (fun _ _ => k.intervalIntegrable _ _)]
    apply sum_le_sum
    intro i _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (mesh_le i)
      (k.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (b i)
    rwa [intervalIntegral.integral_const,smul_eq_mul,mesh_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show mesh 0=0 by norm_num [mesh],
    show mesh 4608=9 by norm_num [mesh] ] at z
  rw [both_sides (F:=fun t => weight t * F |t|) (weight_cont.mul (hc.comp continuous_id.abs))
    (fun t => by simp only [weight_even,abs_neg])]
  simp only [weight,mul_assoc]
  rw [intervalIntegral.integral_const_mul,mul_left_comm,inv_mul_le_iff₀ integral_pos]
  apply (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right integral_le ha)
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sum_area : 2*tally (row areaNum) 4608*40*2500 ≤
    11*1491*512*(precision*(512*unit)) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sum_simple : 2*tally (row simpleNum) 4608*100*2500 ≤
    13*1491*512*(precision*(10*512^2)) := by decide +kernel

theorem integral_area : (∫ t in (-9:ℝ)..9, weight t * area |t|) ≤ 11/40 := by
  apply quadrature area_cont area_mono (fun _ => area_nn)
    (by have := unit_pos;positivity) (by norm_num) area_at
  have h : 2*(tally (row areaNum) 4608:ℝ)*40*2500 ≤
      11*1491*512*(precision*(512*(unit:ℝ))) := by exact_mod_cast sum_area
  linarith

theorem integral_simple : (∫ t in (-9:ℝ)..9, weight t * simple |t|) ≤ 13/100 := by
  apply quadrature simple_cont simple_mono (fun _ => simple_nn)
    (by norm_num) (by norm_num) simple_at
  have h : 2*(tally (row simpleNum) 4608:ℝ)*100*2500 ≤
      13*1491*512*((precision:ℝ)*(10*512^2)) := by exact_mod_cast sum_simple
  linarith

end Pulse

end
end Theory.KitaevStrict.JW.Stages
