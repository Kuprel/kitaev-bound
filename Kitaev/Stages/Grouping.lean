import Kitaev.Stages.PackingTerms
import Kitaev.Stages.HalfLight
import Kitaev.Stages.FineTail

/-!
# Locality for the seventeen-term sum

Estimate each translated term at its own distance from the midpoint.
The finite sum of exponential weights is considerably smaller than
the estimate obtained from the two outermost terms.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open Finset

variable {N : ℕ} [NeZero N] {s : ℝ}

def reach (u : ℝ) := 15 + ⌈39/10 * |u|⌉₊

theorem reach_hi (u : ℝ) : (reach u:ℝ) ≤ 16 + 39/10 * |u| := by
  unfold reach
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 39/10 * |u|)]

def distance (i : ℕ) := ((i:ℤ)-8).natAbs

theorem mass_moment :
    ∑ i ∈ range 17, HardCore.profile i * (9/5:ℝ)^distance i = 1028107612/390625 := by
  norm_num [sum_range_succ,distance,HardCore.profile]

theorem mass_nn (i : ℕ) (h : i ∈ range 17) : 0 ≤ HardCore.profile i := by
  rw [Finset.mem_range] at h
  interval_cases i <;> norm_num [HardCore.profile]

def centerTerm (N : ℕ) [NeZero N] := (shift N).t (-1) (residual N)

theorem centerTerm_off : Off 0 1 (centerTerm N) := by
  rw [centerTerm,residual_term,term]
  have e : Within (-1) 2 (Z N (-1)*X N (-1+1)) :=
    ((z_here _).mono le_rfl (by omega)).mul ((x_here _).mono (by omega) (by omega))
  exact (e.real _).off (by omega) (by omega)

theorem centerTerm_size : ‖centerTerm N‖ ≤ 1/2 := by
  rw [centerTerm,residual_term,term,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num)]
  apply mul_le_of_le_one_right (by norm_num)
  exact (norm_mul_le ..).trans (mul_le_one₀ (z_unit _) (norm_nonneg _) (x_unit _))

theorem res_shift (i : ℕ) (u : ℝ) :
    evolve (H N s) u ((shift N).t (i-9) (residual N)) =
    (shift N).t (i-8) (evolve (H N s) u (centerTerm N)) := by
  rw [evolve_map,H,Shift.t_S,centerTerm,Shift.add,show (i:ℤ)-8+(-1)=i-9 by omega]

theorem each_tail (hn : 18 < N) (hs : s ∈ Set.Icc 0 (1/640)) (u : ℝ) (k i : ℕ)
    (hi : i ∈ range 17) :
    tail (reach u + 7*k) (evolve (H N s) u ((shift N).t (i-9) (residual N))) ≤
      (9/5)^distance i * (21/16/(9/5)^16*(1/60:ℝ)^k) := by
  let r := reach u + 7*k
  let n := r-distance i
  have h : distance i ≤ 8 := by unfold distance;rw [Finset.mem_range] at hi;omega
  have hr : 15 ≤ r := by unfold r reach;omega
  obtain ⟨y,hy,dy⟩ := closest n (evolve (H N s) u (centerTerm N))
  have g : Off 0 r ((shift N).t (i-8) y) := by
    have v : rd N ((i:ℤ)-8) ≤ distance i := rd_le (Int.ModEq.refl _)
    exact interior (hy.shift _) (by unfold n;omega)
  rw [res_shift]
  apply (tail_le g).trans
  rw [← map_sub,Shift.norm_t,dy]
  have a := Half.inner_light (w:=0) (m:=n) (show 4 < N by omega) hs
    centerTerm_off centerTerm_size (by unfold n;omega) u
  rw [zero_add] at a
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (9/5)^(n+1))
  apply a.trans
  have z : (9/5:ℝ)^distance i*(9/5)^(n+1) =
      (9/5)^16*(9/5)^⌈39/10*|u|⌉₊*((9/5)^7)^k := by
    rw [← pow_add,← pow_mul,← pow_add,← pow_add]
    congr 1
    unfold n r reach;omega
  have b : 1 ≤ (1/60:ℝ)^k*((9/5)^7)^k := by
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have w := (Half.front_exp u).trans
    (le_mul_of_one_le_right (by positivity) b)
  rw [mul_right_comm _ _ ((9/5:ℝ)^(n+1)),z]
  linarith only [w]

theorem group_tail (hn : 18 < N) (hs : s ∈ Set.Icc 0 (1/640)) (u : ℝ) (k : ℕ) :
    tail (reach u + 7*k) (evolve (H N s) u (group N)) ≤
      1/1125*(1/60:ℝ)^k := by
  let x (i : ℕ) := (shift N).t (i-9) (residual N)
  let F (y : Register N) := evolve (H N s) u y
  have e : F (group N) = (1/324:ℝ) • ∑ i ∈ range 17, HardCore.profile i • F (x i) := by
    simp only [F,group,evolve,adj,x,mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul]
  rw [show evolve (H N s) u (group N) = _ from e,tail_smul (by norm_num)]
  let z := (insideSpace N (reach u + 7*k)).mkQL
  have b (i : ℕ) (hi : i ∈ range 17) : ‖z (HardCore.profile i • F (x i))‖ ≤
      HardCore.profile i * (9/5:ℝ)^distance i * (21/16/(9/5)^16*(1/60)^k) := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mass_nn i hi),mul_assoc]
    exact mul_le_mul_of_nonneg_left (each_tail hn hs u k i hi) (mass_nn i hi)
  unfold tail
  rw [map_sum]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum b)) (by norm_num : (0:ℝ) ≤ 1/324)).trans
  rw [← Finset.sum_mul,mass_moment]
  linarith [show 0 ≤ (1/60:ℝ)^k by positivity]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {c : ℕ → ℝ} {D : ℝ}

theorem group_test (p : Probe L D c) (g : Fine.Gentle c) (hN : 18 < N)
    (hs : s ∈ Set.Icc 0 (1/640)) (u : ℝ) :
    ‖L (evolve (H N s) u (group N))‖ ≤ 5123/5000*D*c (reach u) := by
  apply (Fine.localize (v:=203/800) (n:=reach u) (ε:=1/1125) p g (by norm_num) (by unfold reach;omega)
    (evolve_sa (group_sa (by omega)) _ _)
    (evolve_comm (Hself (by omega) _) (PiH (by omega) _) group_even _)
    _ (group_tail hN hs u)).trans_eq
  · ring
  · rw [evolve_norm (Hself (by omega) _)]
    exact group_norm hN

end
end Theory.KitaevStrict.JW.Stages
