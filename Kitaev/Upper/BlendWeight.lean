import Kitaev.Upper.FilterMap
import Kitaev.Upper.LocalSquare
import Kitaev.Upper.Shells

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


/-! ### Weighted bounds for translates and their sums -/

namespace Weight.Has
variable {W : Weight} {x y : Register N} {D E : ℝ}

theorem plus (a : W.Has x D) (b : W.Has y E) : W.Has (x+y) (D+E) := by
  refine ⟨(norm_add_le ..).trans (add_le_add a.1 b.1),fun m => ?_⟩
  have h : tail m (x+y) ≤ tail m x + tail m y := by
    simp only [tail,map_add]
    exact norm_add_le ..
  apply (mul_le_mul_of_nonneg_right h (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add (a.2 _) (b.2 _)

theorem minus (a : W.Has x D) (b : W.Has y E) : W.Has (x-y) (D+E) := by
  refine ⟨norm_sub_le_of_le a.1 b.1,fun m => ?_⟩
  have h : tail m (x-y) ≤ tail m x + tail m y := by
    simp only [tail,map_sub]
    exact norm_sub_le ..
  apply (mul_le_mul_of_nonneg_right h (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add (a.2 _) (b.2 _)

theorem scale_by (a : W.Has x D) {c : ℝ} (h : 0 ≤ c) : W.Has (c • x) (c*D) := by
  refine ⟨?_,fun m => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left a.1 h
  rw [tail_smul h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.2 _) h

theorem sum_to {f : ℕ → Register N} {c : ℕ → ℝ} {L : ℕ}
    (a : ∀ i < L, W.Has (f i) (c i)) :
    W.Has (∑ i ∈ Finset.range L, f i) (∑ i ∈ Finset.range L, c i) := by
  induction L with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact ⟨by simp, fun m => by simp [tail]⟩
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (ih (fun i h => a i (by omega))).plus (a n (by omega))

theorem moved_center (a : W.Has x D) {j : ℤ} {n : ℕ} (v : rd N j ≤ n) :
    W.Has ((JW.shift N).t j x) (D*W.w n) := by
  have b := (norm_nonneg _).trans a.1
  have p : ‖(JW.shift N).t j x‖ ≤ D := by rw [Shift.norm_t];exact a.1
  refine ⟨p.trans (le_mul_of_one_le_right b (W.lo _)),fun m => ?_⟩
  by_cases hm : m < n
  · exact mul_le_mul ((tail_norm ..).trans p) (W.mono hm) (W.pos _).le b
  obtain ⟨y,h,e⟩ := closest (m-n) x
  have f : Off 0 m ((JW.shift N).t j y) := interior (h.shift j) (by omega)
  have t : tail m ((JW.shift N).t j x) ≤ tail (m-n) x := by
    apply (tail_le f).trans_eq
    rw [← map_sub,Shift.norm_t,e]
  have k : W.w (m+1) ≤ W.w (m-n+1)*W.w n := by
    apply le_trans _ (W.mul _ _)
    exact W.mono (by omega)
  exact (mul_le_mul t k (W.pos _).le (tail_nn ..)).trans (by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (a.2 _) (W.pos _).le)

end Weight.Has

open Band

theorem low6_length (m : ℕ) :
    (6*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/10:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem low6_sharp (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) :
    tail m (low (H N s) x) ≤ (1/10:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 6*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) x) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := evolution_bound hN hs m hx nx (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) x)
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans (low6_length m)


theorem low6_weight (hN : 2 < N) {s : ℝ} (hs : s ∈ Icc 0 (1/96))
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) :
    weight.Has (low (H N s) x) 16 := by
  have h := (low_norm (Hself hN s) x).trans nx
  refine ⟨h.trans (by norm_num),fun m => ?_⟩
  have sp := reach_pos
  rcases le_total (m+1) reach with k|k
  · have e := weight_le (n:=1) (m:=m+1) (by omega) (by simpa)
    exact (mul_le_mul ((tail_norm ..).trans h) e (weight.pos _).le (by norm_num)).trans
      (by norm_num)
  let z := (↑m+1:ℝ)/(reach:ℝ)
  have zp : 1 ≤ z := by
    rw [show z=(↑m+1:ℝ)/(reach:ℝ) from rfl,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast k
  have wf : weight.w (m+1) ≤ (53/52*z)^14 := by
    have := scale_pos
    change (1+(↑(m+1:ℕ):ℝ)/scale)^14 ≤ _
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_succ,scale,show ((m:ℝ)+1)/(52*(reach:ℝ))=z/52 by dsimp [z];ring]
    linarith
  have u := low6_sharp hN hs m hx nx
  rw [show (reach:ℝ)/((m:ℝ)+1)=z⁻¹ by unfold z;rw [inv_div] ] at u
  apply (mul_le_mul u wf (weight.pos _).le ((tail_nn ..).trans u)).trans
  rw [mul_pow,inv_pow,← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_right₀ zp (by decide : 14 ≤ 16),show 0 ≤ z^14 by positivity]


namespace Taper
variable {L : ℕ}

theorem weight_blend (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) {c : ℕ → ℝ}
    (p : ∀ i < L, 0 ≤ c i) :
    weight.Has (lowL (Hself hN s) (blend L c x)) ((∑ i ∈ Finset.range L, c i)*(16*weight.w L)) := by
  rw [blend,map_sum,Finset.sum_mul]
  apply Weight.Has.sum_to
  intro i hi
  rw [map_smul]
  apply Weight.Has.scale_by _ (p i hi)
  change weight.Has (low (H N s) ((shift N).t i x)) _
  rw [low_single hN]
  exact (low6_weight hN hs hx nx).moved_center ((rd_abs ..).trans (by omega))

theorem weight_local (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    (hL : 2 ≤ L) {v : ℝ} (hv : v ∈ Icc 0 (1/96)) :
    weight.Has (low (H N s) (localH N v L)) (48*weight.w L) := by
  obtain ⟨p,q,e⟩ := bounds hL
  have u := unit_off (show 1 < N by omega) (N:=N) v
  have n : ‖unitSq N v‖ ≤ 6 := (unit_norm hv).trans (by norm_num)
  have a := weight_blend hN hs u n (c:=diagWt L) (L:=L) (fun i _ => sq_nonneg _)
  have b := weight_blend hN hs (cross_off (by omega) v) (cross_norm hv)
    (c:=pairWt L) (L:=L) (fun i hi => mul_nonneg (nn (by omega)) (nn (by omega)))
  have d := (low6_weight hN hs u n).mono
    (show (16:ℝ) ≤ 16*weight.w L from le_mul_of_one_le_right (by norm_num) (weight.lo _))
  change weight.Has (lowL (Hself hN s) _) _
  rw [localH,testSq,map_smul,map_sub,map_add,map_smul]
  apply (((a.plus b).minus (d.scale_by (sub_nonneg.mpr q))).scale_by
    (by positivity : 0 ≤ (2*Bsum L)⁻¹)).mono
  change (2*Bsum L)⁻¹ * (A L * (16*weight.w L) + Bsum L * (16*weight.w L)
    + (A L-Bsum L)*(16*weight.w L)) ≤ _
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have m : 5/(((L:ℝ)+1)^2-4) ≤ 1 := (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
  have r := mul_le_mul_of_nonneg_right m p.le
  rw [← e,one_mul] at r
  have k := mul_le_mul_of_nonneg_right (show A L ≤ 2*Bsum L by linarith) (weight.pos L).le
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [mul_pos p (weight.pos L)]

end Taper
end JW

end
end Theory.KitaevStrict
