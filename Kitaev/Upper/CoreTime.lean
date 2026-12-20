import Kitaev.Upper.Excess
import Kitaev.Upper.LocalFlow

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {m : ℕ}

/-! ### Two shorter radii for the spectral-flow generator -/

theorem early (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {t : ℝ} (ht : 25/4*|t| ≤ m) :
    tail m (evolve (H N s) t (residual N)) ≤ 1/20000 := by
  have v := physical_light hN hs residual_off (residual_norm hN) (by omega : 6 ≤ m) t
  let n := m+1-24
  have e : Real.exp (41/10 * |t|) ≤ (2:ℝ)^n := by
    have a : (3200:ℝ) ≤ m := by exact_mod_cast hm
    have b : (n:ℝ)+24 = m+1 := by exact_mod_cast (by dsimp [n];omega : n+24=m+1)
    have c : Real.exp (69/100) ≤ 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])
    apply (Real.exp_le_exp.mpr (show 41/10*|t| ≤ (n:ℝ)*(69/100) by linarith)).trans
    rw [Real.exp_nat_mul]
    gcongr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  apply v.trans
  rw [show m+1=n+24 by dsimp [n];omega,pow_add]
  linarith [Real.exp_pos (41/10 * |t|)]

theorem pick_time {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ∃ u : ℝ, |u| ≤ a ∧ |u| ≤ |t| ∧ |t-u| = remain a t := by
  rcases le_total |t| a with v|v
  · exact ⟨t,v,le_rfl,by rw [remain,max_eq_left (sub_nonpos.mpr v),sub_self,abs_zero]⟩
  rw [remain,max_eq_right (sub_nonneg.mpr v)]
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at v ⊢
    exact ⟨a,(abs_of_nonneg ha).le,by rwa [abs_of_nonneg ha],abs_of_nonneg (sub_nonneg.mpr v)⟩
  rw [abs_of_nonpos p] at v ⊢
  refine ⟨-a,by rw [abs_neg,abs_of_nonneg ha],by rwa [abs_neg,abs_of_nonneg ha],?_⟩
  rw [abs_of_nonpos (by linarith : t- -a ≤ 0)]
  ring

def allowance (a t : ℝ) := 1/20000*|t| + 1/2*remain a t

theorem window_split (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {a : ℝ} (ha : 0 ≤ a) (h : 25/4*(timeScale*a) ≤ m) (t : ℝ) :
    tail m (window (H N s) (residual N) t) ≤ timeScale * allowance a t := by
  obtain ⟨u,p,q,r⟩ := pick_time ha t
  have j := tail_interval m (evol_int (H N s) (residual N) 0 (timeScale*u)) (C:=1/20000)
    (fun v hv => early hN hs hm (by
      apply le_trans _ h
      have := timeScale_pos
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (interval_length hv).trans (mul_le_mul_of_nonneg_left p this.le)))
  have k := tail_interval m (evol_int (H N s) (residual N) (timeScale*u) (timeScale*t))
    (C:=1/2) (fun v _ => by
      apply (tail_norm ..).trans
      rw [evolve_norm (Hself hN _)]
      exact residual_norm hN)
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos] at j
  rw [← mul_sub,abs_mul,abs_of_pos timeScale_pos,r] at k
  rw [window,← intervalIntegral.integral_add_adjacent_intervals
    (evol_int _ _ 0 (timeScale*u)) (evol_int _ _ _ _)]
  have b (x z : Register N) : tail m (x+z) ≤ tail m x + tail m z := by
    rw [tail,map_add]
    exact norm_add_le ..
  apply (b ..).trans
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left q timeScale_pos.le]

theorem first_int : Integrable (fun t : ℝ => f t * |t|) volume := by
  apply moment_int.mono' (f_cont.mul continuous_id.abs).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change ‖f t * |t|‖ ≤ moment t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (abs_nonneg _))]
    exact moment_one t

theorem beyond (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (h : 25/4*(timeScale*a) ≤ m)
    (hcost : (∫ t, f t * remain a t) ≤ 2*b) :
    tail m (reduced N s) ≤ (1/20000+b)*timeScale := by
  have d : Integrable (fun t : ℝ => f t * remain a t) volume := by
    apply first_int.mono' (f_cont.mul (by unfold remain; fun_prop : Continuous (remain a))).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    change ‖f t * remain a t‖ ≤ f t * |t|
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (remain_nn _ _))]
    exact mul_le_mul_of_nonneg_left (remain_le ha t) (f_nn _)
  let g (t : ℝ) := 1/20000*(f t*|t|)+1/2*(f t * remain a t)
  have i : Integrable g volume := (first_int.const_mul _).add (d.const_mul _)
  have q (t : ℝ) : tail m (f t • window (H N s) (residual N) t) ≤ g t * timeScale := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (window_split hN hs hm ha h t) (f_nn t)).trans_eq
      (by unfold allowance g;ring)
  have z : 0 ≤ s := hs.1
  rw [reduced,tail_smul (by positivity)]
  apply (mul_le_of_le_one_left (tail_nn ..) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (tail_int m (drive_int (Hself hN s) (residual N)) (i.mul_const _) q).trans
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ timeScale_pos.le
  unfold g
  rw [integral_add (first_int.const_mul _) (d.const_mul _),integral_const_mul,integral_const_mul]
  linarith [avg_first]

theorem core_norm (hN : 2 < N) (hs : 0 ≤ s) : ‖reduced N s‖ ≤ 206/1000*timeScale := by
  have a (t : ℝ) :
      ‖f t • window (H N s) (residual N) t‖ ≤ 1/2*timeScale*(f t * |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm (Hself hN _) (residual N) t) (f_nn _)).trans
    have := timeScale_pos
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (residual_norm hN) (by positivity : 0 ≤ timeScale*|t|)) (f_nn _)).trans_eq
    ring
  rw [reduced,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (norm_integral_le_of_norm_le (first_int.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left avg_first timeScale_pos.le]

theorem core_half (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    tail 3200 (reduced N s) ≤ 32/1000*timeScale := by
  apply (beyond hN hs le_rfl (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num [timeScale]) excess_half).trans
  norm_num [timeScale]

theorem core_one (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    tail 6400 (reduced N s) ≤ 1/1000*timeScale := by
  apply (beyond hN hs (by norm_num : 3200 ≤ 6400) zero_le_one
    (by norm_num [timeScale]) excess_one).trans
  norm_num [timeScale]

end JW

end
end Theory.KitaevStrict

