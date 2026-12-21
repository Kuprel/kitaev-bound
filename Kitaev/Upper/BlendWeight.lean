import Kitaev.Upper.FilterMap
import Kitaev.Upper.LocalSquare
import Kitaev.Upper.Leakage

/-!
# Locality of the transported, filtered square

Translate the square by half its length. Every input is then within
12000 sites of the origin. The physical dynamics inside the frequency
filter and the transport have separate localization estimates.
-/

open Matrix Filter Set MeasureTheory Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW
open Band Real
set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {s q : ℝ} {m : ℕ} {x : Register N}

def spanAt (q : ℝ) := ⌊21000*q⌋₊

theorem span_exp (hq : 1 ≤ q) {t : ℝ} (ht : |t| ≤ 10*q) :
    512*6*exp (18/5*|timeScale*t|) ≤
      1/10^15 / q^16 * 2^(spanAt q+1) := by
  have hp : 0 < q := one_pos.trans_le hq
  have f : 21000*q ≤ (spanAt q:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h : (512*6*10^15:ℝ) ≤ exp 60 := by
    rw [show (60:ℝ)=↑(60:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 60)
    norm_num
  have b : q^16 ≤ exp (↑(16:ℕ)*(q-1)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hp.le (by linarith [add_one_le_exp (q-1)]) _
  have a : 18/5*|timeScale*t| + 60 + ↑(16:ℕ)*(q-1) ≤
      ↑(spanAt q+1:ℕ)*log 2 := by
    rw [abs_mul,abs_of_pos timeScale_pos]
    push_cast
    unfold timeScale
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (by positivity : 0 ≤ (spanAt q:ℝ)+1)]
  have u := exp_le_exp.mpr a
  rw [exp_add,exp_add,exp_nat_mul (log 2),exp_log (by norm_num : (0:ℝ) < 2)] at u
  have z := (mul_le_mul (mul_le_mul_of_nonneg_left h (exp_pos (18/5*|timeScale*t|)).le)
    b (by positivity) (by positivity)).trans u
  generalize exp (18/5*|timeScale*t|) = w at z ⊢
  field_simp
  linarith

theorem low_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) :
    tail (spanAt q) (low (H N s) x) ≤ 1/10^14/q^16 := by
  have hp : 0 < q := one_pos.trans_le hq
  have hm : 6 ≤ spanAt q := Nat.le_floor (by push_cast; linarith)
  let a := 1/10^15/q^16
  let T := Ioc (-(10*q)) (10*q)
  have hT : MeasurableSet T := measurableSet_Ioc
  have h (t : ℝ) : tail (spanAt q) (f t • evolve (H N s) (timeScale*t) x) ≤
      f t*a + Tᶜ.indicator (fun u => f u*6) t := by
    have hn := f_nn t
    rw [tail_smul hn]
    by_cases ht : t ∈ T
    · rw [indicator_of_notMem (notMem_compl_iff.mpr ht),add_zero]
      apply mul_le_mul_of_nonneg_left _ hn
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(spanAt q+1))
      exact (physical_light hN (narrow hs) hx nx hm _).trans
        (span_exp hq (abs_le.mpr ⟨ht.1.le,ht.2⟩))
    rw [indicator_of_mem (mem_compl ht)]
    apply le_add_of_nonneg_of_le (mul_nonneg hn (by unfold a; positivity))
    apply mul_le_mul_of_nonneg_left _ hn
    apply (tail_norm ..).trans
    rwa [evolve_norm (Hself hN _)]
  have g := (f_int.mul_const a).add ((f_int.mul_const 6).indicator hT.compl)
  apply (tail_int _ (low_int (Hself hN _) x) g h).trans
  simp only [Pi.add_apply]
  rw [integral_add (f_int.mul_const a) ((f_int.mul_const 6).indicator hT.compl),
    integral_indicator hT.compl,integral_mul_const,integral_mul_const,f_total,one_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (outer_filter (show 0 < 10*q by positivity)) (by norm_num : (0:ℝ) ≤ 6))).trans
  unfold a
  field_simp
  linarith [one_le_pow₀ hq (n:=3)]

theorem moved_low (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hm : (m:ℝ) = 140000*q^2) (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6)
    {j : ℤ} (hj : j.natAbs ≤ 12000) :
    tail (m-1) (adj (U N s) ((shift N).t j (low (H N s) x))) ≤ 1/10^10/q^16 := by
  have hp : 0 < q := one_pos.trans_le hq
  obtain ⟨y,hy,dy⟩ := closest (spanAt q) (low (H N s) x)
  have hy' : Off 0 (spanAt q+12000) ((shift N).t j y) :=
    interior (hy.shift j) (by have := (rd_abs N j).trans hj;omega)
  have hyb : (↑(spanAt q+12000:ℕ):ℝ) ≤ 33000*q := by
    push_cast
    linarith [show (spanAt q:ℝ) ≤ 21000*q from Nat.floor_le (by positivity)]
  have a := dy.le.trans (low_tail hN hs hq hx nx)
  have b : ‖(shift N).t j y‖ ≤ 7 := by
    rw [Shift.norm_t]
    have l := (low_norm (Hself hN s) x).trans nx
    have z : (1:ℝ)/10^14/q^16 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [one_le_pow₀ hq (n:=16)])
    rw [norm_sub_rev] at a
    exact (norm_le_norm_sub_add y _).trans ((add_le_add (a.trans z) l).trans (by norm_num))
  have z := tail_compare (m-1) (adj (U N s) ((shift N).t j (low (H N s) x)))
    (adj (U N s) ((shift N).t j y))
  rw [← adj_sub,adj_norm ((path hN).unit _),← map_sub,Shift.norm_t] at z
  apply (sub_le_iff_le_add.mp (z.trans a)).trans
  apply (add_le_add le_rfl (moved_tail hN hs hq hm hyb hy' b)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def extent : ℕ := 24000
theorem extent_big : 2 ≤ extent := by decide

namespace Taper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Register N →ₗ[ℝ] E} {d : ℝ} {v : ℝ}

variable {L : ℕ}

theorem blend_bound (hx : ∀ i : ℕ, i < L → ‖F ((shift N).t i x)‖ ≤ d)
    {c : ℕ → ℝ} (p : ∀ i < L, 0 ≤ c i) :
    ‖F (blend L c x)‖ ≤ (∑ i ∈ Finset.range L, c i)*d := by
  rw [blend,map_sum,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i hi => ?_
  have a := Finset.mem_range.mp hi
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p i a)]
  exact mul_le_mul_of_nonneg_left (hx i a) (p i a)

theorem local_bound (hL : 2 ≤ L) (hN : 2 < N) (hv : v ∈ Icc 0 (1/96)) (hd : 0 ≤ d)
    (e : ∀ y : Register N, Off 0 2 y → ‖y‖ ≤ 6 → ∀ i : ℕ, i < L →
      ‖F ((shift N).t i y)‖ ≤ d) :
    ‖F (localH N v L)‖ ≤ 2*d := by
  obtain ⟨p,q,w⟩ := bounds hL
  have u := e _ (unit_off (by omega) v) ((unit_norm hv).trans (by norm_num))
  have a := blend_bound u (c:=diagWt L) (fun i _ => sq_nonneg _)
  have b := blend_bound (e _ (cross_off (by omega) v) (cross_norm hv))
    (c:=pairWt L) (fun i hi => mul_nonneg (nn (by omega)) (nn (by omega)))
  have l := u 0 (by omega)
  rw [Nat.cast_zero,Shift.t0] at l
  rw [localH,testSq,map_smul,map_sub,map_add,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add a b)) le_rfl)) (by positivity)).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q)]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr q))) (by positivity)).trans
  change (2*Bsum L)⁻¹ * (A L*d+Bsum L*d+(A L-Bsum L)*d) ≤ _
  have h : (2:ℝ) ≤ L := by exact_mod_cast hL
  have k : 5/(((L:ℝ)+1)^2-4) ≤ 1 := (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
  have r := mul_le_mul_of_nonneg_right k p.le
  rw [← w,one_mul] at r
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right r hd]

theorem moved_square (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hm : (m:ℝ) = 140000*q^2) (hv : v ∈ Icc 0 (1/96)) :
    tail (m-1) (adj (U N s) (low (H N s) ((shift N).t (-12000) (localH N v extent)))) ≤
      2*(1/10^10/q^16) := by
  let F := (insideSpace N (m-1)).mkQL.toLinearMap.comp
    ((autoL (innerAut ((path hN).unit s))).toLinearMap.comp
      ((lowL (Hself hN s)).comp (autoL ((shift N).t (-12000))).toLinearMap))
  have fe (y : Register N) : ‖F y‖ =
      tail (m-1) (adj (U N s) (low (H N s) ((shift N).t (-12000) y))) := by
    rw [← innerAut_apply ((path hN).unit s)]
    rfl
  rw [← fe]
  have hp := one_pos.trans_le hq
  apply local_bound extent_big hN hv (by positivity)
  intro y hy ny i hi
  rw [fe,Shift.add,low_single hN]
  exact moved_low hN hs hq hm hy ny (by unfold extent at hi;omega)

end Taper
end
end Theory.KitaevStrict.JW
