import Kitaev.Upper.Centered
import Kitaev.Upper.Front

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

/-! ### Spatial tails at the reduced norm -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

theorem short_wave (k : ℕ) {t : ℝ} (ht : 25/4*t ≤ k) :
    Real.exp (41/10*t) * (k:ℝ)^16 ≤ (1024:ℝ)^16 / 256 * 2^k := by
  let a := (k:ℝ)/32
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have h : a^16 ≤ Real.exp a * (16:ℕ).factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (16:ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp a a0 16)
  have u : Real.exp (69/100) ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])
  have m : Real.exp (41/10*t)*Real.exp a ≤ 2^k := by
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show 41/10*t+a ≤ (k:ℝ)*(69/100) by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k])).trans
    rw [Real.exp_nat_mul]
    gcongr
  calc
    _ = Real.exp (41/10*t) * (32^16*a^16) := by unfold a;ring
    _ ≤ Real.exp (41/10*t) * (32^16*(Real.exp a * (16:ℕ).factorial)) := by gcongr
    _ = (32^16*(↑(16:ℕ).factorial:ℝ)) * (Real.exp (41/10*t)*Real.exp a) := by ring
    _ ≤ _ := by gcongr;norm_num [Nat.factorial]

theorem sharp_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) {b : ℝ} (hb : ‖x‖ ≤ b)
    {t r : ℝ} (ht : |t| ≤ r) (hr : timeScale ≤ r) :
    tail m (evolve (H N s) t x) * ((m:ℝ)+1)^16 ≤ b*(25/4*r)^16 := by
  have p := (norm_nonneg x).trans hb
  have v : 1024 ≤ 25/4*r := by unfold timeScale at hr;linarith
  by_cases a : (m:ℝ)+1 ≤ 25/4*r
  · have n := tail_norm m (evolve (H N s) t x)
    rw [evolve_norm (Hself hN _)] at n
    exact mul_le_mul (n.trans hb) (pow_le_pow_left₀ (by positivity) a _) (by positivity) p
  have hm : 6 ≤ m := by
    have z : (6:ℝ) ≤ m := by linarith
    exact_mod_cast z
  have w := physical_light hN hs hx hb hm t
  rw [mul_comm (256:ℝ) b] at w
  have z := short_wave (m+1) (t:=|t|) (by push_cast;linarith)
  rw [Nat.cast_succ] at z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right w (by positivity)).trans
  rw [mul_assoc, mul_assoc b _ ((2:ℝ)^_),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) v 16)
    (show 0 ≤ (2:ℝ)^(m+1) by positivity)
  linarith

theorem evolution_bound (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) {b : ℝ} (hb : ‖x‖ ≤ b)
    {u t : ℝ} (ht : |u| ≤ timeScale*|t|) :
    tail m (evolve (H N s) u x) ≤
      (b*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * (max 1 |t|)^16 := by
  have v := timeScale_pos
  have k := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) |t|) v.le
  have l := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) |t|) v.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (sharp_tail hN hs m hx hb (ht.trans k) (by rw [mul_one] at l; exact l)).trans_eq
  rw [mul_assoc b, ← mul_pow, mul_assoc]

theorem residual_window (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) (t : ℝ) :
    tail m (window (H N s) (residual N) t) ≤
      (1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * timeScale * (max 1 |t|)^17 := by
  apply (tail_interval m (evol_int _ _ 0 (timeScale*t)) (fun u hu =>
    evolution_bound hN hs m residual_off (residual_norm hN) (interval_length hu))).trans
  rw [sub_zero, abs_mul, abs_of_pos timeScale_pos]
  have := timeScale_pos
  calc
    _ ≤ _ * (timeScale * max 1 |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) this.le)
          (by positivity)
    _ = _ := by ring

def reach : ℕ := 10800
theorem reach_pos : 0 < reach := by decide

theorem residual_length (m : ℕ) :
    (1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/1000:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem reduced_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (reduced N s) ≤ (timeScale/1000) * ((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • window (H N s) (residual N) t) ≤ a*timeScale*moment t := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (residual_window hN hs m t) (f_nn t)).trans_eq
      (by unfold a moment;ring)
  have l : 0 ≤ s := hs.1
  rw [reduced,tail_smul (by positivity)]
  apply (mul_le_of_le_one_left (tail_nn ..) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (tail_int m (drive_int (Hself hN s) (residual N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (residual_length m) v.le).trans_eq (by ring)

theorem low_length (m : ℕ) :
    (3/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/100:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem low_sharp (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (low (H N s) (V N)) ≤ (1/100:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 3/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) (V N)) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := evolution_bound hN hs m offV nV (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans (low_length m)

end JW

end
end Theory.KitaevStrict
