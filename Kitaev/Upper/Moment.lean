import Kitaev.Upper.Sinc

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real


/-! ### Polynomial bounds for the mixed filter -/

theorem no_drop {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x) (f0 : F 0 = 0)
    (dn : ∀ x, 0 ≤ x → 0 ≤ D x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
  have e : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).hasDerivWithinAt)
    intro t ht
    exact dn t (interior_subset ht)
  rw [← f0]
  exact e (by simp) hx hx

theorem cos_upper_four (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => 1-t^2/2+t^4/24-cos t)
    (D:=fun t => sin t-(t-t^3/6)) _ (by norm_num)
    (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (((hasDerivAt_const t (1:ℝ)).sub ((a.pow 2).div_const (2:ℝ))).add
    ((a.pow 4).div_const (24:ℝ))).sub (hasDerivAt_cos _) using 1 <;> first | rfl | norm_num;ring

theorem sin_upper_five (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => t-t^3/6+t^5/120-sin t)
    (D:=fun t => 1-t^2/2+t^4/24-cos t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_upper_four t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert ((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub (hasDerivAt_sin _) using 1 <;> first | rfl | norm_num;ring

theorem cos_lower_six (x : ℝ) (hx : 0 ≤ x) :
    1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => cos t-(1-t^2/2+t^4/24-t^6/720))
    (D:=fun t => t-t^3/6+t^5/120-sin t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (sin_upper_five t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub
    ((a.pow 2).div_const (2:ℝ))).add ((a.pow 4).div_const (24:ℝ))).sub
      ((a.pow 6).div_const (720:ℝ))) using 1 <;> first | rfl | norm_num;ring

theorem sin_lower_seven (x : ℝ) (hx : 0 ≤ x) :
    x-x^3/6+x^5/120-x^7/5040 ≤ sin x := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => sin t-(t-t^3/6+t^5/120-t^7/5040))
    (D:=fun t => cos t-(1-t^2/2+t^4/24-t^6/720)) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_lower_six t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (hasDerivAt_sin t).sub (((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub ((a.pow 7).div_const (5040:ℝ))) using 1 <;>
    first | rfl | norm_num;ring

theorem cos_upper_eight (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => 1-t^2/2+t^4/24-t^6/720+t^8/40320-cos t)
    (D:=fun t => sin t-(t-t^3/6+t^5/120-t^7/5040)) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (sin_lower_seven t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (((((hasDerivAt_const t (1:ℝ)).sub ((a.pow 2).div_const (2:ℝ))).add
    ((a.pow 4).div_const (24:ℝ))).sub ((a.pow 6).div_const (720:ℝ))).add
    ((a.pow 8).div_const (40320:ℝ))).sub (hasDerivAt_cos t) using 1 <;>
    first | rfl | norm_num;ring

theorem sin_upper_nine (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120-x^7/5040+x^9/362880 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => t-t^3/6+t^5/120-t^7/5040+t^9/362880-sin t)
    (D:=fun t => 1-t^2/2+t^4/24-t^6/720+t^8/40320-cos t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_upper_eight t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert ((((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub ((a.pow 7).div_const (5040:ℝ))).add
    ((a.pow 9).div_const (362880:ℝ))).sub (hasDerivAt_sin t) using 1 <;>
    first | rfl | norm_num;ring

def minor (x : ℝ) := 1-x^2/6+x^4/120-x^6/5040
def major (x : ℝ) := minor x + x^8/362880

theorem minor_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
    minor y ≤ minor x := by
  have a : 0 ≤ 1/6-(x^2+y^2)/120 := by
    nlinarith [pow_le_pow_left₀ hx (h.trans hy) 2,pow_le_pow_left₀ (hx.trans h) hy 2]
  have b := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h 2))
    (add_nonneg a (by positivity : 0 ≤ (x^4+x^2*y^2+y^4)/5040))
  unfold minor;linarith

theorem major_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
    major y ≤ major x := by
  have hy0 := hx.trans h
  have a : 0 ≤ 1/6-(x^2+y^2)/120-(x^6+x^4*y^2+x^2*y^4+y^6)/362880 := by
    have z : x^6+x^4*y^2+x^2*y^4+y^6 ≤ 3^6+3^4*3^2+3^2*3^4+3^6 := by
      gcongr <;> exact h.trans hy
    linarith [pow_le_pow_left₀ hx (h.trans hy) 2,pow_le_pow_left₀ hy0 hy 2]
  have b := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h 2))
    (add_nonneg a (by positivity : 0 ≤ (x^4+x^2*y^2+y^4)/5040))
  unfold major minor;linarith

theorem sinc_between {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 3) :
    0 ≤ minor x ∧ minor x ≤ sinc x ∧ |sinc x| ≤ major x := by
  refine ⟨(by norm_num [minor] : 0 ≤ minor 3).trans (minor_anti hx hy le_rfl),?_⟩
  rcases hx.eq_or_lt with e|p
  · rw [← e];norm_num [minor,major]
  rw [sinc_of_ne_zero p.ne',abs_of_nonneg
    (div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx (hy.trans pi_gt_three.le)) hx),
    le_div_iff₀ p,div_le_iff₀ p]
  unfold major minor
  constructor
  · linarith [sin_lower_seven x hx]
  · linarith [sin_upper_nine x hx]

/-! ### A lower sum for the positive half of the filter -/

def mass := ∫ t : ℝ, profile t
def grid (i : ℕ) : ℝ := i/256

theorem grid_le (i : ℕ) : grid i ≤ grid (i+1) := by unfold grid;gcongr;omega
theorem grid_diff (i : ℕ) : grid (i+1) - grid i = 1/256 := by unfold grid;push_cast;ring

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_real (f : ℕ → ℕ) (n : ℕ) :
    (tally f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,Nat.cast_add,ih,Finset.sum_range_succ]

def lowDen : ℕ := 5040*512^6
def lowNum (n : ℕ) := lowDen + 42*512^2*n^4 - (840*512^4*n^2 + n^6)

theorem lowNum_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ n/512)
    (hn : (n:ℝ)/512 ≤ 3) : (lowNum n:ℝ)/lowDen ≤ sinc x := by
  have z := sinc_between hx (h.trans hn)
  by_cases p : 840*512^4*n^2 + n^6 ≤ lowDen + 42*512^2*n^4
  · apply le_trans _ ((minor_anti hx h hn).trans z.2.1)
    rw [lowNum,Nat.cast_sub p]
    unfold minor lowDen
    push_cast
    exact le_of_eq (by ring)
  rw [lowNum,Nat.sub_eq_zero_of_le (le_of_not_ge p),Nat.cast_zero,zero_div]
  exact z.1.trans z.2.1

def lowRow (i : ℕ) := lowNum (6*(i+1))^4 * lowNum (i+1)^16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem low_sum : 2*tally lowRow 256 * 50 ≥ 33*256*lowDen^20 := by decide +kernel

theorem low_row {i : ℕ} (hi : i < 256) (x : ℝ) (hx : x ∈ Icc (grid i) (grid (i+1))) :
    (lowRow i:ℝ) / (lowDen:ℝ)^20 ≤ profile x := by
  have p : 0 ≤ x := (by unfold grid;positivity : 0 ≤ grid i).trans hx.1
  have h := hx.2
  unfold grid at h
  have t : (i:ℝ)+1 ≤ 256 := by exact_mod_cast hi
  have a := lowNum_bound (6*(i+1)) (show 0 ≤ 3*x by positivity)
    (by push_cast at *;linarith) (by push_cast;linarith)
  have b := lowNum_bound (i+1) (show 0 ≤ x/2 by positivity)
    (by push_cast at *;linarith) (by push_cast;linarith)
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) a 4)
    (pow_le_pow_left₀ (by positivity) b 16) (by positivity) (by positivity))
  unfold lowRow
  push_cast
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add]

theorem both_sides {F : ℝ → ℝ} (hc : Continuous F) (he : ∀ t, F (-t) = F t) (a : ℝ) :
    (∫ t in -a..a, F t) = 2 * ∫ t in 0..a, F t := by
  have u := intervalIntegral.integral_comp_neg (a:=0) (b:=a) F
  simp only [neg_zero,he] at u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a),← u,two_mul]

theorem profile_cont : Continuous profile := by unfold profile;fun_prop

theorem mass_lo : 33/50 ≤ mass := by
  have z : (33:ℝ)*256*(lowDen:ℝ)^20 ≤ 2*tally lowRow 256*50 := by exact_mod_cast low_sum
  have v : (∑ i ∈ Finset.range 256, (1/256:ℝ)*((lowRow i:ℝ) / (lowDen:ℝ)^20)) ≤
      ∫ t in grid 0..grid 256, profile t := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=grid)
      (fun i _ => profile_cont.intervalIntegrable _ _)]
    apply Finset.sum_le_sum
    intro i hi
    have e := intervalIntegral.integral_mono_on (μ:=volume) (grid_le i)
      (continuous_const.intervalIntegrable _ _) (profile_cont.intervalIntegrable _ _)
      (low_row (Finset.mem_range.mp hi))
    rwa [intervalIntegral.integral_const,smul_eq_mul,grid_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show grid 0=0 by norm_num [grid],
    show grid 256=1 by norm_num [grid] ] at v
  apply le_trans _ (setIntegral_le_integral profile_int (ae_of_all _ profile_nn)
    (s:=Ioc (-1:ℝ) 1))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    both_sides profile_cont profile_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_left v (by norm_num))
  rw [← mul_assoc,← mul_div_assoc,le_div_iff₀ (by unfold lowDen;positivity)]
  linarith

end Band
end
end Theory.KitaevStrict
