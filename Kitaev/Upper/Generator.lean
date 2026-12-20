import Kitaev.Upper.Spectral

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Volume-independent bounds on the generator of transport -/

set_option exponentiation.threshold 2048
namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {i : ℤ} {g : Register N}

def density (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (V N)
def generator (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (totalV N)

theorem generator_sum (hN : 2 < N) (s : ℝ) :
    generator N s = (shift N).S (density N s) :=
  (drive_translate _ (Hself hN s) (fun _ => Shift.t_S ..) _).symm

theorem generator_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (generator N s) :=
  drive_sa (Hself hN _) vself

theorem generator_cont (hN : 2 < N) : Continuous (generator N) :=
  drive_cont continuous_H (Hself hN) _

theorem generator_t (hN : 2 < N) (s : ℝ) (j : ℤ) :
    (shift N).t j (generator N s) = generator N s := by rw [generator_sum hN, Shift.t_S]

theorem density_even (hN : 2 < N) (s : ℝ) : EvenOp (density N s) :=
  drive_comm (Hself hN _) (PiH hN s) PiV

theorem generator_even (hN : 2 < N) (s : ℝ) : EvenOp (generator N s) := by
  rw [generator_sum hN, Shift.S]
  apply Commute.sum_right
  exact fun j _ => (density_even hN s).shift j

theorem interval_length {u t : ℝ} (hu : u ∈ Ι 0 (timeScale*t)) : |u| ≤ timeScale * |t| := by
  rw [← abs_of_pos timeScale_pos,← abs_mul]
  rcases mem_uIoc.mp hu with h|h
  · rw [abs_of_pos h.1,abs_of_pos (h.1.trans_le h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2,abs_of_neg (h.1.trans_le h.2)]
    linarith

instance inside_closed (N : ℕ) [NeZero N] (m : ℕ) :
    IsClosed (insideSpace N m : Set (Register N)) :=
  (insideSpace N m).closed_of_finiteDimensional

theorem tail_int (m : ℕ) {y : ℝ → Register N} (h : Integrable y volume)
    {g : ℝ → ℝ} (a : Integrable g volume) (k : ∀ t, tail m (y t) ≤ g t) :
    tail m (∫ t, y t) ≤ ∫ t, g t := by
  rw [tail, ← (insideSpace N m).mkQL.integral_comp_comm h]
  exact norm_integral_le_of_norm_le a (ae_of_all _ k)

theorem tail_interval (m : ℕ) {y : ℝ → Register N} {a b C : ℝ}
    (h : IntervalIntegrable y volume a b) (k : ∀ t ∈ Ι a b, tail m (y t) ≤ C) :
    tail m (∫ t in a..b, y t) ≤ C*|b-a| := by
  rw [tail, ← (insideSpace N m).mkQL.intervalIntegral_comp_comm h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const k

theorem tail_smul {x : Register N} {b : ℝ} (h : 0 ≤ b) (m : ℕ) :
    tail m (b • x) = b * tail m x := by
  rw [tail, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h, tail]

theorem wave_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {u t : ℝ} (ht : |u| ≤ timeScale*|t|) :
    tail m (evolve (H N s) u (V N)) ≤
      (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * (max 1 |t|)^16 := by
  have v := timeScale_pos
  have k := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) |t|) v.le
  have l := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) |t|) v.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (physical_tail hN hs m (ht.trans k) (by
    rw [mul_one] at l;exact (by norm_num [timeScale] : 8 ≤ timeScale).trans l)).trans_eq
  rw [mul_assoc (10:ℝ), ← mul_pow, mul_assoc]

theorem window_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) (t : ℝ) :
    tail m (window (H N s) (V N) t) ≤
      (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * timeScale * (max 1 |t|)^17 := by
  apply (tail_interval m (evol_int _ _ 0 (timeScale*t)) (fun u hu =>
    wave_tail hN hs m (interval_length hu))).trans
  rw [sub_zero, abs_mul, abs_of_pos timeScale_pos]
  have := timeScale_pos
  calc
    _ ≤ _ * (timeScale * max 1 |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) this.le)
          (by positivity)
    _ = _ := by ring

/-- One spatial length for the filtered interaction. -/
def span : ℕ := 2^17
theorem span_pos : 0 < span := by unfold span;positivity

theorem length_scale (m : ℕ) :
    (10*(32*timeScale)^16 / ((m:ℝ)+1)^16) * 64 ≤
      (1/100:ℝ)*((span:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [span,timeScale]) (by positivity)

theorem density_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (density N s) ≤ (timeScale/100) * ((span:ℝ)/((m:ℝ)+1))^16 := by
  let a := 10*(32*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • window (H N s) (V N) t) ≤ a*timeScale*moment t := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (window_tail hN hs m t) (f_nn t)).trans_eq
      (by unfold a moment;ring)
  apply (tail_int m (drive_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (length_scale m) v.le).trans_eq (by ring)

theorem low_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (low (H N s) (V N)) ≤ (1/100:ℝ)*((span:ℝ)/((m:ℝ)+1))^16 := by
  let a := 10*(32*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) (V N)) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := wave_tail hN hs m (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans (length_scale m)

theorem density_norm (hN : 2 < N) (s : ℝ) : ‖density N s‖ ≤ 9/2*timeScale := by
  apply (drive_tight (Hself hN _) _).trans
  linarith [mul_le_mul_of_nonneg_right (nV (N:=N)) timeScale_pos.le,timeScale_pos]

end JW

end
end Theory.KitaevStrict
