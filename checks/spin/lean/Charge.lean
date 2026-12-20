import Terms
import Kitaev.Check

/-! The sparse Pauli charge sums, in the computational basis. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset
open KitaevCheck (headX localQ)

variable {n i j : ℕ}

def charge (n : ℕ) (t : ℤ) (i j : ℕ) : ℤ :=
  localQ t (n+2) i j +
    (if i = j then t * KitaevCheck.phase (n+1) i + (100000-t) * KitaevCheck.phase (n+2) i else 0)

def boundary (n : ℕ) (b : Code) (i j : ℕ) : ℤ :=
  (1 + KitaevCheck.phase (n+2) i * KitaevCheck.phase (n+2) j) * val (b (i % 2^(n+1))) (j % 2^(n+1)) -
    (if i % 2 = j % 2 then 2 * val (b (i/2)) (j/2) else 0)

def extra (s : Code) (i j : ℕ) : ℤ :=
  if i % 2 = j % 2 then sg i *
    (val (s (KitaevCheck.flip (i/2))) (j/2) + val (s (i/2)) (KitaevCheck.flip (j/2))) else 0

theorem phase_eq (k i : ℕ) : KitaevCheck.phase k i = phase k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [phase, KitaevCheck.phase, ih]; rfl

theorem times_next (t : ℤ) (k i : ℕ) :
    times t (k+1) i = sg i * times t k (i/2) + if k = 0 then t else 0 := by
  cases k with
  | zero => simp [times, phase]; ring
  | succ k =>
    simp only [times, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, phase]
    ring

theorem head_eq (i j : ℕ) : headX i j = if j = flip i then 1 else 0 := by
  unfold headX flip
  split_ifs <;> omega

theorem turn_eq (i j k : ℕ) :
    j = turn (k+1) i ↔ i%2 = j%2 ∧ j/2 = turn k (i/2) := by
  rw [turn]; omega

theorem first_eq (i j : ℕ) : j = turn 0 i ↔ i%2 ≠ j%2 ∧ i/2 = j/2 := by
  rw [turn, flip]
  omega

theorem local_eq (t : ℤ) (hi : i < 2^n) (hj : j < 2^n) :
    localQ t n i j = ∑ k ∈ range n, if j = turn k i then times t k i else 0 := by
  induction n generalizing i j with
  | zero => simp [localQ]
  | succ n ih =>
    have hi' : i/2 < 2^n := div_lt (m := n+1) (by omega) hi
    have hj' : j/2 < 2^n := div_lt (m := n+1) (by omega) hj
    rw [localQ, sum_range_succ']
    simp only [first_eq]
    by_cases h : i%2 = j%2
    · simp only [h, if_true, ne_eq, not_true, false_and, if_false, add_zero, turn_eq,
        true_and, ih hi' hj', times_next]
      have he : (∑ k ∈ range n, if j/2 = turn k (i/2) then
          (if k = 0 then t else 0) else 0) = t * headX (i/2) (j/2) := by
        rw [head_eq, mul_ite, mul_one, mul_zero]
        by_cases h0 : n = 0
        · subst n
          have hv : j/2 ≠ flip (i/2) := by
            simp only [pow_zero] at hi' hj'
            unfold flip
            omega
          simp [hv]
        · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
          · simp [turn]
          · intro k _ hk
            simp [hk]
      rw [← he, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      change sg i * _ + _ = _
      split <;> simp
    · simp only [ne_eq, not_false_eq_true, true_and, turn_eq, h,
        false_and, if_false, sum_const_zero, zero_add]
      simp [times, phase]

theorem charge_eq (t : ℤ) (hi : i < 2^(n+2)) (hj : j < 2^(n+2)) :
    charge n t i j = (∑ k ∈ range (n+2), if j = turn k i then times t k i else 0) +
        if j = i then times t (n+2) i else 0 := by
  rw [charge, local_eq t hi hj, phase_eq, phase_eq]
  simp only [eq_comm (a := i) (b := j)]
  congr 1
  split <;> simp [times, add_comm]

theorem charge_sum {p : Layout} (hp : layoutTest (n+2) p = true)
    (t : ℤ) (hi : i < 2^(n+2)) (f : ℕ → ℤ) :
    (∑ z ∈ range (2^(n+2)), charge n t i z * f z) =
      (∑ k ∈ range (n+2), times t k i * f (turn k i)) + times t (n+2) i * f i := by
  have he := sum_congr (s₁ := range (2^(n+2))) (g := fun z =>
      ((∑ k ∈ range (n+2), if z = turn k i then times t k i else 0) +
        if z = i then times t (n+2) i else 0) * f z) (f := fun z => charge n t i z * f z)
      rfl (fun z hz => by rw [charge_eq t hi (mem_range.mp hz)])
  rw [he]
  simp only [add_mul, sum_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, hi,
      if_true]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp [turnBound hp (mem_range.mp hk) hi]

theorem flow_twice (n : ℕ) (b : Code) (i j : ℕ) : boundary n b i j = 2*flow (n+2) b i j := by
  simp only [boundary, flow, rep, phase_eq]
  rcases phase_choice (n+2) i with h|h <;> rcases phase_choice (n+2) j with h'|h' <;>
    simp [h, h'] <;> split_ifs <;> ring

theorem insert_eq_extra (s : Code) (i j : ℕ) : extra s i j = sg i * insert s i j := by
  simp only [extra, insert]
  split
  · rfl
  · rw [mul_zero]

end Theory.KitaevBatch
