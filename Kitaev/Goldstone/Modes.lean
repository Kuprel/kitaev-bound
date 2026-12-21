import Mathlib

/-!
# A momentum trial operator for a sum of odd densities

Only neighboring charge densities may have a nonzero anticommutator.
A phase of modulus one leaves each diagonal square fixed and changes
each mixed term by the squared difference of the neighboring phases.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N] {A : Type*} [CStarAlgebra A]

def diag (a : Fin N → A) (i : Fin N) := a i * a i
def bond (a : Fin N → A) (i : Fin N) := a i * a (i+1) + a (i+1) * a i
def mode (a : Fin N → A) (f : Fin N → ℂ) := ∑ i, f i • a i

structure LocalCharge (a : Fin N → A) : Prop where
  self : ∀ i, star (a i) = a i
  far : ∀ i j, j ≠ i → j ≠ i+1 → j+1 ≠ i → a i * a j + a j * a i = 0
  right : ∀ i, Commute (diag a i) (a (i+1))

theorem shift_sum {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight 1) f

theorem apart (hN : 4 ≤ N) (i : Fin N) :
    i+1 ≠ i ∧ i+1+1 ≠ i ∧ i+1+1+1 ≠ i := by
  have ne (k : ℕ) (hk : k ∈ Set.Icc 1 3) : (k : Fin N) ≠ 0 := by
    apply Fin.ne_of_val_ne
    have : k < N := lt_of_le_of_lt hk.2 hN
    rw [Fin.val_natCast, Nat.mod_eq_of_lt this, Fin.val_zero]
    exact Nat.ne_of_gt hk.1
  have h₁ := ne 1 (by constructor <;> decide)
  have h₂ := ne 2 (by constructor <;> decide)
  have h₃ := ne 3 (by constructor <;> decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h₁ h₂ h₃
  rw [add_assoc i 1 1, add_assoc i (1+1) 1, one_add_one_eq_two,
    show (2:Fin N)+1 = 3 by ring]
  simpa only [add_ne_left] using And.intro h₁ (And.intro h₂ h₃)

theorem next_ne (hN : 4 ≤ N) (i : Fin N) : i+1 ≠ i-1 :=
  fun e => (apart hN i).2.1 (eq_sub_iff_add_eq.mp e)

theorem prev_ne (hN : 4 ≤ N) (i : Fin N) : i-1 ≠ i := by
  intro e
  exact (apart hN i).1 (by rw [← e, sub_add_cancel, e])

private theorem neighbor_sum (hN : 4 ≤ N) (B : Fin N → Fin N → A)
    (h : ∀ i j, j ≠ i → j ≠ i+1 → j+1 ≠ i → B i j = 0) :
    ∑ i, ∑ j, B i j = ∑ i, (B i i + (B i (i+1) + B (i+1) i)) := by
  have row (i : Fin N) : ∑ j, B i j = B i i + (B i (i+1) + B i (i-1)) := by
    have e : ∑ j, B i j = ∑ j ∈ ({i,i+1,i-1} : Finset (Fin N)), B i j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact h i j hj.1 hj.2.1 (fun w => hj.2.2 (eq_sub_iff_add_eq.mpr w))
    rw [e, Finset.sum_insert (by simp [(apart hN i).1.symm, (prev_ne hN i).symm]),
      Finset.sum_insert (by simp [next_ne hN i]), Finset.sum_singleton]
  simp_rw [row, Finset.sum_add_distrib]
  have e := shift_sum (fun i => B i (i-1))
  simp only [add_sub_cancel_right] at e
  rw [e]

variable {a : Fin N → A}

theorem LocalCharge.square (q : LocalCharge a) (hN : 4 ≤ N) :
    (∑ i, a i) * (∑ i, a i) = ∑ i, (diag a i + bond a i) := by
  have e := neighbor_sum hN (fun i j => a i * a j + a j * a i) q.far
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at e
  rw [← two_smul ℝ] at e
  apply smul_right_injective A (show (2 : ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [e, two_smul]
  simp only [diag, bond, Finset.sum_add_distrib]
  abel

private theorem phase (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    star z * w + star w * z = 2 - (↑(‖z-w‖^2) : ℂ) := by
  have sq (x : ℂ) : (↑(‖x‖^2) : ℂ) = star x * x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, mul_comm]
  have a := sq z
  have b := sq w
  rw [hz, one_pow, Complex.ofReal_one] at a
  rw [hw, one_pow, Complex.ofReal_one] at b
  rw [sq, star_sub]
  linear_combination -a - b

theorem LocalCharge.mode_square (q : LocalCharge a) (hN : 4 ≤ N) {f : Fin N → ℂ}
    (hf : ∀ i, ‖f i‖ = 1) :
    star (mode a f) * mode a f + mode a f * star (mode a f) =
      (2:ℝ) • ((∑ i, a i) * (∑ i, a i)) -
        ∑ i, ‖f i-f (i+1)‖^2 • bond a i := by
  let B (i j : Fin N) := (star (f i) * f j) • (a i * a j + a j * a i)
  have e : star (mode a f) * mode a f + mode a f * star (mode a f) =
      ∑ i, ∑ j, B i j := by
    unfold mode
    rw [star_sum, Finset.sum_mul, Finset.mul_sum _ _ (∑ i, f i • a i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, star_smul, q.self]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (f j), ← smul_add]
  rw [e, neighbor_sum hN B (by
    intro i j h k l
    unfold B
    rw [q.far i j h k l, smul_zero]),
    q.square hN, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t : star (f i) * f i = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf,
        one_pow, Complex.ofReal_one]
  unfold B
  rw [t, one_smul, add_comm (a (i+1)*a i), ← add_smul,
      phase _ _ (hf i) (hf (i+1)), sub_smul, Complex.coe_smul]
  simp only [diag, bond, two_smul, smul_add, add_sub_assoc]

end
end Theory.Goldstone
