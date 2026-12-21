import Kitaev.Goldstone.Modes

/-!
# Discrete derivative of the supercharge current

For a sum of odd densities aᵢ, the commutator of its square with
the mode of f contains only first and second neighbor differences
of f. The cancellations are exact before any norm estimate.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N] {A : Type*} [CStarAlgebra A]

def diff (x y : A) := x*y - y*x

def first (a : Fin N → A) (i : Fin N) := diff (diag a (i+1)) (a i)
def second (a : Fin N → A) (i : Fin N) := diff (bond a (i+1)) (a i)

def current (a : Fin N → A) (f : Fin N → ℂ) (i : Fin N) :=
  (f i-f (i+1)) • first a i + (f i-f (i+1+1)) • second a i

theorem twice_odd {x y z : A} (hx : x*z + z*x = 0) (hy : y*z + z*y = 0) :
    Commute (x*y) z := by
  show x*y*z = z*(x*y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left hy, mul_neg, ← mul_assoc x z,
      eq_neg_of_add_eq_zero_left hx, neg_mul, neg_neg, mul_assoc]

private theorem triple {x y z : A} (h : x*z + z*x = 0) :
    diff (x*y + y*x) z = -diff (y*z + z*y) x := by
  unfold diff
  rw [add_mul, mul_add, add_mul, mul_add, mul_assoc y x z,
    eq_neg_of_add_eq_zero_left h, ← mul_assoc x z, eq_neg_of_add_eq_zero_left h]
  noncomm_ring

variable {a : Fin N → A}

private theorem LocalCharge.diag_row (q : LocalCharge a) (f : Fin N → ℂ) (i : Fin N) :
    ∑ j, f j • diff (diag a i) (a j) = f (i-1) • first a (i-1) := by
  rw [Finset.sum_eq_single (i-1), first, sub_add_cancel]
  · intro j _ hj
    suffices g : Commute (diag a i) (a j) by rw [diff, g.eq, sub_self, smul_zero]
    by_cases e : j = i
    · subst j
      exact (Commute.refl _).mul_left (Commute.refl _)
    by_cases h : j = i+1
    · rw [h]
      exact q.right i
    have t := q.far i j e h (fun e' => hj (eq_sub_iff_add_eq.mpr e'))
    exact twice_odd t t
  · simp

private theorem LocalCharge.bond_row (q : LocalCharge a) (hN : 4 ≤ N) (f : Fin N → ℂ)
    (i : Fin N) : ∑ j, f j • diff (bond a i) (a j) =
      f (i-1) • second a (i-1) - f (i+1) • first a i - f (i+1+1) • second a i := by
  have h₁ : diff (bond a i) (a i) = 0 := by
    have e : diff (bond a i) (a i) = -diff (diag a i) (a (i+1)) := by
      unfold bond diff diag
      noncomm_ring
    rw [e, diff, (q.right i).eq, sub_self, neg_zero]
  have h₂ : diff (bond a i) (a (i+1)) = -first a i := by
    unfold bond first diff diag
    noncomm_ring
  have h₃ : diff (bond a i) (a (i+1+1)) = -second a i :=
    triple (q.far i _ (apart hN i).2.1 (apart hN (i+1)).1 (apart hN i).2.2)
  have h₄ : i+1+1 ≠ i-1 := fun e => (apart hN i).2.2 (eq_sub_iff_add_eq.mp e)
  have e : ∑ j, f j • diff (bond a i) (a j) =
      ∑ j ∈ ({i-1,i+1,i+1+1} : Finset (Fin N)), f j • diff (bond a i) (a j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    by_cases t : j = i
    · rw [t, h₁, smul_zero]
    have u := q.far i j t hj.2.1 (fun k => hj.1 (eq_sub_iff_add_eq.mpr k))
    have v := q.far (i+1) j hj.2.1 hj.2.2 (fun k => t (add_right_cancel k))
    have w : Commute (bond a i) (a j) := (twice_odd u v).add_left (twice_odd v u)
    rw [diff, w.eq, sub_self, smul_zero]
  rw [e, Finset.sum_insert (by simp [(next_ne hN i).symm, h₄.symm]),
    Finset.sum_insert (by simp [(apart hN (i+1)).1.symm]), Finset.sum_singleton, h₂, h₃]
  rw [show diff (bond a i) (a (i-1)) = second a (i-1) by rw [second, sub_add_cancel]]
  simp only [smul_neg, sub_eq_add_neg, add_assoc]

theorem LocalCharge.commutator (q : LocalCharge a) (hN : 4 ≤ N) (f : Fin N → ℂ) :
    diff ((∑ i, a i)*(∑ i, a i)) (mode a f) = ∑ i, current a f i := by
  have row (x : A) : diff x (mode a f) = ∑ j, f j • diff x (a j) := by
    simp only [diff, mode, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, smul_sub]
  have reindex (g : Fin N → A) : ∑ i, g (i-1) = ∑ i, g i := by
    have e := shift_sum (fun i => g (i-1))
    simp only [add_sub_cancel_right] at e
    exact e.symm
  rw [q.square hN, Finset.sum_add_distrib]
  have t (x y : A) : diff (x+y) (mode a f) = diff x (mode a f) + diff y (mode a f) := by
    unfold diff
    noncomm_ring
  have s (b : Fin N → A) : diff (∑ i, b i) (mode a f) = ∑ i, diff (b i) (mode a f) := by
    rw [diff, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [t, s, s]
  simp_rw [row, q.diag_row, q.bond_row hN]
  simp only [current, sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [reindex (fun i => f i • first a i), reindex (fun i => f i • second a i)]
  abel

end
end Theory.Goldstone
