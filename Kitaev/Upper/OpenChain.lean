import Kitaev.Upper.Pair

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local estimates for the anchored open chain -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

section Project
variable {p q x y : A}

theorem negL (h : Commute x y) : Commute (1-x) y := (Commute.one_left _).sub_left h
theorem negR (h : Commute x y) : Commute x (1-y) := (Commute.one_right _).sub_right h
theorem negLR (h : Commute x y) : Commute (1-x) (1-y) := negL (negR h)

theorem sand (hp : IsStarProjection p) (h : Commute p x) :
    star p * x * p = p*x := by rw [ps hp, h.symm.right_comm, pm hp]

variable [PartialOrder A] [StarOrderedRing A]

theorem mul_ord (hp : IsStarProjection p) (h : Commute p x) (k : Commute p y) (le : x ≤ y) :
    p*x ≤ p*y := by simpa only [sand hp h, sand hp k] using star_left_conjugate_le_conjugate le p

theorem mul_ord' (hp : IsStarProjection p) (h : Commute x p) (k : Commute y p) (le : x ≤ y) :
    x*p ≤ y*p := by rw [h.eq,k.eq]; exact mul_ord hp h.symm k.symm le

theorem ord_self (hp : IsStarProjection p) (h : Commute p x) (hx : 0 ≤ x) :
    p*x ≤ x := by
  simpa only [sub_mul, one_mul, sub_nonneg] using (negL h).mul_nonneg hp.one_sub.nonneg hx

end Project

namespace Pair
variable (C : Pair T)

def h0 (i : ℤ) : A := (1-C.p.e i)*(1-C.q.e (i+1))

def H (a : ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, C.h0 (a+j)

/-- The first bond of this interval is always enabled. -/
def pinned (a : ℤ) (n : ℕ) := (1-C.q.e a) + C.H a (n-1)

@[simp] theorem H0 (a : ℤ) : C.H a 0 = 0 := by simp [H]

theorem Hs (a : ℤ) (n : ℕ) :
    C.H a (n+1) = C.H a n + C.h0 (a+n) := by rw [H, H, Finset.sum_range_succ]

theorem Ha (a : ℤ) (m n : ℕ) :
    C.H a (m+n) = C.H a m + C.H (a+m) n := by
  simp only [H, Finset.sum_range_add, Nat.cast_add, add_assoc]

theorem Hf (a : ℤ) (n : ℕ) :
    C.H a (n+1) = C.h0 a + C.H (a+1) n := by
  rw [Nat.add_comm, Ha]
  simp [H]

theorem ph_add (a : ℤ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    C.pinned a (m+n) = C.pinned a m + C.H (a+m-1) n := by
  rw [pinned, pinned, show m+n-1 = m-1+n by omega, Ha, ← add_assoc]
  congr 2
  omega

theorem ep_com (i : ℤ) {a : ℤ} {n : ℕ} (h : i < a) (g : a+n < i+N) :
    Commute (C.p.e i) (C.q.V a n) :=
  (C.q.Vcom fun j _ _ => (C.distant (by omega) (by omega)).symm).symm

theorem eh_com (i : ℤ) {a : ℤ} {n : ℕ} (h : i ≤ a) (g : a+n+1 < i+N) :
    Commute (C.p.e i) (C.H a n) := by
  unfold H
  apply Commute.sum_right
  intro j hj
  have := Finset.mem_range.mp hj
  exact (negR (C.p.com ..)).mul_right (negR (C.distant (by omega) (by omega)))

theorem en_com {a : ℤ} {n : ℕ} (h : 1 ≤ n) (g : n+1 < N) :
    Commute (C.p.e a) (C.pinned (a+1) n) :=
  (negR (C.distant (by omega) (by omega))).add_right (C.eh_com a (by omega) (by omega))

variable [PartialOrder A] [StarOrderedRing A]

theorem h0_pos (hN : 2 < N) (a : ℤ) : 0 ≤ C.h0 a :=
  ((C.p.proj _).one_sub.mul (C.q.proj _).one_sub
    (negLR (C.distant (by omega) (by omega)))).nonneg

theorem H_pos (hN : 2 < N) (a : ℤ) (n : ℕ) : 0 ≤ C.H a n :=
  Finset.sum_nonneg fun _ _ => C.h0_pos hN _

theorem H_le (hN : 2 < N) (a : ℤ) {m n : ℕ} (hm : m ≤ n) : C.H a m ≤ C.H a n := by
  calc
    _ ≤ C.H a m + C.H (a+m) (n-m) := le_add_of_nonneg_right (C.H_pos hN ..)
    _ = _ := by rw [← Ha, Nat.add_sub_of_le hm]

theorem en_le (a : ℤ) {n : ℕ} (h : 1 ≤ n) (g : n+1 < N) :
    (1-C.p.e a)*C.pinned (a+1) n ≤ C.H a n := by
  rw [pinned, mul_add, ← h0]
  have e : C.H a n = C.h0 a + C.H (a+1) (n-1) := by
    rw [← Hf, Nat.sub_add_cancel h]
  rw [e]
  exact add_le_add le_rfl (ord_self (C.p.proj a).one_sub
    (negL (C.eh_com a (by omega) (by omega))) (C.H_pos (by omega) _ _))

def PinnedBound (M : ℕ) (u : ℝ) : Prop :=
  ∀ (a : ℤ) {n : ℕ}, 1 ≤ n → n ≤ M → u • (1-C.q.V a n) ≤ C.pinned a n

/-- Split at the first vacant-test failure.  The branches are orthogonal so
the cost of this comparison is independent of the number of possible cuts. -/
theorem zone (a : ℤ) {k n M : ℕ} {u : ℝ} (h : k+n ≤ M+1) (hn : 1 ≤ n)
    (hN : k+n < N) (hu : 0 ≤ u) (B : C.PinnedBound M u) :
    u • ((1-C.p.V a k)*(1-C.q.V (a+k) n)) ≤ C.H a (k+n-1) := by
  induction k generalizing a with
  | zero =>
    rw [Cells.V0, sub_self, zero_mul, smul_zero]
    unfold H
    apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_range.mp hj
    exact C.h0_pos (by omega) _
  | succ k ih =>
    let z := C.p.e a
    let e := C.p.V (a+1) k
    let f := (1-C.q.V (a+1+k) n)
    let y := C.H a (k+n)
    have he : Commute z e := (C.p.comV ..).symm
    have hf : Commute z f := negR (C.ep_com _ (by omega) (by omega))
    have hy : Commute z y := C.eh_com _ (by omega) (by omega)
    have q : u • f ≤ C.pinned (a+1) (k+n) :=
      (smul_le_smul_of_nonneg_left (sub_le_sub_left (C.q.v_le (by omega) (by omega)) _) hu).trans
        (B _ (by omega) (by omega))
    have b := mul_ord (C.p.proj a).one_sub ((negL hf).smul_right u)
      (negL (C.en_com (by omega) (by omega))) q
    rw [mul_smul_comm] at b
    have d : u • ((1-z)*f) ≤ y := b.trans (C.en_le _ (by omega) (by omega))
    have left := mul_ord (C.p.proj a).one_sub
      ((((Commute.refl (1-z)).mul_right (negL hf))).smul_right u) (negL hy) d
    have hz : IsStarProjection z := C.p.proj _
    change (1-z) * _ ≤ (1-z) * y at left
    rw [mul_smul_comm, ← mul_assoc, pm hz.one_sub] at left
    have c : C.H (a+1) (k+n-1) ≤ y := by
      unfold y
      rw [show k+n = (k+n-1)+1 by omega, C.Hf]
      exact le_add_of_nonneg_left (C.h0_pos (by omega) _)
    have right := mul_ord hz (((negR he).mul_right hf).smul_right u) hy
      ((ih (a+1) (by omega) (by omega)).trans c)
    rw [mul_smul_comm] at right
    rw [Cells.VF, show a+↑(k+1) = a+1+k by omega, show k+1+n-1=k+n by omega]
    change u • ((1-z*e)*f) ≤ y
    rw [show (1-z*e)*f=(1-z)*f+z*((1-e)*f) by noncomm_ring, smul_add]
    exact (add_le_add left right).trans_eq (by noncomm_ring)

end Pair

end
end Theory.KitaevStrict
