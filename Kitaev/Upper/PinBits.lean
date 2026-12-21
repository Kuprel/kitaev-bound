import Kitaev.Upper.Directed

/-!
# Bit coordinates on an interval

For each bond, a string of commuting reflections flips that bond alone.
Splitting an operator into the two outcomes, with the failed outcome
reflected back, gives an isometric column.  Appending a bond puts its
outcome at the least significant bit.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.Pair
open Finset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {N : ℕ} {T : Shift N A}
variable (C : Pair T) (a : ℤ)

def reflection (j : ℤ) := (2:ℝ) • C.p.e j - 1

def turn : ℕ → A
  | 0 => C.reflection a
  | n+1 => turn n * C.reflection (a+n+1)

theorem refl_star (j : ℤ) : star (C.reflection j) = C.reflection j := by
  rw [reflection,star_sub,star_smul,star_trivial,ps (C.p.proj _),star_one]

theorem refl_sq (j : ℤ) : C.reflection j * C.reflection j = 1 := by
  rw [reflection,sub_mul,mul_sub,one_mul,mul_one,smul_mul_smul_comm,pm (C.p.proj _)]
  module

theorem turn_p (n : ℕ) (j : ℤ) : Commute (C.turn a n) (C.p.e j) := by
  induction n with
  | zero => exact ((C.p.com ..).smul_left (2:ℝ)).sub_left (Commute.one_left _)
  | succ n ih =>
    exact ih.mul_left (((C.p.com ..).smul_left (2:ℝ)).sub_left (Commute.one_left _))

theorem turn_refl (n : ℕ) (j : ℤ) : Commute (C.turn a n) (C.reflection j) :=
  ((C.turn_p a n j).smul_right (2:ℝ)).sub_right (Commute.one_right _)

theorem turn_comm (n m : ℕ) : Commute (C.turn a n) (C.turn a m) := by
  induction m with
  | zero => exact C.turn_refl ..
  | succ m ih => exact ih.mul_right (C.turn_refl ..)

theorem turn_star (n : ℕ) : star (C.turn a n) = C.turn a n := by
  induction n with
  | zero => exact C.refl_star _
  | succ n ih => rw [turn,star_mul,C.refl_star,ih,(C.turn_refl ..).eq]

theorem turn_sq (n : ℕ) : C.turn a n * C.turn a n = 1 := by
  induction n with
  | zero => exact C.refl_sq _
  | succ n ih =>
    rw [turn,← mul_assoc,(C.turn_refl ..).symm.right_comm,ih,one_mul,C.refl_sq]

theorem turn_after {i j : ℕ} (h : i < j) (k : j+1 < N) :
    Commute (C.turn a i) (C.q.e (a+j)) := by
  induction i with
  | zero =>
    rw [turn]
    exact ((C.distant (i:=a) (j:=a+j) (by omega) (by omega)).smul_left (2:ℝ)).sub_left
      (Commute.one_left _)
  | succ i ih =>
    rw [turn]
    exact (ih (by omega)).mul_left
      (((C.distant (i:=a+i+1) (j:=a+j) (by omega) (by omega)).smul_left (2:ℝ)).sub_left (Commute.one_left _))

theorem turn_flip (n : ℕ) (k : n+1 < N) :
    C.turn a n * C.q.e (a+n) = (1-C.q.e (a+n))*C.turn a n := by
  cases n with
  | zero => rw [Nat.cast_zero,add_zero]; exact C.flip₀ _
  | succ n =>
    have h := C.turn_after a (show n < n+1 by omega) k
    rw [turn,mul_assoc,show a+↑(n+1:ℕ)=a+n+1 by omega]
    have e : C.reflection (a+n+1)*C.q.e (a+n+1) =
        (1-C.q.e (a+n+1))*C.reflection (a+n+1) := C.flip₀ _
    rw [e,← mul_assoc]
    rw [show a+↑(n+1:ℕ)=a+n+1 by omega] at h
    rw [(negR h).eq,mul_assoc]

theorem turn_before {i j : ℕ} (h : j < i) (k : i+1 < N) :
    Commute (C.turn a i) (C.q.e (a+j)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [turn]
    by_cases b : i = j
    · subst i
      have e : C.reflection (a+j+1) * C.q.e (a+j) =
          (1-C.q.e (a+j))*C.reflection (a+j+1) := C.flip₁ _
      rw [Commute,SemiconjBy,mul_assoc,e,← mul_assoc,
        switch_compl (C.turn_flip a j (by omega)),mul_assoc]
    exact (ih (by omega) (by omega)).mul_left
      (((C.behind (by omega) (by omega)).smul_left (2:ℝ)).sub_left (Commute.one_left _))

def col : ℕ → ℕ → A
  | 0,_ => 1
  | n+1,i => if i%2 = 0 then C.q.e (a+n) * col n (i/2)
    else C.q.e (a+n) * C.turn a n * col n (i/2)

theorem col_even (n i : ℕ) :
    C.col a (n+1) (2*i) = C.q.e (a+n) * C.col a n i := by
  simp [col]

theorem col_odd (n i : ℕ) :
    C.col a (n+1) (2*i+1) = C.q.e (a+n) * C.turn a n * C.col a n i := by
  rw [col,if_neg (by omega),show (2*i+1)/2=i by omega]

theorem col_first (n : ℕ) : C.col a n 0 = C.q.V a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [col,if_pos rfl,Nat.zero_div,ih,Cells.VS,(C.q.comV ..).eq]

theorem col_q {n j : ℕ} (h : n ≤ j) (k : j+1 < N) (i : ℕ) :
    Commute (C.col a n i) (C.q.e (a+j)) := by
  induction n generalizing i with
  | zero => exact Commute.one_left _
  | succ n ih =>
    rw [col]
    split
    · exact (C.q.com ..).mul_left (ih (by omega) _)
    · exact ((C.q.com ..).mul_left (C.turn_after a (by omega) k)).mul_left (ih (by omega) _)

theorem col_turn {n j : ℕ} (h : n ≤ j) (k : j+1 < N) (i : ℕ) :
    Commute (C.col a n i) (C.turn a j) := by
  induction n generalizing i with
  | zero => exact Commute.one_left _
  | succ n ih =>
    have c := (C.turn_before a (show n < j by omega) k).symm
    rw [col]
    split
    · exact c.mul_left (ih (by omega) _)
    · exact (c.mul_left (C.turn_comm ..)).mul_left (ih (by omega) _)

theorem col_switch (n : ℕ) (k : n+1 < N) (i : ℕ) :
    C.col a (n+1) i * C.turn a n = C.col a (n+1) (2*(i/2)+(1-i%2)) := by
  have c := C.col_turn a (le_refl n) k (i/2)
  by_cases b : i%2 = 0
  · rw [col,if_pos b,b,show (1:ℕ)-0 = 1 by rfl,C.col_odd,mul_assoc,c.eq,mul_assoc]
  · rw [col,if_neg b,show 1-i%2 = 0 by omega,add_zero,C.col_even,mul_assoc,c.eq,
      ← mul_assoc,mul_assoc _ (C.turn a n) (C.turn a n),C.turn_sq,mul_one]

theorem col_double (n : ℕ) (k : n+2 < N) (i : ℕ) :
    C.col a (n+2) i * C.reflection (a+n+1) =
      C.col a (n+2) (4*(i/4)+(3-i%4)) := by
  have d : C.reflection (a+n+1) = C.turn a n * C.turn a (n+1) := by
    conv_rhs => rhs; rw [turn]
    rw [← mul_assoc,C.turn_sq,one_mul]
  have w : C.col a (n+2) i * C.turn a n =
      C.col a (n+2) (2*(2*((i/2)/2)+(1-i/2%2))+i%2) := by
    conv_rhs => rw [col]
    rw [col,show (2*(2*((i/2)/2)+(1-i/2%2))+i%2)%2 = i%2 by omega,
      show (2*(2*((i/2)/2)+(1-i/2%2))+i%2)/2 = 2*((i/2)/2)+(1-i/2%2) by omega]
    split <;> rw [mul_assoc,C.col_switch a n (by omega)]
  rw [d,← mul_assoc,w,C.col_switch a (n+1) k]
  congr 1
  omega

theorem col_parseval (n i j : ℕ) (k : n+1 < N) :
    star (C.col a (n+1) (2*i)) * C.col a (n+1) (2*j) +
    star (C.col a (n+1) (2*i+1)) * C.col a (n+1) (2*j+1) =
      star (C.col a n i) * C.col a n j := by
  have v : star (C.q.e (a+n)*C.turn a n) * (C.q.e (a+n)*C.turn a n) =
      1-C.q.e (a+n) := by
    rw [star_mul,C.turn_star,ps (C.q.proj _),← mul_assoc,
      mul_assoc _ (C.q.e _) (C.q.e _),pm (C.q.proj _),C.turn_flip a n k,mul_assoc,C.turn_sq,mul_one]
  rw [C.col_even,C.col_even,C.col_odd,C.col_odd,star_mul,star_mul,ps (C.q.proj _),
    ← mul_assoc, ← mul_assoc _ (C.q.e _ * _),mul_assoc _ (C.q.e _) (C.q.e _),pm (C.q.proj _),
    mul_assoc _ (star (_*_)) (_*_),v]
  noncomm_ring

theorem col_odd_sq (n i : ℕ) (k : n+1 < N) :
    star (C.col a (n+1) (2*i+1)) * C.col a (n+1) (2*i+1) =
      star (C.col a n i) * C.col a n i * (1-C.q.e (a+n)) := by
  have e := C.col_parseval a n i i k
  rw [C.col_even,star_mul,ps (C.q.proj _),← mul_assoc,mul_assoc _ (C.q.e _) (C.q.e _),
    pm (C.q.proj _),mul_assoc _ (C.q.e _),(C.col_q a le_rfl k i).symm.eq,
    ← mul_assoc] at e
  rw [mul_sub,mul_one]
  exact eq_sub_of_add_eq' e

end
end Theory.KitaevStrict.Pair
