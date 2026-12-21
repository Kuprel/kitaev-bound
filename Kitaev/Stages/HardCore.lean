import Kitaev.Upper.Spectral

/-!
# A transfer identity for operators with range-two anticommutation

Write the transfer sum over subsets with spacings at least three.
For skew-adjoint generators its product with its adjoint satisfies
a scalar recurrence. No diagonalization of the physical space is needed.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace HardCore

variable {A : Type*} [CStarAlgebra A] {x : ℕ → A} {w : ℕ → ℝ} {m n i j : ℕ}

structure Chain (x : ℕ → A) (w : ℕ → ℝ) (m : ℕ) : Prop where
  skew : ∀ i < m, star (x i) = -x i
  square : ∀ i < m, x i * x i = (-(w i)^2) • (1:A)
  near : ∀ i j, i < j → j ≤ i+2 → j < m → x i * x j = -(x j * x i)
  far : ∀ i j, i+3 ≤ j → j < m → Commute (x i) (x j)

def transfer (x : ℕ → A) (r : ℝ) : ℕ → A
  | 0 => 1
  | n+1 => transfer x r n + r • (x n * transfer x r (n-2))

theorem step (r : ℝ) (k : ℕ) :
    transfer x r (k+1) = transfer x r k + r • (x k * transfer x r (k-2)) := by rw [transfer]

def volumeSq (w : ℕ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => volumeSq w r n + (r*w n)^2 * volumeSq w r (n-2)

namespace Chain

variable (c : Chain x w m)
include c

theorem separated (r : ℝ) (h : i ≤ j-2) (hj : j < m) :
    Commute (transfer x r i) (x j) := by
  induction i using Nat.strong_induction_on
  rename_i i ih
  cases i with
  | zero => rw [transfer];exact Commute.one_left _
  | succ i =>
    rw [transfer]
    exact (ih i (by omega) (by omega)).add_left
      (((c.far i j (by omega) hj).mul_left (ih (i-2) (by omega) (by omega))).smul_left _)

theorem reflect (r : ℝ) (h : n ≤ m) :
    star (transfer x r n) = transfer x (-r) n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  cases n with
  | zero => rw [transfer,transfer,star_one]
  | succ n =>
    rw [transfer,star_add,star_smul,star_trivial r,star_mul,c.skew n h,mul_neg,
      ih n (by omega) (by omega),ih (n-2) (by omega) (by omega),step (-r) n,
      (c.separated _ le_rfl h).eq,smul_neg,neg_smul]

/-- Move the generator at the next site through the last two contributions. -/
theorem swap (r : ℝ) (hi : j-2 ≤ i) (h : i ≤ j) (hj : j < m) :
    transfer x r i * x j * transfer x (-r) (j-2) =
    x j * transfer x r (j-2) * transfer x (-r) i := by
  induction i using Nat.strong_induction_on generalizing j
  rename_i i ih
  rcases hi.eq_or_lt with e|e
  · rw [← e,(c.separated r le_rfl hj).eq]
  obtain ⟨i,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  have p := ih i (by omega) (show j-2 ≤ i by omega) (by omega) hj
  have q := ih (j-2) (by omega) (show i-2 ≤ j-2 by omega) (by omega) (show i < m by omega)
  rw [step r i,step (-r) i,add_mul,add_mul,p,mul_add]
  congr 1
  rw [smul_mul_assoc,smul_mul_assoc,neg_smul,mul_neg,mul_smul_comm,
    mul_assoc (x i) _ (x j),(c.separated r (show i-2 ≤ j-2 by omega) hj).eq,
    ← mul_assoc (x i) (x j),c.near i j (by omega) (by omega) hj,neg_mul,neg_mul,smul_neg]
  simp only [mul_assoc] at q ⊢
  rw [← q]


theorem identity (r : ℝ) (hn : n ≤ m) :
    transfer x r n * transfer x (-r) n = volumeSq w r n • (1:A) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  cases n with
  | zero => simp [transfer,volumeSq]
  | succ n =>
    let u := transfer x r (n-2)
    let v := transfer x (-r) (n-2)
    have a : transfer x r n * (x n * v) = x n * u * transfer x (-r) n := by
      rw [← mul_assoc];exact c.swap r (by omega) le_rfl hn
    have b : x n * u * (x n * v) = (-(w n)^2 * volumeSq w r (n-2)) • (1:A) := by
      have e : u * x n = x n * u := (c.separated r le_rfl hn).eq
      have q : u*v = volumeSq w r (n-2) • (1:A) := ih (n-2) (by omega) (by omega)
      rw [← mul_assoc,mul_assoc (x n) u,e,← mul_assoc,c.square _ hn,
        smul_mul_assoc,one_mul,smul_mul_assoc,q,smul_smul]
    rw [step r n,step (-r) n,mul_add,add_mul,add_mul,ih n (by omega) (by omega),
      smul_mul_assoc,mul_smul_comm,smul_mul_smul_comm,a,b,smul_smul,volumeSq]
    module

theorem norm_transfer [Nontrivial A] (r : ℝ) (hn : n ≤ m) {u : ℝ} (hu : 0 ≤ u)
    (h : |volumeSq w r n| ≤ u^2) : ‖transfer x r n‖ ≤ u := by
  have p := CStarRing.norm_self_mul_star (x:=transfer x r n)
  rw [c.reflect r hn,c.identity r hn,norm_smul,norm_one,Real.norm_eq_abs,mul_one] at p
  nlinarith [norm_nonneg (transfer x r n)]

end Chain

open Finset

/-- Signed samples recover the term of degree one. The degree increases by at most
one when three sites are added. The same argument recovers every shifted moment. -/
theorem extract {k d e : ℕ} {a r : ℕ → ℝ} (x : ℕ → A)
    (h : ∀ j ≤ d, ∑ i ∈ range k, a i * r i ^ j = if j = 1 then (1:ℝ) else 0)
    (b : n+3*e ≤ 3*d) :
    (∑ i ∈ range k, (a i * r i ^ e) • transfer x (r i) n) =
    if e = 0 then ∑ i ∈ range n, x i else if e = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing e
  rename_i n ih
  cases n with
  | zero =>
    simp only [transfer,← sum_smul,h e (by omega),range_zero,sum_empty]
    by_cases he : e = 0
    · simp [he]
    split_ifs <;> simp_all
  | succ n =>
    have g (i : ℕ) : (a i * r i ^ e) • transfer x (r i) (n+1) =
        (a i * r i ^ e) • transfer x (r i) n +
        x n * ((a i * r i ^ (e+1)) • transfer x (r i) (n-2)) := by
      rw [step,smul_add,smul_smul,pow_succ,mul_smul_comm,mul_assoc]
    simp_rw [g]
    rw [sum_add_distrib,← Finset.mul_sum,ih n (by omega) (by omega),
      ih (n-2) (by omega) (by omega),sum_range_succ]
    by_cases he : e = 0
    · simp [he]
    simp [he]

theorem bound [Nontrivial A] {k d : ℕ} {a r y : ℕ → ℝ} (c : Chain x w m)
    (h : ∀ j ≤ d, ∑ i ∈ range k, a i * r i ^ j = if j = 1 then (1:ℝ) else 0)
    (b : m ≤ 3*d)
    (z : ∀ i < k, 0 ≤ y i ∧ |volumeSq w (r i) m| ≤ (y i)^2) :
    ‖∑ j ∈ range m, x j‖ ≤ ∑ i ∈ range k, |a i| * y i := by
  have g := extract (n:=m) (e:=0) x h (by omega)
  simp only [pow_zero,mul_one,if_true] at g
  rw [← g]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨p,v⟩ := z i (mem_range.mp hi)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (c.norm_transfer _ le_rfl p v) (abs_nonneg _)

end HardCore

end
end Theory.KitaevStrict.JW.Stages
