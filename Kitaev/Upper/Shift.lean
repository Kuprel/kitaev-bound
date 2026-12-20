import Kitaev.Upper.Order

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Periodic translations and interval notation -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ}

structure Shift (N : ℕ) (A : Type*) [CStarAlgebra A] where
  t : ℤ → A ≃⋆ₐ[ℂ] A
  zero : ∀ x : A, t 0 x = x
  add : ∀ (a b : ℤ) (x : A), t a (t b x) = t (a+b) x
  period : ∀ {a b : ℤ}, Int.ModEq N a b → ∀ x : A, t a x = t b x

namespace Shift
variable (T : Shift N A)

def S (x : A) := ∑ j ∈ Finset.range N, T.t (j : ℤ) x

@[simp] theorem t0 (x : A) : T.t 0 x = x := T.zero x
@[simp] theorem tn (x : A) : T.t N x = x := by
  rw [T.period (b := 0) (by simp [Int.ModEq]), t0]

theorem tcomm (a b : ℤ) (x : A) : T.t a (T.t b x) = T.t b (T.t a x) := by
  rw [T.add, T.add, add_comm]

@[simp] theorem norm_t (i : ℤ) (x : A) : ‖T.t i x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map _ _

@[simp] theorem t_real (i : ℤ) (c : ℝ) (x : A) :
    T.t i (c • x) = c • T.t i x := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem t_mono [PartialOrder A] [StarOrderedRing A] (i : ℤ) :
    Monotone (T.t i) := by
  intro x y h
  obtain ⟨w,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  rw [← sub_nonneg, ← map_sub, hw, map_mul, map_star]
  exact star_mul_self_nonneg _

theorem S_mono [PartialOrder A] [StarOrderedRing A] {x y : A} (h : x ≤ y) :
    T.S x ≤ T.S y :=
  Finset.sum_le_sum (fun i _ => T.t_mono i h)

@[simp] theorem S_zero : T.S 0 = 0 := by simp [S]

@[simp] theorem S_one : T.S 1 = (N : ℝ) • (1 : A) := by rw [Nat.cast_smul_eq_nsmul]; simp [S]

theorem S_add (x y : A) : T.S (x+y) = T.S x + T.S y := by
  simp [S, Finset.sum_add_distrib]

theorem S_sub (x y : A) : T.S (x-y) = T.S x - T.S y := by
  simp [S, Finset.sum_sub_distrib]

theorem S_real (c : ℝ) (x : A) : T.S (c • x) = c • T.S x := by
  simp [S, Finset.smul_sum]

theorem S_norm (x : A) : ‖T.S x‖ ≤ N * ‖x‖ := by
  apply (norm_sum_le ..).trans
  simp

theorem S_step (x : A) : T.S (T.t 1 x) = T.S x := by
  have a := (Finset.sum_range_succ (fun j : ℕ => T.t (j : ℤ) x) N).symm.trans
    (Finset.sum_range_succ' (fun j : ℕ => T.t (j : ℤ) x) N)
  simp only [tn, Int.natCast_add, Int.natCast_one, Int.natCast_zero, t0,
    add_left_inj] at a
  simpa only [S, T.add] using a.symm

@[simp] theorem S_t (i : ℤ) (x : A) : T.S (T.t i x) = T.S x := by
  induction i using Int.induction_on with
  | zero => rw [t0]
  | succ n ih => rw [add_comm, ← T.add, S_step, ih]
  | pred n ih =>
    rw [← T.S_step (T.t _ x), T.add, add_sub_cancel, ih]

@[simp] theorem t_S (i : ℤ) (x : A) : T.t i (T.S x) = T.S x := by
  calc
    _ = T.S (T.t i x) := by simp only [S, map_sum]; exact Finset.sum_congr rfl fun j _ => T.tcomm i j x
    _ = _ := T.S_t _ _

theorem S_fixed {x : A} (h : ∀ i : ℤ, T.t i x = x) :
    T.S x = (N : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul]; simp [S, h]

end Shift

theorem mod_ident {a b : ℤ} (h : Int.ModEq N a b) (h₁ : a < b + N)
    (h₂ : b < a + N) : a = b := by
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h) (by omega)
  omega

theorem mod_ne {a b : ℤ} (h₁ : a < b) (h₂ : b < a + N) :
    ¬ Int.ModEq N a b := fun h => by
  have := mod_ident h (by omega) h₂
  omega

def inside (N : ℕ) (a : ℤ) (n : ℕ) (i : ℤ) : Prop :=
  ∃ j : ℤ, a ≤ j ∧ j < a+n ∧ Int.ModEq N i j

theorem inside_of {a i : ℤ} {n : ℕ} (h : a ≤ i) (g : i < a + n) :
    inside N a n i := ⟨i,h,g,Int.ModEq.refl _⟩

theorem inside_mono {a b i : ℤ} {n m : ℕ} (h : b ≤ a) (g : a + n ≤ b + m)
    (e : inside N a n i) : inside N b m i := by
  obtain ⟨j, hj, hk, he⟩ := e
  exact ⟨j, h.trans hj, hk.trans_le g, he⟩

theorem out_after {a i : ℤ} {n : ℕ} (h : a+n ≤ i) (g : i < a+N) :
    ¬ inside N a n i := by
  rintro ⟨j, hj, hk, he⟩
  exact (mod_ne (N := N) (show j < i by omega) (by omega)) he.symm

theorem out_before {a i : ℤ} {n : ℕ} (h : i < a) (g : a+n ≤ i+N) :
    ¬ inside N a n i := by
  rintro ⟨j, hj, hk, he⟩
  exact (mod_ne (N := N) (show i < j by omega) (by omega)) he

theorem inside_full [NeZero N] {a i : ℤ} : inside N a N i := by
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have lo := Int.emod_nonneg (i-a) hn.ne'
  have hi := Int.emod_lt_of_pos (i-a) hn
  refine ⟨a+(i-a)%N, by omega, by omega, ?_⟩
  have e : Int.ModEq N (i-a) ((i-a)%N) := by simp [Int.ModEq]
  simpa using e.add_left a

theorem inside_shift (d : ℤ) {a i : ℤ} {n : ℕ} :
    inside N (d+a) n i ↔ inside N a n (i-d) := by
  constructor
  · rintro ⟨j, hj, hk, he⟩
    exact ⟨j-d, by omega, by omega, he.sub_right d⟩
  · rintro ⟨j, hj, hk, he⟩
    exact ⟨d+j, by omega, by omega, by simpa using he.add_left d⟩

end
end Theory.KitaevStrict
