import Kitaev.Upper.Shift

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Products of commuting translates of a projection -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

structure Cells (T : Shift N A) where
  e : ℤ → A
  proj : ∀ i : ℤ, IsStarProjection (e i)
  com : ∀ i j, Commute (e i) (e j)
  shift : ∀ i j, T.t i (e j) = e (i+j)

namespace Cells

variable (C : Cells T)

def V (i : ℤ) : ℕ → A
  | 0 => 1
  | n+1 => V i n * C.e (i+n)

@[simp] theorem V0 (i : ℤ) : C.V i 0 = 1 := rfl
@[simp] theorem V1 (i : ℤ) : C.V i 1 = C.e i := by simp [V]
theorem VS (i : ℤ) (n : ℕ) : C.V i (n+1) = C.V i n * C.e (i+n) := rfl

theorem Vadd (i : ℤ) (n m : ℕ) : C.V i (n+m) = C.V i n * C.V (i+n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, VS, ih, C.VS (i+n), Nat.cast_add, add_assoc, mul_assoc]

theorem VF (i : ℤ) (n : ℕ) : C.V i (n+1) = C.e i * C.V (i+1) n := by
  rw [Nat.add_comm, Vadd, V1, Nat.cast_one]

theorem period {i j : ℤ} (h : Int.ModEq N i j) : C.e i = C.e j := by
  simpa [C.shift] using T.period h (C.e 0)

theorem shiftV (d i : ℤ) (n : ℕ) : T.t d (C.V i n) = C.V (d+i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [VS, map_mul, ih, shift, C.VS (d+i), add_assoc]

theorem Vcom {x : A} {i : ℤ} {n : ℕ}
    (h : ∀ j : ℤ, i ≤ j → j < i+n → Commute (C.e j) x) :
    Commute (C.V i n) x := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact (ih (fun j hj hk => h j hj (by omega))).mul_left (h (i+n) (by omega) (by omega))

theorem comV (i : ℤ) (n : ℕ) (j : ℤ) : Commute (C.V i n) (C.e j) :=
  C.Vcom (fun k _ _ => C.com k j)

theorem comVV (i : ℤ) (n : ℕ) (j : ℤ) (m : ℕ) : Commute (C.V i n) (C.V j m) :=
  C.Vcom (fun _ _ _ => (C.comV _ _ _).symm)

theorem vP (i : ℤ) (n : ℕ) : IsStarProjection (C.V i n) := by
  induction n with
  | zero => exact .one _
  | succ n ih => exact ih.mul (C.proj _) (C.comV ..)

theorem absorb {i j : ℤ} {n : ℕ} (ha : i ≤ j) (hb : j < i+n) :
    C.V i n * C.e j = C.V i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [VS, mul_assoc]
    by_cases h : j = i+n
    · rw [h, pm (C.proj _)]
    · rw [(C.com _ j).eq, ← mul_assoc, ih (by omega)]

theorem absorb_mod {i j : ℤ} {n : ℕ} (h : inside N i n j) :
    C.V i n * C.e j = C.V i n := by
  obtain ⟨k,hk,hk',he⟩ := h
  rw [C.period he, C.absorb hk hk']

theorem absorbV {i j : ℤ} {n m : ℕ}
    (h : ∀ k : ℤ, j ≤ k → k < j+m → inside N i n k) :
    C.V i n * C.V j m = C.V i n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [VS, ← mul_assoc, ih (fun k hk hk' => h k hk (by omega)),
      C.absorb_mod (h _ (by omega) (by omega))]

theorem v_full_unique [NeZero N] {i j : ℤ} {n m : ℕ} (hn : N ≤ n) (hm : N ≤ m) :
    C.V i n = C.V j m := by
  have h (a : ℤ) (b : ℤ) (u v : ℕ) (hu : N ≤ u) : C.V a u * C.V b v = C.V a u :=
    C.absorbV fun k _ _ => inside_mono (a := a) le_rfl (by omega) inside_full
  exact (h i j n m hn).symm.trans ((C.comVV ..).eq.trans (h j i m n hm))

def vac := C.V 0 N

theorem vP_all : IsStarProjection C.vac := C.vP 0 N

theorem v_full [NeZero N] (i : ℤ) {n : ℕ} (hn : N ≤ n) : C.V i n = C.vac :=
  C.v_full_unique hn le_rfl

@[simp] theorem svac [NeZero N] (i : ℤ) : T.t i C.vac = C.vac := by
  rw [vac, shiftV]
  exact C.v_full_unique le_rfl le_rfl

variable [PartialOrder A] [StarOrderedRing A]

theorem v_le {i j : ℤ} {n m : ℕ} (a : i ≤ j) (b : j+m ≤ i+n) :
    C.V i n ≤ C.V j m :=
  same_le (C.vP ..) (C.vP ..) (C.absorbV fun _ hk hl => inside_of (a.trans hk) (hl.trans_le b))

theorem v_le_e {i j : ℤ} {n : ℕ} (a : i ≤ j) (b : j < i+n) :
    C.V i n ≤ C.e j :=
  same_le (C.vP ..) (C.proj _) (C.absorb a b)

theorem vac_le [NeZero N] (i : ℤ) (n : ℕ) : C.vac ≤ C.V i n :=
  same_le C.vP_all (C.vP ..) (C.absorbV fun _ _ _ => inside_full)

end Cells

end
end Theory.KitaevStrict
