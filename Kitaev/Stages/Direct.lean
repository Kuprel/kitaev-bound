import Kitaev.Upper.PinForm

/-!
# Integer Gram tests without a vacuum coordinate

The local matrix of a change of frame has no distinguished null row.
Test its Gram approximation and diagonal margin directly, using the
same digit bounds and scale as in the pinned test.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict.Pin.Direct
open Finset KitaevPacking KitaevCheck

def cell (d : ℕ) (M : Table) (G : Rows) (i j : ℕ) : Bool :=
    mirror d G i j && (M i j == M j i) &&
    decide ((10000000000000000 * M i j - dot d (G.fwd i) (G.rev j) -
      (if i = j then (d : ℤ)*2500000000000000 else 0)).natAbs ≤ 2500000000000000)

def check (d : ℕ) (M : Table) (G : Rows) : Bool :=
  square d (cell d M G)

/-- Check consecutive strips of sixteen rows so each kernel reduction
can release its scratch space before the next one starts. -/
def strip (d : ℕ) (M : Table) (G : Rows) (b : ℕ) : Bool :=
  every (fun i => every (cell d M G (16*b+i)) d) 16

theorem of_strips {d : ℕ} {M : Table} {G : Rows}
    (h : ∀ b < (d+15)/16, strip d M G b = true) : check d M G = true := by
  rw [check,square_eq]
  intro i hi j hj
  have p := h (i/16) (by omega)
  rw [strip,every_eq] at p
  have q := every_eq.mp (p (i%16) (by omega)) j hj
  rwa [Nat.div_add_mod] at q

noncomputable section
variable {A : Type*} [CStarAlgebra A]

variable [PartialOrder A] [StarOrderedRing A]

private theorem pair (x y : A) {t b : ℝ} (h : |t| ≤ b) :
    0 ≤ (b • (star x*x) + t • (star x*y)) + (b • (star y*y) + t • (star y*x)) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have p := smul_nonneg (show 0 ≤ (b+t)/2 by linarith) (star_mul_self_nonneg (x+y))
  have q := smul_nonneg (show 0 ≤ (b-t)/2 by linarith) (star_mul_self_nonneg (x-y))
  apply (add_nonneg p q).trans_eq
  simp only [star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub]
  module

private theorem error {d : ℕ} {R : ℕ → ℕ → ℝ} {b : ℝ}
    (hs : ∀ i < d, ∀ j < d, R i j = R j i)
    (hr : ∀ i < d, ∀ j < d, |R i j| ≤ b) (x : ℕ → A) :
    0 ≤ ∑ i ∈ range d, ∑ j ∈ range d,
      ((if i = j then (d:ℝ)*b else 0) + R i j) • (star (x i)*x j) := by
  let D (i j : ℕ) := b • (star (x i)*x i) + R i j • (star (x i)*x j)
  have z : 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, (D i j + D j i) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    simp only [D,hs j (mem_range.mp hj) i (mem_range.mp hi)]
    exact pair _ _ (hr i (mem_range.mp hi) j (mem_range.mp hj))
  simp only [sum_add_distrib] at z
  rw [sum_comm (f:=fun i j => D j i), ← two_smul ℝ] at z
  have y : 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, D i j := by
    apply le_of_smul_le_smul_left _ (show (0:ℝ)<2 by norm_num)
    rwa [smul_zero]
  apply y.trans_eq
  refine sum_congr rfl fun i hi => ?_
  simp only [D,add_smul,ite_smul,zero_smul,sum_add_distrib,sum_const,card_range,
    sum_ite_eq,if_pos hi,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

private theorem gram (d : ℕ) (G : Rows) (x : ℕ → A) :
    0 ≤ ∑ i ∈ range d, ∑ j ∈ range d,
      (∑ k ∈ range d, (G.entry i k:ℝ) * (G.entry j k:ℝ)) • (star (x i)*x j) := by
  have z := sum_nonneg (s:=range d) fun k _ =>
    star_mul_self_nonneg (∑ i ∈ range d, (G.entry i k:ℝ) • x i)
  apply z.trans_eq
  simp only [star_sum,star_smul,star_trivial,Finset.sum_mul]
  simp only [Finset.mul_sum,
    smul_mul_smul_comm,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem checked_dot {d : ℕ} {G : Rows} (h : G.Valid d)
    (hd : 0 < d) (hu : d ≤ 2048) {i j : ℕ} (hi : i < d) (hj : j < d) :
    (dot d (G.fwd i) (G.rev j) : ℝ) =
      ∑ k ∈ range d, (G.entry i k : ℝ) * (G.entry j k : ℝ) := by
  have b (k : ℕ) (hk : k < d) : digit (G.rev j) k < 2*bias := by
    obtain ⟨a,c⟩ := h j hj (d-1-k) (by omega)
    rw [show d-1-(d-1-k) = k by omega] at c
    exact c ▸ a
  rw [dot_eq hd hu (fun k hk => (h i hi k hk).1) b,Int.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Int.cast_mul]
  simp only [Rows.entry,value, (h j hj k (mem_range.mp hk)).2]

theorem checked {d : ℕ} {M : Table} {G : Rows} (hd : 0 < d)
    (hu : d ≤ 2048) (h : check d M G = true) (x : ℕ → A) : 0 ≤ form d M x := by
  simp only [check,square_eq,cell,Bool.and_eq_true,mirror_eq,beq_iff_eq,decide_eq_true_eq] at h
  have hg : G.Valid d := fun i hi j hj => (h i hi j hj).1.1
  let R (i j : ℕ) := (10000000000000000:ℝ) * M i j -
    (∑ k ∈ range d, (G.entry i k:ℝ)*(G.entry j k:ℝ)) -
    (if i = j then (d:ℝ)*2500000000000000 else 0)
  have hs (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) : R i j = R j i := by
    simp only [R,(h i hi j hj).1.2,eq_comm (a:=i) (b:=j),
      mul_comm (G.entry i _:ℝ) (G.entry j _:ℝ)]
  have hr (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) : |R i j| ≤ 2500000000000000 := by
    have hh := (h i hi j hj).2
    unfold R
    rw [← checked_dot hg hd hu hi hj]
    have hc := Int.ofNat_le.mpr hh
    rw [Int.natCast_natAbs] at hc
    split_ifs at hc ⊢ <;> exact_mod_cast hc
  have z := add_nonneg (gram d G x) (error hs hr x)
  apply le_of_smul_le_smul_left _ (show (0:ℝ) < 10000000000000000 by norm_num)
  rw [smul_zero]
  apply z.trans_eq
  simp only [form,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← add_smul,smul_smul]
  unfold R
  congr 1
  ring

end
end Theory.KitaevStrict.Pin.Direct
