import Fields
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Whole-row verification of a Gram matrix. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset

variable {d i j : ℕ} {a : Columns}

noncomputable def Columns.width (a : Columns) := a.fold (fun _ => 1)
noncomputable def Columns.col : Columns → ℕ → ℕ
  | .one x, _ => x
  | .pair l r, k => if k < l.width then l.col k else r.col (k-l.width)

theorem Columns.fold_sum (a : Columns) (f : ℕ → ℕ) :
    a.fold f = ∑ k ∈ range a.width, f (a.col k) := by
  induction a with
  | one x =>
    change f x = ∑ k ∈ range 1, f ((Columns.one x).col k)
    simp [col]
  | pair l r hl hr =>
    change l.fold f + r.fold f = ∑ k ∈ range (l.width+r.width), f ((l.pair r).col k)
    rw [hl, hr, sum_range_add]
    congr 1
    · exact sum_congr rfl fun k hk => by rw [col, if_pos (mem_range.mp hk)]
    · exact sum_congr rfl fun k _ => by rw [col, if_neg (by omega), Nat.add_sub_cancel_left]

theorem Columns.spec (h : a.valid d = true) :
    a.width = d ∧ ∀ k < d, fits d bias (a.col k) = true := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  have hw : a.width = d := h.1
  refine ⟨hw, ?_⟩
  have hv := h.2
  rw [Columns.fold_sum, hw] at hv
  intro k hk
  have hh := single_le_sum (fun i (_ : i ∈ range d) =>
    Nat.zero_le (if fits d bias (a.col i) then 0 else 1)) (mem_range.mpr hk)
  rw [hv] at hh
  split at hh
  · assumption
  · omega

theorem Columns.eval (h : a.valid d = true) (f : ℕ → ℕ) :
    a.fold f = ∑ k ∈ range d, f (a.col k) := by rw [fold_sum, (spec h).1]

theorem enc_sum (d e : ℕ) (f : ℕ → ℕ → ℤ) :
    enc d (fun j => ∑ k ∈ range e, f k j) = ∑ k ∈ range e, enc d (f k) := by
  unfold enc
  simp only [sum_mul]
  rw [sum_comm]

theorem sum_bound {c : ℕ} {f : ℕ → ℕ} (h : ∀ k < d, f k ≤ c) :
    ∑ k ∈ range d, f k ≤ d*c := by
  simpa using (sum_le_sum (f := f) (g := fun _ => c)
    (fun k (hk : k ∈ range d) => h k (mem_range.mp hk)))

theorem field_sum (hd : d ≤ 8192) (h : a.valid d = true) (hi : i < d) :
    field (a.fold id) i = ∑ k ∈ range d, field (a.col k) i := by
  let f (j : ℕ) := ∑ k ∈ range d, field (a.col k) j
  have hh : d * (2*bias) < radix := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ hd) (by decide)
  have hf (j : ℕ) (hj : j < d) : f j < radix :=
    lt_of_le_of_lt (sum_bound fun k hk => Nat.le_of_lt ((good ((Columns.spec h).2 k hk)).2 j hj)) hh
  have hl : a.fold id < powR d := by
    rw [Columns.eval h]
    have hh' : d*(2*bias-1) < radix := lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hh
    apply lt_of_le_of_lt _ (const_lt d hh')
    rw [mul_assoc]
    apply sum_bound
    intro k hk
    have ht := beq_iff_eq.mp ((Columns.spec h).2 k hk)
    exact ht ▸ Nat.and_le_right
  have he : enc d (fun j => (field (a.fold id) j : ℤ) - (f j : ℤ)) = 0 := by
    rw [enc_sub, enc_fields hl]
    have he' : enc d (fun j => (f j : ℤ)) = (a.fold id : ℤ) := by
      unfold f
      simp only [Nat.cast_sum]
      rw [enc_sum d d (fun k j => (field (a.col k) j : ℤ)), Columns.eval h, Nat.cast_sum]
      exact sum_congr rfl fun k hk => enc_fields (good ((Columns.spec h).2 _ (mem_range.mp hk))).1
    rw [he', sub_self]
  have hb : ∀ j < d, ((field (a.fold id) j : ℤ) - (f j : ℤ)).natAbs < radix := by
    intro j hj
    have := hf j hj
    have := field_lt (a.fold id) j
    omega
  have hv := enc_zero hb he i hi
  exact Int.ofNat_inj.mp (sub_eq_zero.mp hv)

noncomputable def gram (d : ℕ) (a : Columns) (i j : ℕ) : ℤ :=
    ∑ k ∈ range d, val (a.col k) i * val (a.col k) j

theorem product_eq (hd : d ≤ 8192) (h : a.valid d = true) (hi : i < d) :
    product d a i = enc d (gram d a i) := by
  have he : enc d (gram d a i) =
      ∑ k ∈ range d, val (a.col k) i * decode d (a.col k) := by
    unfold gram
    rw [enc_sum d d (fun k j => val (a.col k) i * val (a.col k) j)]
    refine sum_congr rfl fun k hk => ?_
    rw [enc_mul, decode_eq (good ((Columns.spec h).2 _ (mem_range.mp hk))).1]
  rw [he, product]
  change (↑(a.fold (fun x => field x i * x)) : ℤ) -
    ↑(bias*(a.fold id + field (a.fold id) i * ones d)) + ↑(d*bias*bias*ones d) = _
  rw [field_sum hd h hi, Columns.eval h, Columns.eval h]
  simp only [id, val, decode, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, sub_mul, mul_sub,
    sum_sub_distrib, sum_const, ← sum_mul, ← mul_sum, card_range, nsmul_eq_mul]
  ring

theorem gram_bound (h : a.valid d = true) (hi : i < d) (hj : j < d) :
    (gram d a i j).natAbs ≤ d*(bias*bias) := by
  apply le_trans (Int.natAbs_sum_le _ _) (sum_bound ?_)
  intro k hk
  have hg := good ((Columns.spec h).2 k hk)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hg.bound hi) (hg.bound hj)

end Theory.KitaevBatch
