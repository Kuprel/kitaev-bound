import Kitaev.Upper.Complement

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Distance and summation on the periodic chain -/

open scoped Classical

theorem rd_exists (N : ℕ) (i : ℤ) :
    ∃ d : ℕ, ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = d :=
  ⟨i.natAbs,i,Int.ModEq.refl _,rfl⟩

def rd (N : ℕ) (i : ℤ) : ℕ := Nat.find (rd_exists N i)

variable {N : ℕ} {i j : ℤ}

theorem rd_repr (N : ℕ) (i : ℤ) :
    ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = rd N i := Nat.find_spec (rd_exists N i)

theorem rd_le (e : Int.ModEq N i j) : rd N i ≤ j.natAbs :=
  Nat.find_min' (rd_exists N i) ⟨j,e,rfl⟩

theorem rd_abs (N : ℕ) (i : ℤ) : rd N i ≤ i.natAbs := rd_le (Int.ModEq.refl _)

@[simp] theorem rd_zero (N : ℕ) : rd N 0 = 0 := Nat.eq_zero_of_le_zero (rd_abs ..)

theorem rd_mod_le (e : Int.ModEq N i j) : rd N i ≤ rd N j := by
  obtain ⟨k,hk,h⟩ := rd_repr N j
  exact (rd_le (e.trans hk)).trans_eq h

theorem rd_mod (e : Int.ModEq N i j) : rd N i = rd N j :=
  (rd_mod_le e).antisymm (rd_mod_le e.symm)

theorem rd_n (N : ℕ) (i : ℤ) : rd N (-i) ≤ rd N i := by
  obtain ⟨k,hk,h⟩ := rd_repr N i
  exact (rd_le hk.neg).trans_eq (by rw [Int.natAbs_neg,h])

@[simp] theorem rd_neg (N : ℕ) (i : ℤ) : rd N (-i) = rd N i :=
  (rd_n N i).antisymm (by simpa using rd_n N (-i))

theorem rd_symm (N : ℕ) (i j : ℤ) : rd N (i-j) = rd N (j-i) := by
  rw [← rd_neg _ (i-j),neg_sub]

theorem rd_add (N : ℕ) (i j : ℤ) : rd N (i+j) ≤ rd N i + rd N j := by
  obtain ⟨k,hk,h⟩ := rd_repr N i
  obtain ⟨l,hl,g⟩ := rd_repr N j
  exact (rd_le (hk.add hl)).trans ((Int.natAbs_add_le ..).trans_eq (by rw [h,g]))

theorem rd_tri (N : ℕ) (i j : ℤ) : rd N i ≤ rd N (i-j) + rd N j :=
  by simpa using rd_add N (i-j) j

theorem rd_lt [NeZero N] (i : ℤ) : rd N i < N := by
  obtain ⟨j,h,k,v⟩ := inside_full (N := N) (a := 0) (i := i)
  exact lt_of_le_of_lt (rd_le v) (by omega)

variable [NeZero N]

theorem rd_sum (i : ℤ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ j ∈ Finset.range N, f (rd N (i-j)) ≤ 2 * ∑ k ∈ Finset.range N, f k := by
  choose z hz ha using fun j : ℕ => rd_repr N (i-j)
  let m (j : ℕ) := (rd N (i-j),decide (0 ≤ z j))
  have inj : Set.InjOn m (Finset.range N : Set ℕ) := by
    intro j hj k hk he
    have t := congrArg Prod.fst he
    have v := congrArg Prod.snd he
    change rd N (i-j) = rd N (i-k) at t
    change decide (0 ≤ z j) = decide (0 ≤ z k) at v
    have c : z j = z k := by
      simp only [decide_eq_decide] at v
      have := ha j
      have := ha k
      omega
    have w := ((hz j).trans (c ▸ (hz k).symm)).sub_left i
    rw [sub_sub_cancel, sub_sub_cancel] at w
    have := Finset.mem_range.mp hj
    have := Finset.mem_range.mp hk
    have := mod_ident w (by omega) (by omega)
    omega
  have sub : Finset.image m (Finset.range N) ⊆ Finset.range N ×ˢ (Finset.univ : Finset Bool) := by
    intro a h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (rd_lt _),Finset.mem_univ _⟩
  calc
    _ = ∑ j ∈ Finset.image m (Finset.range N), f j.1 := (Finset.sum_image inj).symm
    _ ≤ ∑ j ∈ Finset.range N ×ˢ (Finset.univ : Finset Bool), f j.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hf _
    _ = _ := by rw [Finset.sum_product]; simp [← Finset.mul_sum]

theorem rd_sum_self (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ j ∈ Finset.range N, f (rd N j) ≤ 2 * ∑ k ∈ Finset.range N, f k := by
  simpa using rd_sum (N := N) 0 f hf

theorem rd_count (i : ℤ) (m : ℕ) :
    ((Finset.range N).filter (fun j : ℕ => rd N (i-j) ≤ m)).card ≤ 2 * (m+1) := by
  have hi := rd_sum (N := N) i (fun n => if n ≤ m then 1 else 0) (by intro n;split <;> norm_num)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hi
  have sub : (Finset.range N).filter (fun j => j ≤ m) ⊆ Finset.range (m+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  have l := Finset.card_le_card sub
  rw [Finset.card_range] at l
  exact (show _ ≤ 2 * ((Finset.range N).filter (fun j => j ≤ m)).card by exact_mod_cast hi).trans
    (Nat.mul_le_mul_left _ l)

theorem decay_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, 1/((k:ℝ)+1)^2) ≤ 2 := by
  have v (m : ℕ) : (∑ k ∈ Finset.range m, 1/((k:ℝ)+1)^2) ≤ 2-2/((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      apply (add_le_add_left ih _).trans
      field_simp
      nlinarith
  exact (v n).trans (sub_le_self _ (by positivity))

theorem decay_ring :
    (∑ j ∈ Finset.range N, 1/((rd N j:ℝ)+1)^2) ≤ 4 :=
  (rd_sum_self (fun n => 1/((n:ℝ)+1)^2) (fun _ => by positivity)).trans
    (by linarith [decay_sum N])

end
end Theory.KitaevStrict
