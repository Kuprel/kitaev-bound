import Kitaev.Upper.LocalFlow

/-!
# Exponential weights at a prescribed length scale

A crossing centered at distance ρ propagates by at most m+1+n−ρ
at a cut of radius m. Summing the resulting geometric series keeps
the dependence on the individual distances.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW
set_option autoImplicit false
noncomputable section

open Real Finset

variable {q : ℝ} {m n : ℕ}

/-- The fixed-scale argument only needs the special case q ≥ 1. -/
theorem fixedScale (hq : 1 ≤ q) : 1/8 ≤ q := by linarith

def expWeight (hq : 1/8 ≤ q) : Weight where
  w n := exp (n/(1300*q))
  lo n := one_le_exp_iff.mpr (by
    have : 0 < q := by linarith
    positivity)
  mono := by
    intro i j h
    have : 0 < q := by linarith
    simp only [exp_le_exp]
    gcongr
  mul i j := by rw [Nat.cast_add,add_div,exp_add]

theorem ew_zero (hq : 1/8 ≤ q) : (expWeight hq).w 0 = 1 := by simp [expWeight]

theorem ew_add (hq : 1/8 ≤ q) (i j : ℕ) :
    (expWeight hq).w (i+j) = (expWeight hq).w i * (expWeight hq).w j := by
  simp only [expWeight,Nat.cast_add,add_div,exp_add]

def crossCost (q : ℝ) (n : ℕ) := (1300*q+1)*(exp (2*n/(1300*q))-1)
def fullCost (q : ℝ) (m n : ℕ) := (m:ℝ)+n+1+1300*q

theorem cross_nn (hq : 1/8 ≤ q) (n : ℕ) : 0 ≤ crossCost q n := by
  have : 0 < q := by linarith
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))

theorem cross_grow (hq : 1/8 ≤ q) (n : ℕ) (hn : 15 ≤ n) :
    crossCost q (n+15) ≤ 4*crossCost q n := by
  have p : 0 < q := by linarith
  have e : exp (30/(1300*q)) ≤ 2 := by
    rw [← le_log_iff_exp_le (by norm_num)]
    apply le_trans _ (le_of_lt log_two_gt_d9)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have f : exp (30/(1300*q)) ≤ exp (2*n/(1300*q)) := by
    have v : (15:ℝ) ≤ n := by exact_mod_cast hn
    rw [exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  unfold crossCost
  rw [show 2*↑(n+15:ℕ)/(1300*q)=2*(n:ℝ)/(1300*q)+30/(1300*q) by push_cast;ring,
    exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : 1 ≤ exp (2*n/(1300*q)) := one_le_exp_iff.mpr (by positivity)
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr a)]

theorem full_nn (hq : 1/8 ≤ q) (m n : ℕ) : 0 ≤ fullCost q m n := by
  have : 0 < q := by linarith
  unfold fullCost; positivity

theorem full_grow (hq : 1/8 ≤ q) (m n : ℕ) (_hn : 15 ≤ n) :
    fullCost q m (n+15) ≤ 4*fullCost q m n := by
  unfold fullCost
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) n]

private theorem ew_step (hq : 1/8 ≤ q) (j : ℕ) :
    (1300*q+1)*(expWeight hq).w j ≤ (1300*q)*(expWeight hq).w (j+1) := by
  have p : 0 < q := by linarith
  rw [ew_add,mul_comm ((expWeight hq).w j),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ((expWeight hq).pos _).le
  change _ ≤ 1300*q*exp (↑(1:ℕ)/(1300*q))
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  exact le_of_eq (by field_simp;ring)

theorem ew_sum (hq : 1/8 ≤ q) (d : ℕ) :
    ∑ j ∈ range d, (expWeight hq).w (j+1) ≤ (1300*q+1)*((expWeight hq).w d - 1) := by
  induction d with
  | zero => simp [ew_zero]
  | succ d ih =>
    rw [sum_range_succ]
    linarith [ew_step hq d]

theorem ew_inv_sum (hq : 1/8 ≤ q) (d : ℕ) :
    ∑ j ∈ range d, 1/(expWeight hq).w (j+1) ≤ 1300*q := by
  have p : 0 < q := by linarith
  have h : ∑ j ∈ range d, 1/(expWeight hq).w (j+1) ≤
      1300*q-1300*q/(expWeight hq).w d := by
    induction d with
    | zero => simp [ew_zero]
    | succ d ih =>
      rw [sum_range_succ]
      have b := (div_le_div_iff₀ ((expWeight hq).pos (d+1))
        ((expWeight hq).pos d)).mpr (ew_step hq d)
      rw [add_div] at b
      linarith
  exact h.trans (sub_le_self _ (div_nonneg (by positivity) ((expWeight hq).pos _).le))

def crossing (hq : 1/8 ≤ q) (m n r : ℕ) :=
  if m < r+n ∧ r ≤ m+n then (expWeight hq).w (m+n-r+1) else 0

theorem crossing_sum (hq : 1/8 ≤ q) (N m n : ℕ) [NeZero N] :
    ∑ j ∈ range N, crossing hq m n (rd N j) ≤ 2*crossCost q n := by
  apply (rd_sum_self (crossing hq m n) (fun _ => by
    unfold crossing; split; exact ((expWeight hq).pos _).le; exact le_rfl)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let a := (range N).filter fun r => m < r+n ∧ r ≤ m+n
  let b (r : ℕ) := m+n-r
  let g (r : ℕ) := (expWeight hq).w (r+1)
  have u : Set.InjOn b (↑a) := by
    intro i hi j hj e
    have y := (mem_filter.mp hi).2
    have z := (mem_filter.mp hj).2
    unfold b at e
    omega
  have h : a.image b ⊆ range (2*n) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hi).2
    rw [Finset.mem_range]
    unfold b;omega
  unfold crossing
  rw [← sum_filter]
  change ∑ i ∈ a, g (b i) ≤ _
  rw [← sum_image (f:=g) u]
  apply (sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => ((expWeight hq).pos _).le)).trans
  apply (ew_sum hq (2*n)).trans_eq
  simp only [expWeight,crossCost,Nat.cast_mul,Nat.cast_ofNat]

def meeting (hq : 1/8 ≤ q) (m n r : ℕ) := 1/(expWeight hq).w (r-(m+n))

theorem meeting_sum (hq : 1/8 ≤ q) (N m n : ℕ) [NeZero N] :
    ∑ j ∈ range N, meeting hq m n (rd N j) ≤ 2*fullCost q m n := by
  have z (i : ℕ) : 0 ≤ meeting hq m n i := div_nonneg zero_le_one ((expWeight hq).pos _).le
  apply (rd_sum_self _ z).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (show N ≤ m+n+1+N by omega))
    (fun i _ _ => z i)).trans
  rw [sum_range_add]
  have a : (∑ i ∈ range (m+n+1), meeting hq m n i) = (m:ℝ)+n+1 := by
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => by
      have := mem_range.mp hi
      rw [meeting,Nat.sub_eq_zero_of_le (by omega),ew_zero,div_one])]
    simp
  rw [a]
  apply add_le_add le_rfl
  apply le_trans _ (ew_inv_sum hq N)
  exact le_of_eq (sum_congr rfl (fun i _ => by rw [meeting,show m+n+1+i-(m+n)=i+1 by omega]))

end
end Theory.KitaevStrict.JW
