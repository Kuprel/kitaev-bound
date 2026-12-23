import Kitaev.Cut.Ops

/-! Where a run of sites is empty, the chain splits and the left part costs nothing. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {g : ℝ} {n : ℕ}

theorem msk_add {p : ℕ} (hp : p ≤ n) (k : ℕ) : msk n (p+k) = msk (n-p) k <<< p := by
  rw [msk, msk, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add, show 2^n = 2^p * 2^(n-p) by
    rw [← pow_add]; congr 1; omega, show 3*(2^p*2^k) = 2^p*(3*2^k) by ring, Nat.mul_mod_mul_left, mul_comm]

/-- Bonds beyond site `p` act on the word that starts at `p`. -/
theorem hh_split {p k : ℕ} (hp : p ≤ n) (φ : ℕ → ℝ)
    (h : k = 0 → ∀ u < 2^p, ∀ y < 2^(n-p), φ (u+2^p*y) ≠ 0 → sl (u+2^p*y) p = 1) :
    hh g n (p+k) φ = ∑ u ∈ range (2^p), hh g (n-p) k (fun y => φ (u+2^p*y)) := by
  rw [hh, show n = p+(n-p) by omega, split_pow]
  refine sum_congr rfl fun u hu => ?_
  rw [hh, show p+(n-p)-p = n-p by omega]
  refine sum_congr rfl fun y hy => ?_
  have hu := mem_range.1 hu
  have hy := mem_range.1 hy
  have x : (u+2^p*y) ^^^ msk (p+(n-p)) (p+k) = u+2^p*(y ^^^ msk (n-p) k) := by
    rw [msk_add (by omega), show p+(n-p)-p = n-p by omega]
    simpa using xor_mid (v := 0) hu hy (msk_lt (n-p) k)
  rw [x]
  by_cases f : φ (u+2^p*y) = 0
  · rw [f]; ring
  have s : sl (u+2^p*y) (p+k) = sl y k := by
    rcases k with _ | k
    · rw [add_zero, h rfl u hu y hy f, sl, if_pos rfl]
    · rw [sl, sl, if_neg (by omega), if_neg (by omega), sgnb, sgnb]
      by_cases kn : k < n-p
      · have := bit_mid (w := n-p) (v := 0) (j := k) hu hy kn
        rw [mul_zero, add_zero] at this
        rw [show p+(k+1)-1 = p+k by omega, this, Nat.add_sub_cancel]
      · have b1 : y.testBit k = false := Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have b2 : (u+2^p*y).testBit (p+k) = false := by
          rw [add_comm, Nat.testBit_two_pow_mul_add _ hu, if_neg (by omega), Nat.add_sub_cancel_left, b1]
        rw [show p+(k+1)-1 = p+k by omega, b2, Nat.add_sub_cancel, b1]
  rw [s]

/-- A bond whose flip leaves the support only has its diagonal part. -/
theorem hh_dead {k : ℕ} (φ : ℕ → ℝ) (h : ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n k) = 0) :
    hh g n k φ = ∑ x ∈ range (2^n), (g - sl x k)^2 * φ x^2 := by
  refine sum_congr rfl fun x hx => ?_
  by_cases f : φ x = 0
  · rw [f]; ring
  · rw [h x (mem_range.1 hx) f]; ring

/-- **The cut.** `φ` lives on words whose sites `i, …, i+r-1` are empty. -/
theorem cut {e : ℝ} (he : 0 < e) {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hn : i+r ≤ n) (φ : ℕ → ℝ)
    (h0 : ∀ x, φ x ≠ 0 → ∀ j < r, x.testBit (i+j) = false) :
    ∑ u ∈ range (2^(i+r)), En (1+e) (n-(i+r)) (fun y => φ (u+2^(i+r)*y)) + r*e^2 * ∑ x ∈ range (2^n), φ x^2 ≤
      En (1+e) n φ := by
  -- bonds that touch the run
  have dead : ∀ k, i ≤ k+1 → k < i+r → ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ msk n k) = 0 := by
    intro k k1 k2 x hx f
    by_contra f2
    -- site `max k i` belongs to the run and is flipped
    obtain ⟨j, hj, hjk⟩ : ∃ j < r, i+j = k ∨ i+j = k+1 := by
      by_cases c : i ≤ k
      · exact ⟨k-i, by omega, Or.inl (by omega)⟩
      · exact ⟨0, by omega, Or.inr (by omega)⟩
    have a := h0 _ f2 j hj
    rw [Nat.testBit_xor, h0 _ f j hj, msk, Nat.testBit_mod_two_pow, three_bit, decide_eq_true (by omega : i+j < n),
      decide_eq_true hjk] at a
    simp at a
  have one : ∀ k, i+1 ≤ k → k ≤ i+r → ∀ x, φ x ≠ 0 → sl x k = 1 := by
    intro k k1 k2 x f
    rw [sl, if_neg (by omega), sgnb]
    have := h0 x f (k-1-i) (by omega)
    rw [show i+(k-1-i) = k-1 by omega] at this
    rw [this]; rfl
  -- the left part
  have left : e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ ∑ k ∈ range (i-1), hh (1+e) n k φ + hh (1+e) n (i-1) φ := by
    have s := soft_left (g := 1+e) (n := n) (c := i-1) (by omega) (Λ := 1) Sy.one (fun _ _ => Commute.one_left _)
      (fun _ _ => Commute.one_left _) φ
    rw [hh_dead φ (dead (i-1) (by omega) (by omega))]
    have t : ∑ x ∈ range (2^n), (e^2 * φ x^2 + (φ x^2 + φ x^2 - 2*(sl x (i-1) * φ x * φ x))) ≤
        ∑ x ∈ range (2^n), (1+e - sl x (i-1))^2 * φ x^2 := by
      refine sum_le_sum fun x _ => ?_
      rcases sl_sq x (i-1) with h | h <;> rw [h] <;> nlinarith [sq_nonneg (φ x), mul_nonneg he.le (sq_nonneg (φ x))]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at t
    have s : 0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (i-1), hh (1+e) n k φ + ∑ x ∈ range (2^n), φ x^2 -
        2 * ∑ x ∈ range (2^n), sl x (i-1) * φ x * φ x := s
    linarith
  -- the run itself
  have mid : (r*e^2) * ∑ x ∈ range (2^n), φ x^2 ≤ ∑ k ∈ range r, hh (1+e) n (i+k) φ := by
    have : ∀ k ∈ range r, e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ hh (1+e) n (i+k) φ := by
      intro k hk
      have hk := mem_range.1 hk
      rw [hh_dead φ (dead (i+k) (by omega) (by omega)), mul_sum]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ he.le (by linarith [sl_le x (i+k)]) 2
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the right part
  have right : ∑ k ∈ range (n-(i+r)+1), hh (1+e) n (i+r+k) φ =
      ∑ u ∈ range (2^(i+r)), ∑ k ∈ range (n-(i+r)+1), hh (1+e) (n-(i+r)) k (fun y => φ (u+2^(i+r)*y)) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hh_split hn φ fun _ u _ y _ f => one (i+r) (by omega) le_rfl _ f
  have norm : ∑ x ∈ range (2^n), φ x^2 = ∑ u ∈ range (2^(i+r)), ∑ y ∈ range (2^(n-(i+r))), φ (u+2^(i+r)*y)^2 := by
    conv_lhs => rw [show n = i+r+(n-(i+r)) by omega, split_pow]
  have all : ∑ k ∈ range (n+1), hh (1+e) n k φ = ∑ k ∈ range (i-1), hh (1+e) n k φ + hh (1+e) n (i-1) φ +
      ∑ k ∈ range r, hh (1+e) n (i+k) φ + ∑ k ∈ range (n-(i+r)+1), hh (1+e) n (i+r+k) φ := by
    rw [show n+1 = (i-1+1)+r+(n-(i+r)+1) by omega, sum_range_add, sum_range_add, sum_range_succ, show i-1+1 = i by omega]
  simp only [En, sum_add_distrib]
  rw [← norm, ← right, all]
  have : 0 ≤ e^2 * ∑ x ∈ range (2^n), φ x^2 := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

end
end Theory.KitaevCut.Window
