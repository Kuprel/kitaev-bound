import Kitaev.Gap.Ends

/-! Where a run of sites is empty, the chain splits and the left part costs nothing. An empty run
with even count is a run of zero bits. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section
variable {g : ℝ} {n : ℕ}

theorem ss_split {p u y k : ℕ} (hu : u < 2^p) (h : 1 ≤ k) : ss (u+2^p*y) (p+k) = ss y k := by
  rw [ss, ss, sgnb_high hu (by omega), sgnb_high hu (by omega), show p+k-1-p = k-1 by omega,
      Nat.add_sub_cancel_left]

/-- Bonds beyond spin `p` act on the word that starts at `p`. -/
theorem hh_split {p k : ℕ} (hp : p ≤ n) (φ : ℕ → ℝ)
    (h : k = 0 → ∀ u < 2^p, ∀ y < 2^(n-p), φ (u+2^p*y) ≠ 0 → sl (u+2^p*y) p = 1) :
    hh g n (p+k) φ = ∑ u ∈ range (2^p), hh g (n-p) k (fun y => φ (u+2^p*y)) := by
  rw [hh, show n = p+(n-p) by omega, split_pow]
  refine sum_congr rfl fun u hu => ?_
  rw [hh, show p+(n-p)-p = n-p by omega]
  refine sum_congr rfl fun y hy => ?_
  have hu := mem_range.1 hu
  have x : (u+2^p*y) ^^^ ((2:ℕ) <<< (p+k)) = u+2^p*(y ^^^ ((2:ℕ) <<< k)) := by
    rw [xor_high hu (by omega), two_shl, show p+k+1-p = k+1 by omega]
  rw [x]
  by_cases f : φ (u+2^p*y) = 0
  · rw [f]; ring
  have s : sl (u+2^p*y) (p+k) = sl y k := by
    rcases k with _ | k
    · rw [add_zero, h rfl u hu y (mem_range.1 hy) f, sl, if_pos rfl]
    · rw [sl, sl, if_neg (by omega), if_neg (by omega), ss_split hu (by omega)]
  rw [s]

/-- A bond whose flip leaves the support only has its diagonal part. -/
theorem hh_dead {k : ℕ} (φ : ℕ → ℝ) (h : ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ ((2:ℕ) <<< k)) = 0) :
    hh g n k φ = ∑ x ∈ range (2^n), (g - sl x k)^2 * φ x^2 := by
  refine sum_congr rfl fun x hx => ?_
  by_cases f : φ x = 0
  · rw [f]; ring
  · rw [h x (mem_range.1 hx) f]; ring

/-- **The cut.** `φ` lives on words whose spins `i, …, i+r` are up: `r` empty sites. -/
theorem cut {e : ℝ} (he : 0 ≤ e) {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hn : i+r+1 < n) (φ : ℕ → ℝ)
    (h0 : ∀ x, φ x ≠ 0 → ∀ j ≤ r, x.testBit (i+j) = false) :
    ∑ u ∈ range (2^(i+r)), En (1+e) (n-(i+r)) (fun y => φ (u+2^(i+r)*y))
    + r*e^2 * ∑ x ∈ range (2^n), φ x^2 ≤
      En (1+e) n φ := by
  have b0 : ∀ x, φ x ≠ 0 → ∀ j, i ≤ j → j ≤ i+r → sgnb x j = 1 := by
    intro x f j h1 h2
    rw [sgnb]
    have := h0 x f (j-i) (by omega)
    rw [show i+(j-i) = j by omega] at this
    rw [this]; rfl
  -- bonds that touch the run
  have dead : ∀ k, i ≤ k+1 → k < i+r → ∀ x < 2^n, φ x ≠ 0 → φ (x ^^^ ((2:ℕ) <<< k)) = 0 := by
    intro k k1 k2 x _ f
    by_contra f2
    have a := b0 _ f2 (k+1) k1 (by omega)
    rw [sgnb_flip, if_pos rfl, b0 _ f (k+1) k1 (by omega)] at a
    norm_num at a
  have one : ∀ k, i+1 ≤ k → k ≤ i+r → ∀ x, φ x ≠ 0 → sl x k = 1 := by
    intro k k1 k2 x f
    rw [sl, if_neg (by omega), ss, b0 x f (k-1) (by omega) (by omega), b0 x f k (by omega) k2,
        mul_one]
  -- the left part
  have left : e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ ∑ k ∈ range (i-1),
      hh (1+e) n k φ + hh (1+e) n (i-1) φ := by
    rw [hh_dead φ (dead (i-1) (by omega) (by omega))]
    exact left_low he (by omega) φ
  -- the run itself
  have mid : (r*e^2) * ∑ x ∈ range (2^n), φ x^2 ≤ ∑ k ∈ range r, hh (1+e) n (i+k) φ := by
    have : ∀ k ∈ range r, e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ hh (1+e) n (i+k) φ := by
      intro k hk
      have hk := mem_range.1 hk
      rw [hh_dead φ (dead (i+k) (by omega) (by omega)), mul_sum]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ he (by linarith [sl_le x (i+k)]) 2
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the right part
  have right : ∑ k ∈ range (n-(i+r)-1), hh (1+e) n (i+r+k) φ =
      ∑ u ∈ range (2^(i+r)), ∑ k ∈ range (n-(i+r)-1), hh (1+e) (n-(i+r)) k
          (fun y => φ (u+2^(i+r)*y)) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hh_split (by omega) φ fun _ u _ y _ f =>
        one (i+r) (by omega) le_rfl _ f
  have norm : ∀ f : ℕ → ℝ, ∑ x ∈ range (2^n), f x = ∑ u ∈ range (2^(i+r)),
      ∑ y ∈ range (2^(n-(i+r))), f (u+2^(i+r)*y) := fun f => by
    conv_lhs => rw [show n = i+r+(n-(i+r)) by omega, split_pow]
  have last : ∑ x ∈ range (2^n), (1+e - sl x (n-1))^2 * φ x^2 = ∑ u ∈ range (2^(i+r)),
      ∑ y ∈ range (2^(n-(i+r))),
      (1+e - sl y (n-(i+r)-1))^2 * φ (u+2^(i+r)*y)^2 := by
    rw [norm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun y _ => ?_
    have : sl (u+2^(i+r)*y) (n-1) = sl y (n-(i+r)-1) := by
      rw [sl, sl, if_neg (by omega), if_neg (by omega), show n-1 = i+r+(n-(i+r)-1) by omega,
          ss_split (mem_range.1 hu) (by omega)]
    rw [this]
  have all : ∑ k ∈ range (n-1), hh (1+e) n k φ = ∑ k ∈ range (i-1),
      hh (1+e) n k φ + hh (1+e) n (i-1) φ +
      ∑ k ∈ range r, hh (1+e) n (i+k) φ + ∑ k ∈ range (n-(i+r)-1), hh (1+e) n (i+r+k) φ := by
    rw [show n-1 = (i-1+1)+r+(n-(i+r)-1) by omega, sum_range_add, sum_range_add, sum_range_succ,
        show i-1+1 = i by omega]
  have pos : 0 ≤ e^2 * ∑ x ∈ range (2^n), φ x^2 :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [En, sum_add_distrib]
  rw [← right, ← last, all]
  linarith

end
end Theory.KitaevGap.Window
