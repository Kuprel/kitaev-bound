import Terms

/-! Bounds that prevent carries between the fields of a tested row. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset

variable {m i j : ℕ} {p : Layout} {w : Witness} {a : Endpoint} {t : ℤ}

theorem times_bound (ht : 0 ≤ t) (ht' : t ≤ 50000) (k i : ℕ) :
    (times t k i).natAbs ≤ 100000 := by
  unfold times
  rcases phase_choice k i with h|h <;> rcases phase_choice (k-1) i with h'|h' <;>
    rw [h, h'] <;> split <;> simp only [mul_one, mul_neg] <;> omega

theorem prod_bound (ht : 0 ≤ t) (ht' : t ≤ 50000) (h : Fixed m w)
    (hi : i < 2^m) (hj : j < 2^m) (k z : ℕ) :
    (times t k z * val (w.d i) j).natAbs ≤ 100000*bias := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (times_bound ht ht' _ _) ((h.d _ hi).bound hj)

theorem raw_bound (hm : 2 ≤ m) (hm' : m ≤ 13) (ht : 0 ≤ t) (ht' : t ≤ 50000)
    (hp : layoutTest m p = true) (h : Fixed m w)
    (hb : ∀ k < 2^(m-1), Good (2^(m-1)) (a.b k)) (hi : i < 2^m) (hj : j < 2^m) :
    (raw m w a t i j).natAbs ≤ 4000000*bias := by
  have ha : 1 ≤ m := by omega
  have ht1 : 1 < m := hm
  have hl : (leftRow m t w.d i j).natAbs ≤ 14*(100000*bias) := by
    unfold leftRow
    refine le_trans (Int.natAbs_add_le _ _) ?_
    rw [show 14 = 13+1 by decide, Nat.succ_mul]
    refine Nat.add_le_add (le_trans (Int.natAbs_sum_le _ _)
      (le_trans (sum_bound ?_) (Nat.mul_le_mul_right _ hm'))) (prod_bound ht ht' h hi hj _ _)
    exact fun k hk => prod_bound ht ht' h (turnBound hp hk hi) hj _ _
  have hr : (rightRow m t w.d i j).natAbs ≤ 14*(100000*bias) := by
    unfold rightRow
    refine le_trans (Int.natAbs_add_le _ _) ?_
    rw [show 14 = 13+1 by decide, Nat.succ_mul]
    refine Nat.add_le_add (le_trans (Int.natAbs_sum_le _ _)
      (le_trans (sum_bound ?_) (Nat.mul_le_mul_right _ hm'))) (prod_bound ht ht' h hi hj _ _)
    exact fun k hk => prod_bound ht ht' h hi (turnBound hp hk hj) _ _
  have hf : (flow m a.b i j).natAbs ≤ 2*bias := by
    have := rep_bound hb i j
    have := (hb _ (div_lt ha hi)).bound (div_lt ha hj)
    unfold flow
    split <;> split <;> omega
  have hx : (insert w.s i j).natAbs ≤ 2*bias := by
    have hh (k : ℕ) (hk : k < 2^m) : flip (k/2) < 2^(m-1) := by
      rw [← div_turn]
      exact div_lt ha (turnBound hp ht1 hk)
    have := (h.s _ (hh i hi)).bound (div_lt ha hj)
    have := (h.s _ (div_lt ha hi)).bound (hh j hj)
    unfold insert
    split <;> omega
  have hy : (t * sg i * insert w.s i j).natAbs ≤ 50000*(2*bias) := by
    rw [Int.natAbs_mul]
    apply Nat.mul_le_mul _ hx
    unfold sg
    split <;> simp <;> omega
  have hz : (200000 * flow m a.b i j).natAbs ≤ 200000*(2*bias) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ hf
  have hd : (200000+reserve : ℤ).natAbs ≤ bias := by decide
  unfold raw
  split <;> omega

theorem residual (hm : 2 ≤ m) (hm' : m ≤ 13) (ht : 0 ≤ t) (ht' : t ≤ 50000)
    (hp : layoutTest m p = true) (hw : every (witnessRow m p w) (2^m) = true)
    (hg : a.g.valid (2^m) = true) (he : every (endpointRow m p w a t) (2^m) = true)
    (hi : i < 2^m) (hj : j < 2^m) :
    (scale * raw m w a t i j - gram (2^m) a.g i j).natAbs ≤ tol := by
  have hd : 2^m ≤ 8192 := Nat.pow_le_pow_right (by decide) hm'
  have h := fixed (by omega) hw
  have hb := endpoint_good (by omega) he
  have hr := every_spec.mp he i hi
  rw [endpointRow, Bool.and_eq_true] at hr
  have hz := hr.2
  rw [terms_eq hm hp h hb hi, product_eq hd hg hi, ← enc_mul, ← enc_sub] at hz
  refine near_spec hz ?_ j hj
  intro k hk
  have hx := Nat.mul_le_mul_left scale.natAbs (raw_bound hm hm' ht ht' hp h hb hi hk)
  rw [← Int.natAbs_mul] at hx
  have hy := le_trans (gram_bound hg hi hk) (Nat.mul_le_mul_right _ hd)
  have : scale.natAbs * (4000000*bias) + 8192*(bias*bias) + tol < radix := by decide
  omega

end Theory.KitaevBatch
