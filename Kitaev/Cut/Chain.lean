import Kitaev.Cut.Ham
import Kitaev.Cut.Cube
import Kitaev.Cut.Local

/-! The square of the signed charge as a sum of bond terms over words `x < 2^n`. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset Matrix
noncomputable section

/-- `L_{k-1}`, with `L_{-1} = 1`. -/
def sl (x k : ℕ) : ℝ := if k = 0 then 1 else sgnb x (k-1)
/-- The flip of bond `k`: bits `k`, `k+1` as far as they exist. -/
def msk (n k : ℕ) : ℕ := (3 <<< k) % 2^n

theorem msk_lt (n k : ℕ) : msk n k < 2^n := Nat.mod_lt _ (by positivity)

/-- Bond `k` of the chain with `n` bits, `k = 0, …, n`. -/
def hh (g : ℝ) (n k : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (2^n), ((g - sl x k)^2 * φ x^2 - 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k)))

def En (g : ℝ) (n : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (n+1), hh g n k φ

theorem hh_eq {g : ℝ} {n k : ℕ} (h1 : 1 ≤ k) (h2 : k+1 < n) (φ : ℕ → ℝ) : hh g n k φ = hk g n k φ := by
  have s : ∀ x, sl x k = sgnb x (k-1) := fun x => if_neg (by omega)
  simp only [hh, hk, s, msk, Nat.mod_eq_of_lt (three_lt h2)]
  norm_num

/-- Words and configurations. -/
def wd : ∀ n, ℕ → Cube n
  | 0, _ => ()
  | n+1, x => if x%2 = 0 then Sum.inl (wd n (x/2)) else Sum.inr (wd n (x/2))

theorem wd_0 (n y : ℕ) : wd (n+1) (0+2*y) = (Sum.inl (wd n y) : Cube n ⊕ Cube n) := by
  show (if (0+2*y)%2 = 0 then Sum.inl (wd n ((0+2*y)/2)) else Sum.inr (wd n ((0+2*y)/2)) : Cube n ⊕ Cube n) = (Sum.inl (wd n y) : Cube n ⊕ Cube n)
  rw [if_pos (by omega), show (0+2*y)/2 = y by omega]
theorem wd_1 (n y : ℕ) : wd (n+1) (1+2*y) = (Sum.inr (wd n y) : Cube n ⊕ Cube n) := by
  show (if (1+2*y)%2 = 0 then Sum.inl (wd n ((1+2*y)/2)) else Sum.inr (wd n ((1+2*y)/2)) : Cube n ⊕ Cube n) = (Sum.inr (wd n y) : Cube n ⊕ Cube n)
  rw [if_neg (by omega), show (1+2*y)/2 = y by omega]

theorem split_bit (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2^(n+1)), f x = ∑ x ∈ range (2^n), f (0+2*x) + ∑ x ∈ range (2^n), f (1+2*x) := by
  rw [pow_succ, split_low, sum_range_succ, sum_range_one]

theorem sum_wd : ∀ (n : ℕ) (f : Cube n → ℝ), ∑ x ∈ range (2^n), f (wd n x) = ∑ c, f c
  | 0, f => by
    rw [pow_zero, sum_range_one]
    exact (Fintype.sum_unique (ι := Unit) f).symm
  | n+1, f => by
    rw [split_bit]
    simp only [wd_0, wd_1]
    rw [sum_wd n fun c => f (Sum.inl c : Cube n ⊕ Cube n), sum_wd n fun c => f (Sum.inr c : Cube n ⊕ Cube n)]
    exact (Fintype.sum_sum_type (α₁ := Cube n) (α₂ := Cube n) f).symm

theorem dot_wd (n : ℕ) (u v : Cube n → ℝ) : u ⬝ᵥ v = ∑ x ∈ range (2^n), u (wd n x) * v (wd n x) :=
  (sum_wd n fun c => u c * v c).symm

theorem xor_low {n b y m : ℕ} (hb : b < 2) (hy : y < 2^n) (hm : m < 2^n) :
    (b+2*y) ^^^ (2*m) = b + 2*(y ^^^ m) := by
  have := xor_mid (lo := 1) (w := n) (u := b) (x := y) (v := 0) (t := m) (by simpa using hb) hy hm
  simpa [Nat.shiftLeft_eq, mul_comm] using this

theorem xor_low1 {n b y m : ℕ} (hb : b < 2) (hy : y < 2^n) (hm : m < 2^n) :
    (b+2*y) ^^^ (1+2*m) = (1-b) + 2*(y ^^^ m) := by
  have e1 : 1+2*m = 1 ^^^ (2*m) := by
    have := xor_low (n := n) (b := 1) (y := 0) (m := m) (by norm_num) (by positivity) hm
    simpa using this.symm
  have e2 : (b+2*y) ^^^ 1 = (1-b)+2*y := by
    have h := xor_mid (lo := 0) (w := 1) (u := 0) (x := b) (v := y) (t := 1) (by norm_num) (by simpa using hb) (by norm_num)
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.shiftLeft_zero] at h
    rw [h]; congr 1; interval_cases b <;> rfl
  rw [e1, ← Nat.xor_assoc, e2, xor_low (n := n) (by omega) hy hm]

theorem msk_succ (n k : ℕ) : msk (n+1) (k+1) = 2 * msk n k := by
  rw [msk, msk, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ 2 n, pow_succ 2 k, mul_comm (2^n) 2, ← Nat.mul_mod_mul_left]
  congr 1; ring

theorem msk_zero (n : ℕ) : msk (n+1) 0 = 1 + 2 * (1 % 2^n) := by
  rw [msk, Nat.shiftLeft_zero]
  rcases n with _ | n
  · norm_num
  · have : 4 ≤ 2^(n+1+1) := by
      calc 4 = 2^2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ≤ 2^(n+1) := by rw [pow_succ] at this; omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sl_succ {n b y k : ℕ} (hb : b < 2) (hy : y < 2^n) (h : 1 ≤ k) : sl (b+2*y) (k+1) = sl y k := by
  rw [sl, sl, if_neg (by omega), if_neg (by omega), sgnb, sgnb]
  have := bit_mid (lo := 1) (w := n+k) (u := b) (x := y) (v := 0) (j := k-1) (by simpa using hb)
    (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
  simp only [pow_one, mul_zero, add_zero] at this
  rw [show k+1-1 = 1+(k-1) by omega, this]

theorem sl_one {b y : ℕ} (hb : b < 2) : sl (b+2*y) 1 = if b = 0 then 1 else -1 := by
  rw [sl, if_neg (by norm_num), sgnb, Nat.sub_self, Nat.testBit_zero]
  interval_cases b <;> simp

theorem T_wd (n : ℕ) (u : Cube n → ℝ) {y : ℕ} (hy : y < 2^n) : (T n *ᵥ u) (wd n y) = u (wd n (y ^^^ (1 % 2^n))) := by
  rcases n with _ | n
  · show ((1 : Matrix (Cube 0) (Cube 0) ℝ) *ᵥ u) _ = _
    rw [one_mulVec]; rfl
  · have o : 1 % 2^(n+1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero n))
    have p0 : (0:ℕ) < 2^n := by positivity
    have hy : y < 2^n*2 := by rwa [← pow_succ]
    rw [o]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, y = 0+2*z := ⟨y/2, by omega⟩
      have := xor_low1 (n := n) (b := 0) (y := z) (m := 0) (by norm_num) (by omega) p0
      rw [show 1+2*0 = 1 by rfl, Nat.xor_zero] at this
      rw [this, wd_0, wd_1]
      refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (1 : Matrix (Cube n) (Cube n) ℝ)
        (1 : Matrix (Cube n) (Cube n) ℝ) (0 : Matrix (Cube n) (Cube n) ℝ) u) (Sum.inl _)).trans ?_
      simp only [Sum.elim_inl, zero_mulVec, one_mulVec, zero_add]; rfl
    · obtain ⟨z, rfl⟩ : ∃ z, y = 1+2*z := ⟨y/2, by omega⟩
      have := xor_low1 (n := n) (b := 1) (y := z) (m := 0) (by norm_num) (by omega) p0
      rw [show 1+2*0 = 1 by rfl, Nat.xor_zero] at this
      rw [this, wd_0, wd_1]
      refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (1 : Matrix (Cube n) (Cube n) ℝ)
        (1 : Matrix (Cube n) (Cube n) ℝ) (0 : Matrix (Cube n) (Cube n) ℝ) u) (Sum.inr _)).trans ?_
      simp only [Sum.elim_inr, zero_mulVec, one_mulVec, add_zero]; rfl

theorem J_wd (n : ℕ) (u : Cube n → ℝ) {y : ℕ} (hy : y < 2^n) : (J n *ᵥ u) (wd n y) = u (wd n (y ^^^ msk n 0)) := by
  rcases n with _ | n
  · show ((1 : Matrix (Cube 0) (Cube 0) ℝ) *ᵥ u) _ = _
    rw [one_mulVec]; rfl
  · have hy : y < 2^n*2 := by rwa [← pow_succ]
    have hm : 1 % 2^n < 2^n := Nat.mod_lt _ (by positivity)
    rw [msk_zero]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, y = 0+2*z := ⟨y/2, by omega⟩
      rw [xor_low1 (n := n) (by norm_num) (by omega) hm, wd_0, wd_1]
      refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (T n) (T n) (0 : Matrix (Cube n) (Cube n) ℝ) u)
        (Sum.inl _)).trans ?_
      simp only [Sum.elim_inl, zero_mulVec, zero_add]
      exact T_wd n _ (by omega)
    · obtain ⟨z, rfl⟩ : ∃ z, y = 1+2*z := ⟨y/2, by omega⟩
      rw [xor_low1 (n := n) (by norm_num) (by omega) hm, wd_0, wd_1]
      refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (T n) (T n) (0 : Matrix (Cube n) (Cube n) ℝ) u)
        (Sum.inr _)).trans ?_
      simp only [Sum.elim_inr, zero_mulVec, add_zero]
      exact T_wd n _ (by omega)

/-- One bit more on the left. -/
theorem En_succ (g : ℝ) (n : ℕ) (φ : ℕ → ℝ) : En g (n+1) φ =
    En g n (fun y => φ (0+2*y)) + En g n (fun y => φ (1+2*y)) +
      4*(g * ∑ y ∈ range (2^n), φ (1+2*y)^2 - ∑ y ∈ range (2^n), φ (1+2*y) * φ (1+2*(y ^^^ msk n 0))) +
      (g-1)^2 * (∑ y ∈ range (2^n), φ (0+2*y)^2 + ∑ y ∈ range (2^n), φ (1+2*y)^2) -
      4*(g-1) * ∑ y ∈ range (2^n), φ (0+2*y) * φ (1+2*(y ^^^ (1 % 2^n))) := by
  have hm : 1 % 2^n < 2^n := Nat.mod_lt _ (by positivity)
  -- bond 0
  have e0 : hh g (n+1) 0 φ = (g-1)^2 * (∑ y ∈ range (2^n), φ (0+2*y)^2 + ∑ y ∈ range (2^n), φ (1+2*y)^2) -
      4*(g-1) * ∑ y ∈ range (2^n), φ (0+2*y) * φ (1+2*(y ^^^ (1 % 2^n))) := by
    have sw : ∑ y ∈ range (2^n), φ (1+2*y) * φ (0+2*(y ^^^ (1 % 2^n))) =
        ∑ y ∈ range (2^n), φ (0+2*y) * φ (1+2*(y ^^^ (1 % 2^n))) := by
      refine sum_nbij' (fun y => y ^^^ (1 % 2^n)) (fun y => y ^^^ (1 % 2^n)) ?_ ?_ ?_ ?_ ?_
      · exact fun y hy => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hy) hm)
      · exact fun y hy => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hy) hm)
      · exact fun y _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · exact fun y _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · exact fun y _ => by simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; ring
    rw [hh, split_bit, msk_zero]
    have a0 : ∀ y ∈ range (2^n), (0+2*y) ^^^ (1+2*(1 % 2^n)) = 1+2*(y ^^^ (1 % 2^n)) := fun y hy =>
      xor_low1 (by norm_num) (mem_range.1 hy) hm
    have a1 : ∀ y ∈ range (2^n), (1+2*y) ^^^ (1+2*(1 % 2^n)) = 0+2*(y ^^^ (1 % 2^n)) := fun y hy =>
      xor_low1 (by norm_num) (mem_range.1 hy) hm
    have s0 : ∑ y ∈ range (2^n), ((g - sl (0+2*y) 0)^2 * φ (0+2*y)^2 -
        2*(g - sl (0+2*y) 0) * (φ (0+2*y) * φ ((0+2*y) ^^^ (1+2*(1 % 2^n))))) =
        (g-1)^2 * ∑ y ∈ range (2^n), φ (0+2*y)^2 - 2*(g-1) * ∑ y ∈ range (2^n), φ (0+2*y) * φ (1+2*(y ^^^ (1 % 2^n))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y hy => by rw [a0 y hy, sl, if_pos rfl]
    have s1 : ∑ y ∈ range (2^n), ((g - sl (1+2*y) 0)^2 * φ (1+2*y)^2 -
        2*(g - sl (1+2*y) 0) * (φ (1+2*y) * φ ((1+2*y) ^^^ (1+2*(1 % 2^n))))) =
        (g-1)^2 * ∑ y ∈ range (2^n), φ (1+2*y)^2 - 2*(g-1) * ∑ y ∈ range (2^n), φ (0+2*y) * φ (1+2*(y ^^^ (1 % 2^n))) := by
      rw [← sw, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y hy => by rw [a1 y hy, sl, if_pos rfl]
    rw [s0, s1]; ring
  -- bond 1
  have e1 : hh g (n+1) 1 φ = hh g n 0 (fun y => φ (0+2*y)) + hh g n 0 (fun y => φ (1+2*y)) +
      4*(g * ∑ y ∈ range (2^n), φ (1+2*y)^2 - ∑ y ∈ range (2^n), φ (1+2*y) * φ (1+2*(y ^^^ msk n 0))) := by
    rw [hh, split_bit, msk_succ]
    have a : ∀ b < 2, ∀ y ∈ range (2^n), (b+2*y) ^^^ (2*msk n 0) = b+2*(y ^^^ msk n 0) := fun b hb y hy =>
      xor_low hb (mem_range.1 hy) (msk_lt _ _)
    have s0 : ∑ y ∈ range (2^n), ((g - sl (0+2*y) (0+1))^2 * φ (0+2*y)^2 -
        2*(g - sl (0+2*y) (0+1)) * (φ (0+2*y) * φ ((0+2*y) ^^^ (2*msk n 0)))) = hh g n 0 (fun y => φ (0+2*y)) := by
      refine sum_congr rfl fun y hy => ?_
      rw [a 0 (by norm_num) y hy, zero_add 1, sl_one (by norm_num : 0 < 2), if_pos rfl, sl, if_pos rfl]
    have s1 : ∑ y ∈ range (2^n), ((g - sl (1+2*y) (0+1))^2 * φ (1+2*y)^2 -
        2*(g - sl (1+2*y) (0+1)) * (φ (1+2*y) * φ ((1+2*y) ^^^ (2*msk n 0)))) = hh g n 0 (fun y => φ (1+2*y)) +
        4*(g * ∑ y ∈ range (2^n), φ (1+2*y)^2 - ∑ y ∈ range (2^n), φ (1+2*y) * φ (1+2*(y ^^^ msk n 0))) := by
      rw [hh, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [a 1 (by norm_num) y hy, zero_add 1, sl_one (by norm_num : 1 < 2), if_neg (by norm_num), sl, if_pos rfl]
      ring
    rw [s0, s1]; ring
  -- all other bonds
  have e2 : ∀ k ∈ range n, hh g (n+1) (k+1+1) φ = hh g n (k+1) (fun y => φ (0+2*y)) + hh g n (k+1) (fun y => φ (1+2*y)) := by
    intro k _
    rw [hh, split_bit, msk_succ, hh, hh]
    congr 1 <;>
    · refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.1 hy
      rw [xor_low (by norm_num) hy (msk_lt _ _), sl_succ (by norm_num) hy (by omega)]
  rw [En, split_bit, sum_range_succ', sum_range_succ', zero_add, e0, e1, sum_congr rfl e2, sum_add_distrib, En, En,
    sum_range_succ' _ n, sum_range_succ' _ n]
  ring

theorem q_parts {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ} (h : Site e D T J)
    (v : ι ⊕ ι → ℝ) (v0 v1 : ι → ℝ) (h0 : v0 = v ∘ Sum.inl) (h1 : v1 = v ∘ Sum.inr) : q (P e 1 D T) v =
    q D v0 + q D v1 + 4*((1+e) * (v1 ⬝ᵥ v1) - v1 ⬝ᵥ (J *ᵥ v1)) + e^2 * (v0 ⬝ᵥ v0 + v1 ⬝ᵥ v1) -
      4*e * (v0 ⬝ᵥ (T *ᵥ v1)) := by
  rw [q_P h, dot_sum v v, h0, h1]; ring

/-- **The square of the charge is the energy of the chain.** -/
theorem q_chain {e : ℝ} (he : 0 < e) : ∀ (n : ℕ) (v : Cube n → ℝ), q (D e n) v = En (1+e) n fun x => v (wd n x)
  | 0, v => by
    simp only [En, hh, pow_zero, sum_range_one, sl, if_true, zero_add]
    rw [show msk 0 0 = 0 from rfl, q, dot_wd]
    simp only [pow_zero, sum_range_one, D, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Nat.xor_zero]
    ring
  | n+1, v => by
    obtain ⟨v0, h0⟩ : ∃ v0 : Cube n → ℝ, v0 = (v : Cube n ⊕ Cube n → ℝ) ∘ Sum.inl := ⟨_, rfl⟩
    obtain ⟨v1, h1⟩ : ∃ v1 : Cube n → ℝ, v1 = (v : Cube n ⊕ Cube n → ℝ) ∘ Sum.inr := ⟨_, rfl⟩
    have s : q (D e (n+1)) v = _ := q_parts (site he n) v v0 v1 h0 h1
    have f0 : ∀ y, v (wd (n+1) (0+2*y)) = v0 (wd n y) := fun y => by rw [h0, wd_0]; rfl
    have f1 : ∀ y, v (wd (n+1) (1+2*y)) = v1 (wd n y) := fun y => by rw [h1, wd_1]; rfl
    rw [q_chain he n, q_chain he n] at s
    simp only [dot_wd] at s
    have t1 : ∑ x ∈ range (2^n), v1 (wd n x) * (J n *ᵥ v1) (wd n x) =
        ∑ x ∈ range (2^n), v1 (wd n x) * v1 (wd n (x ^^^ msk n 0)) :=
      sum_congr rfl fun x hx => by rw [J_wd n v1 (mem_range.1 hx)]
    have t2 : ∑ x ∈ range (2^n), v0 (wd n x) * (T n *ᵥ v1) (wd n x) =
        ∑ x ∈ range (2^n), v0 (wd n x) * v1 (wd n (x ^^^ (1 % 2^n))) :=
      sum_congr rfl fun x hx => by rw [T_wd n v1 (mem_range.1 hx)]
    rw [t1, t2] at s
    rw [s, En_succ]
    simp only [f0, f1, sq]
    ring

end
end Theory.KitaevCut.Window
