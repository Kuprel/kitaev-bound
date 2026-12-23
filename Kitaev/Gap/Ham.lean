import Kitaev.Cut.Ham

/-! The chain between two empty runs with an odd number of particles, written with spins `t`: site
`j` is empty exactly when `t_j = t_{j+1}`.
Bond `k` has the diagonal sign `L_{k-1} = s_{k-1} s_k` and flips the spin `k+1`. It acts on the bits
`k-1, k, k+1`, like bond `k` of the old chain. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- The sign of site `i-1`, the product of the spins `i-1` and `i`. -/
def ss (x i : ℕ) : ℝ := sgnb x (i-1) * sgnb x i

/-- The bond term `(g-L_{i-1})² - 2 (g-L_{i-1}) J_i` inside a window, `i ≥ 1`. -/
def bond (g : ℝ) (i : ℕ) : Mat := fun x y =>
  (if x = y then (g - ss x i)^2 else 0) - (if y = x ^^^ ((2:ℕ) <<< i) then 2*(g - ss x i) else 0)

/-- `L_{k-1}`, with `L_{-1} = 1`. -/
def sl (x k : ℕ) : ℝ := if k = 0 then 1 else ss x k

/-- Bond `k` of a chain with `n` spins. It flips the spin `k+1`. -/
def hh (g : ℝ) (n k : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (2^n), ((g - sl x k)^2 * φ x^2 - 2*(g - sl x k) * (φ x * φ (x ^^^ ((2:ℕ) <<< k))))

/-- The energy of the chain with `n` spins. The last bond has no flip. -/
def En (g : ℝ) (n : ℕ) (φ : ℕ → ℝ) :
    ℝ := ∑ k ∈ range (n-1), hh g n k φ + ∑ x ∈ range (2^n), (g - sl x (n-1))^2 * φ x^2

theorem two_shl (i : ℕ) : (2:ℕ) <<< i = 2^(i+1) := by rw [Nat.shiftLeft_eq, pow_succ]; ring

theorem two_lt {i w : ℕ} (h : i+1 < w) : (2:ℕ) <<< i < 2^w := by
  rw [two_shl]; exact Nat.pow_lt_pow_right (by norm_num) h

theorem ss_mid {lo w u x v i : ℕ} (hu : u < 2^lo) (hx : x < 2^w) (h1 : 1 ≤ i) (h2 : i < w) :
    ss (u + 2^lo*(x + 2^w*v)) (lo+i) = ss x i := by
  rw [ss, ss, sgnb, sgnb, sgnb, sgnb, show lo+i-1 = lo+(i-1) by omega, bit_mid hu hx (by omega),
      bit_mid hu hx h2]

/-- A bond inside a window is the bond of the chain. -/
theorem Q_bond {n lo w i : ℕ} (g : ℝ) (h : lo+w ≤ n) (h1 : 1 ≤ i) (h2 : i+1 < w) (φ : ℕ → ℝ) :
    Q n lo w (bond g i) φ = hh g n (lo+i) φ := by
  rw [hh, split3 h, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t := two_lt h2
  have xt : x ^^^ ((2:ℕ) <<< i) < 2^w := Nat.xor_lt_two_pow hx t
  have s := ss_mid (v := v) hu hx h1 (by omega : i < w)
  have f : (u + 2^lo*(x + 2^w*v)) ^^^ ((2:ℕ) <<< (lo+i))
      = u + 2^lo*((x ^^^ ((2:ℕ) <<< i)) + 2^w*v) := by
    rw [show (2:ℕ) <<< (lo+i) = ((2:ℕ) <<< i) <<< lo by rw [← Nat.shiftLeft_add, add_comm],
        xor_mid hu hx t]
  rw [sl, if_neg (by omega), s, f]
  simp only [bond, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_range,
      hx, xt, if_true]
  ring

theorem sgnb_sq (x i : ℕ) : sgnb x i * sgnb x i = 1 := by rw [sgnb]; split_ifs <;> norm_num
theorem sgnb_or (x i : ℕ) : sgnb x i = 1 ∨ sgnb x i = -1 := by rw [sgnb]; split_ifs <;> simp

theorem ss_sq (x k : ℕ) : ss x k = 1 ∨ ss x k = -1 := by
  rw [ss]
  rcases sgnb_or x (k-1) with h | h <;> rcases sgnb_or x k with h' | h' <;> rw [h, h'] <;> norm_num
theorem sl_sq (x k : ℕ) : sl x k = 1 ∨ sl x k = -1 := by
  rw [sl]; split_ifs
  · exact Or.inl rfl
  · exact ss_sq x k
theorem sl_le (x k : ℕ) : sl x k ≤ 1 := by
  rcases sl_sq x k with h | h
  · exact h.le
  · rw [h]; norm_num

theorem two_bit (k i : ℕ) : ((2:ℕ) <<< k).testBit i = decide (i = k+1) := by
  rw [two_shl, Nat.testBit_two_pow]; congr 1; exact propext eq_comm

theorem sgnb_flip (x k i : ℕ) :
    sgnb (x ^^^ ((2:ℕ) <<< k)) i = if i = k+1 then -sgnb x i else sgnb x i := by
  rw [sgnb, sgnb, Nat.testBit_xor, two_bit]
  by_cases h : i = k+1
  · rw [if_pos h, decide_eq_true h]; cases x.testBit i <;> simp
  · rw [if_neg h, decide_eq_false h]; simp

/-- Bond `k` does not change its own diagonal sign. -/
theorem sl_flip (x k : ℕ) : sl (x ^^^ ((2:ℕ) <<< k)) k = sl x k := by
  rw [sl, sl]
  split_ifs with h
  · rfl
  · rw [ss, ss, sgnb_flip, sgnb_flip, if_neg (by omega), if_neg (by omega)]

end
end Theory.KitaevGap.Window
