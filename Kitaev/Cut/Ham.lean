import Kitaev.Cut.Window

/-! The Hamiltonian of the chain as a sum of window forms, and its local terms. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

/-- `L_i = 1 - 2 x_i`. -/
def sgnb (x i : ℕ) : ℝ := if x.testBit i then -1 else 1

/-- The bond term `(g-L_{i-1})² - 2 (g-L_{i-1}) J_i` inside a window, `i ≥ 1`. -/
def bond (g : ℝ) (i : ℕ) : Mat := fun x y =>
  (if x = y then (g - sgnb x (i-1))^2 else 0) - (if y = x ^^^ (3 <<< i) then 2*(g - sgnb x (i-1)) else 0)

/-- The same term on the whole chain. -/
def hk (g : ℝ) (n i : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (2^n), ((g - sgnb x (i-1))^2 * φ x^2 - 2*(g - sgnb x (i-1)) * (φ x * φ (x ^^^ (3 <<< i))))

theorem split_pow (a b : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2^(a+b)), f x = ∑ u ∈ range (2^a), ∑ v ∈ range (2^b), f (u + 2^a*v) := by
  induction b generalizing f with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, pow_succ, split_high, pow_succ]
    have : ∀ u, ∑ v ∈ range (2^b*2), f (u + 2^a*v) =
        ∑ c ∈ range 2, ∑ v ∈ range (2^b), f (u + 2^a*(v + 2^b*c)) := fun u => split_high _ _
    simp only [this]
    rw [sum_comm (s := range (2^a))]
    refine sum_congr rfl fun c _ => ?_
    rw [ih fun x => f (x + 2^(a+b)*c)]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [pow_add]; congr 1; ring

theorem split3 {n lo w : ℕ} (h : lo+w ≤ n) (f : ℕ → ℝ) : ∑ x ∈ range (2^n), f x =
    ∑ u ∈ range (2^lo), ∑ v ∈ range (2^(n-lo-w)), ∑ x ∈ range (2^w), f (u + 2^lo*(x + 2^w*v)) := by
  conv_lhs => rw [show n = lo + (w + (n-lo-w)) by omega, split_pow]
  refine sum_congr rfl fun u _ => ?_
  rw [split_pow, sum_comm]

theorem bit_mid {lo w u x v j : ℕ} (hu : u < 2^lo) (hx : x < 2^w) (hj : j < w) :
    (u + 2^lo*(x + 2^w*v)).testBit (lo+j) = x.testBit j := by
  rw [add_comm u, Nat.testBit_two_pow_mul_add _ hu, if_neg (by omega), Nat.add_sub_cancel_left, add_comm x,
    Nat.testBit_two_pow_mul_add _ hx, if_pos hj]

theorem xor_mid {lo w u x v t : ℕ} (hu : u < 2^lo) (hx : x < 2^w) (ht : t < 2^w) :
    (u + 2^lo*(x + 2^w*v)) ^^^ (t <<< lo) = u + 2^lo*((x ^^^ t) + 2^w*v) := by
  have hxt : x ^^^ t < 2^w := Nat.xor_lt_two_pow hx ht
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, add_comm u, add_comm u, Nat.testBit_two_pow_mul_add _ hu,
    Nat.testBit_two_pow_mul_add _ hu]
  by_cases h : i < lo
  · simp [h, Nat.not_le.2 h]
  · rw [if_neg h, if_neg h, add_comm x, add_comm (x ^^^ t), Nat.testBit_two_pow_mul_add _ hx,
      Nat.testBit_two_pow_mul_add _ hxt]
    by_cases h2 : i - lo < w
    · simp [h2, not_lt.1 h]
    · have : t.testBit (i-lo) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h2, this]

theorem three_lt {i w : ℕ} (h : i+1 < w) : 3 <<< i < 2^w := by
  rw [Nat.shiftLeft_eq]
  calc 3 * 2^i < 4 * 2^i := by have := Nat.pos_of_ne_zero (pow_ne_zero i (two_ne_zero (α := ℕ))); omega
    _ = 2^(i+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A bond inside a window is the bond of the chain. -/
theorem Q_bond {n lo w i : ℕ} (g : ℝ) (h : lo+w ≤ n) (h1 : 1 ≤ i) (h2 : i+1 < w) (φ : ℕ → ℝ) :
    Q n lo w (bond g i) φ = hk g n (lo+i) φ := by
  rw [hk, split3 h, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t := three_lt h2
  have xt : x ^^^ (3 <<< i) < 2^w := Nat.xor_lt_two_pow hx t
  have s : sgnb (u + 2^lo*(x + 2^w*v)) (lo+i-1) = sgnb x (i-1) := by
    rw [sgnb, sgnb, show lo+i-1 = lo+(i-1) by omega, bit_mid hu hx (by omega)]
  have f : (u + 2^lo*(x + 2^w*v)) ^^^ (3 <<< (lo+i)) = u + 2^lo*((x ^^^ (3 <<< i)) + 2^w*v) := by
    rw [show 3 <<< (lo+i) = (3 <<< i) <<< lo by rw [← Nat.shiftLeft_add, add_comm], xor_mid hu hx t]
  rw [s, f]
  simp only [bond, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_range, hx, xt, if_true]
  ring

theorem Q_one {n lo w : ℕ} (h : lo+w ≤ n) (φ : ℕ → ℝ) : Q n lo w one φ = ∑ x ∈ range (2^n), φ x^2 := by
  rw [split3 h, Q]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  simp only [one, ite_mul, zero_mul, one_mul, sum_ite_eq, hx, if_true]
  ring

/-- A compressed matrix on words is positive when the small matrix is. -/
theorem Psd_comp {w d : ℕ} {T : ℕ → ℕ → ℝ} (B : ℕ → ℕ → ℝ)
    (h : ∀ f : ℕ → ℝ, 0 ≤ ∑ i ∈ range d, ∑ j ∈ range d, T i j * (f i * f j)) :
    Psd w fun x y => ∑ i ∈ range d, ∑ j ∈ range d, T i j * (B i x * B j y) := by
  intro f
  refine (h fun i => ∑ x ∈ range (2^w), B i x * f x).trans (le_of_eq ?_)
  calc _ = ∑ i ∈ range d, ∑ j ∈ range d, ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), T i j * (B i x * f x * (B j y * f y)) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun x _ => mul_sum _ _ _
    _ = ∑ i ∈ range d, ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), ∑ j ∈ range d, T i j * (B i x * f x * (B j y * f y)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), ∑ i ∈ range d, ∑ j ∈ range d, T i j * (B i x * f x * (B j y * f y)) := by
        rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

end
end Theory.KitaevCut.Window
