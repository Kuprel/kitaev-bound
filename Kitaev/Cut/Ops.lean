import Kitaev.Cut.Form
import Kitaev.Cut.SoftLeft

/-! The site operators on words, and the soft left end as an inequality for sums over words. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

abbrev Op := Module.End ℝ (ℕ → ℝ)

/-- The flip of bits `k`, `k+1`. -/
def Jo (k : ℕ) : Op where
  toFun φ x := φ (x ^^^ (3 <<< k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- The sign of bit `i`. -/
def Lo (i : ℕ) : Op where
  toFun φ x := sgnb x i * φ x
  map_add' _ _ := by funext x; simp [mul_add]
  map_smul' _ _ := by funext x; simp; ring

theorem Jo_apply (k : ℕ) (φ : ℕ → ℝ) (x : ℕ) : Jo k φ x = φ (x ^^^ (3 <<< k)) := rfl
theorem Lo_apply (i : ℕ) (φ : ℕ → ℝ) (x : ℕ) : Lo i φ x = sgnb x i * φ x := rfl

theorem three_bit (k i : ℕ) : (3 <<< k).testBit i = decide (i = k ∨ i = k+1) := by
  have hi : ∀ j, (3:ℕ).testBit (j+1+1) = false := fun j => Nat.testBit_lt_two_pow (by
    calc 3 < 2^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega))
  have t1 : (3:ℕ).testBit 1 = true := by decide
  have t0 : (3:ℕ).testBit 0 = true := by decide
  rw [Nat.testBit_shiftLeft]
  rcases lt_or_ge i k with h | h
  · rw [decide_eq_false (by omega : ¬ i ≥ k), Bool.false_and, decide_eq_false (by omega)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [decide_eq_true h, Bool.true_and, Nat.add_sub_cancel_left]
    rcases j with _ | _ | j
    · rw [t0, decide_eq_true (by omega)]
    · rw [t1, decide_eq_true (by omega)]
    · rw [hi, decide_eq_false (by omega)]

theorem sgnb_flip (x k i : ℕ) : sgnb (x ^^^ (3 <<< k)) i = if i = k ∨ i = k+1 then -sgnb x i else sgnb x i := by
  rw [sgnb, sgnb, Nat.testBit_xor, three_bit]
  by_cases h : i = k ∨ i = k+1
  · rw [if_pos h, decide_eq_true h]; cases x.testBit i <;> simp
  · rw [if_neg h, decide_eq_false h]; simp

theorem sgnb_sq (x i : ℕ) : sgnb x i * sgnb x i = 1 := by rw [sgnb]; split_ifs <;> norm_num

abbrev sc (g : ℝ) : Op := algebraMap ℝ Op g
theorem sc_apply (g : ℝ) (φ : ℕ → ℝ) (x : ℕ) : sc g φ x = g * φ x := by
  rw [sc, Module.algebraMap_end_apply]; rfl

theorem rel (g : ℝ) (N : ℕ) : SoftLeft.Rel N (sc g) Lo Jo where
  gc x := Algebra.commutes g x
  LL i _ := by ext φ x; show sgnb x i * (sgnb x i * φ x) = φ x; rw [← mul_assoc, sgnb_sq, one_mul]
  JJ i _ := by ext φ x; show φ (x ^^^ _ ^^^ _) = φ x; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  Lc i _ j _ := by ext φ x; show sgnb x i * (sgnb x j * φ x) = sgnb x j * (sgnb x i * φ x); ring
  Jc i _ j _ := by ext φ x; show φ (x ^^^ _ ^^^ _) = φ (x ^^^ _ ^^^ _); rw [Nat.xor_assoc, Nat.xor_comm (3 <<< i), ← Nat.xor_assoc]
  anti i _ := by
    ext φ x
    show sgnb x i * φ (x ^^^ _) = -(sgnb (x ^^^ _) i * φ (x ^^^ _))
    rw [sgnb_flip, if_pos (Or.inl rfl)]; ring
  anti' i _ := by
    ext φ x
    show sgnb x (i+1) * φ (x ^^^ _) = -(sgnb (x ^^^ _) (i+1) * φ (x ^^^ _))
    rw [sgnb_flip, if_pos (Or.inr rfl)]; ring
  far i _ j _ h1 h2 := by
    ext φ x
    show sgnb x j * φ (x ^^^ _) = sgnb (x ^^^ _) j * φ (x ^^^ _)
    rw [sgnb_flip, if_neg (by omega)]

/-- Symmetric on words with `n` bits. -/
def Sy (n : ℕ) (A : Op) : Prop := ∀ φ ψ : ℕ → ℝ, ∑ x ∈ range (2^n), A φ x * ψ x = ∑ x ∈ range (2^n), φ x * A ψ x

namespace Sy
variable {n : ℕ} {A C : Op}
theorem add (a : Sy n A) (c : Sy n C) : Sy n (A + C) := fun φ ψ => by
  simp only [LinearMap.add_apply, Pi.add_apply, add_mul, mul_add, sum_add_distrib, a φ ψ, c φ ψ]
theorem sub (a : Sy n A) (c : Sy n C) : Sy n (A - C) := fun φ ψ => by
  simp only [LinearMap.sub_apply, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib, a φ ψ, c φ ψ]
theorem neg (a : Sy n A) : Sy n (-A) := fun φ ψ => by
  simp only [LinearMap.neg_apply, Pi.neg_apply, neg_mul, mul_neg, sum_neg_distrib, a φ ψ]
theorem one : Sy n 1 := fun _ _ => rfl
theorem mul (a : Sy n A) (c : Sy n C) (h : Commute A C) : Sy n (A * C) := fun φ ψ => by
  rw [h.eq]
  show ∑ x ∈ range (2^n), C (A φ) x * ψ x = _
  rw [c, a, ← h.eq]; rfl
theorem scal (g : ℝ) : Sy n (sc g) := fun φ ψ => sum_congr rfl fun x _ => by rw [sc_apply, sc_apply]; ring
end Sy

theorem Lo_sy (n i : ℕ) : Sy n (Lo i) := fun φ ψ => sum_congr rfl fun x _ => by rw [Lo_apply, Lo_apply]; ring

theorem flip_sum {n m : ℕ} (hm : m < 2^n) (f : ℕ → ℝ) : ∑ x ∈ range (2^n), f (x ^^^ m) = ∑ x ∈ range (2^n), f x := by
  refine sum_nbij' (fun x => x ^^^ m) (fun x => x ^^^ m) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x hx => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hx) hm)
  · exact fun x hx => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hx) hm)
  · exact fun x _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · exact fun x _ => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem Jo_sy {n k : ℕ} (h : k+1 < n) : Sy n (Jo k) := fun φ ψ => by
  rw [← flip_sum (three_lt h)]
  refine sum_congr rfl fun x _ => ?_
  rw [Jo_apply, Jo_apply, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem S_sy (n : ℕ) : ∀ c, Sy n (SoftLeft.S Lo c)
  | 0 => Sy.one
  | c+1 => (S_sy n c).mul (Lo_sy n c)
      (SoftLeft.comm_S c fun i hi => (rel 0 (c+1)).Lc c (by omega) i (by omega)).symm

theorem B_sy (g : ℝ) (n : ℕ) : ∀ c, c < n → Sy n (SoftLeft.B (sc g) Lo Jo c)
  | 0, _ => Sy.one.neg
  | c+1, h => by
    have r := rel g (c+1)
    have jB : Commute (Jo c) (SoftLeft.B (sc g) Lo Jo c) := SoftLeft.comm_B (r.gc _).symm c
      (fun i hi => (r.far c (by omega) i (by omega) (by omega) (by omega)).symm)
      fun i hi => r.Jc c (by omega) i (by omega)
    have jS : Commute (Jo c) (SoftLeft.S Lo c) := SoftLeft.comm_S c fun i hi =>
      (r.far c (by omega) i (by omega) (by omega) (by omega)).symm
    have ju : Commute (Jo c) (sc g - Jo c) := (r.gc (Jo c)).symm.sub_right (Commute.refl _)
    have uS : Commute (sc g - Jo c) (SoftLeft.S Lo c) := (r.gc _).sub_left jS
    have u := (Sy.scal (n := n) g).sub (Jo_sy (n := n) (k := c) h)
    exact ((B_sy g n c (by omega)).add (u.mul (S_sy n c) uS)).mul (Jo_sy h) (jB.add_right (ju.mul_right jS)).symm

/-- `L_{c-1}` as an operator. -/
theorem Lm_apply (c : ℕ) (φ : ℕ → ℝ) (x : ℕ) : SoftLeft.Lm Lo c φ x = sl x c * φ x := by
  rcases c with _ | c
  · show φ x = _; rw [sl, if_pos rfl, one_mul]
  · show sgnb x c * φ x = _; rw [sl, if_neg (by omega)]; rfl

theorem h_sum {g : ℝ} {n k : ℕ} (hk : k+1 < n) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^n), φ x * SoftLeft.h (sc g) Lo Jo k φ x = hh g n k φ := by
  rw [hh, msk, Nat.mod_eq_of_lt (three_lt hk)]
  refine sum_congr rfl fun x _ => ?_
  have s : sl (x ^^^ (3 <<< k)) k = sl x k := by
    have := sl_flip n x k
    rwa [msk, Nat.mod_eq_of_lt (three_lt hk)] at this
  have e : SoftLeft.h (sc g) Lo Jo k φ x = g*(g*φ x) - g*φ (x ^^^ (3 <<< k)) - (g*φ (x ^^^ (3 <<< k)) - φ x) -
      2*(g*(sl x k*φ x) - sl x k*φ (x ^^^ (3 <<< k))) := by
    have a : ∀ (ψ : ℕ → ℝ) (y : ℕ), (sc g - Jo k) ψ y = g*ψ y - ψ (y ^^^ (3 <<< k)) := fun ψ y => by
      show sc g ψ y - Jo k ψ y = _; rw [sc_apply, Jo_apply]
    have two : ∀ (A : Op) (ψ : ℕ → ℝ) (y : ℕ), (2 * A) ψ y = 2 * A ψ y := fun A ψ y => by
      rw [two_mul, two_mul]; rfl
    show ((sc g - Jo k) * (sc g - Jo k)) φ x - (2 * ((sc g - Jo k) * SoftLeft.Lm Lo k)) φ x = _
    rw [two]
    show (sc g - Jo k) ((sc g - Jo k) φ) x - 2 * (sc g - Jo k) (SoftLeft.Lm Lo k φ) x = _
    rw [a, a, a, a, Lm_apply, Lm_apply, s, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    push_cast; ring
  rw [e]
  rcases sl_sq x k with h | h <;> rw [h] <;> ring

/-- **Soft left end on words.** -/
theorem soft_left {g : ℝ} {n c : ℕ} (hc : c < n) {Λ : Op} (sΛ : Sy n Λ) (cL : ∀ i < c, Commute Λ (Lo i))
    (cJ : ∀ i < c, Commute Λ (Jo i)) (φ : ℕ → ℝ) :
    0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range c, hh g n k φ + ∑ x ∈ range (2^n), (Λ φ x)^2 -
      2 * ∑ x ∈ range (2^n), sl x c * φ x * Λ φ x := by
  have r := rel g c
  have hS : Commute Λ (SoftLeft.S Lo c) := SoftLeft.comm_S c cL
  have hB : Commute Λ (SoftLeft.B (sc g) Lo Jo c) := SoftLeft.comm_B (r.gc Λ).symm c (fun i hi => cL i (by omega)) cJ
  have key := SoftLeft.soft r c le_rfl hB hS
  have sy : Sy n (SoftLeft.B (sc g) Lo Jo c + Λ * SoftLeft.S Lo c) := (B_sy g n c hc).add (sΛ.mul (S_sy n c) hS)
  have p : 0 ≤ ∑ x ∈ range (2^n), φ x * ((SoftLeft.B (sc g) Lo Jo c + Λ * SoftLeft.S Lo c) *
      (SoftLeft.B (sc g) Lo Jo c + Λ * SoftLeft.S Lo c)) φ x := by
    have := sy φ ((SoftLeft.B (sc g) Lo Jo c + Λ * SoftLeft.S Lo c) φ)
    refine le_trans ?_ (le_of_eq this)
    exact sum_nonneg fun x _ => mul_self_nonneg _
  rw [key] at p
  have two : ∀ (A : Op) (ψ : ℕ → ℝ) (y : ℕ), (2 * A) ψ y = 2 * A ψ y := fun A ψ y => by
    rw [two_mul, two_mul]; rfl
  have e : ∀ x, φ x * (1 + ∑ k ∈ range c, SoftLeft.h (sc g) Lo Jo k + Λ * Λ - 2 * (Λ * SoftLeft.Lm Lo c)) φ x =
      φ x^2 + ∑ k ∈ range c, φ x * SoftLeft.h (sc g) Lo Jo k φ x + φ x * Λ (Λ φ) x - 2 * (φ x * Λ (SoftLeft.Lm Lo c φ) x) := by
    intro x
    have : (1 + ∑ k ∈ range c, SoftLeft.h (sc g) Lo Jo k + Λ * Λ - 2 * (Λ * SoftLeft.Lm Lo c)) φ x =
        φ x + ∑ k ∈ range c, SoftLeft.h (sc g) Lo Jo k φ x + Λ (Λ φ) x - 2 * Λ (SoftLeft.Lm Lo c φ) x := by
      rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, two,
        LinearMap.sum_apply, Finset.sum_apply]
      rfl
    rw [this, mul_sub, mul_add, mul_add, mul_sum]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum] at p
  have q1 : ∑ x ∈ range (2^n), φ x * ∑ k ∈ range c, SoftLeft.h (sc g) Lo Jo k φ x = ∑ k ∈ range c, hh g n k φ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k hk => h_sum (by have := mem_range.1 hk; omega) φ
  have q2 : ∑ x ∈ range (2^n), φ x * Λ (Λ φ) x = ∑ x ∈ range (2^n), (Λ φ x)^2 := by
    rw [← sΛ]; exact sum_congr rfl fun x _ => (pow_two _).symm
  have q3 : ∑ x ∈ range (2^n), φ x * Λ (SoftLeft.Lm Lo c φ) x = ∑ x ∈ range (2^n), sl x c * φ x * Λ φ x := by
    rw [← sΛ]; exact sum_congr rfl fun x _ => by rw [Lm_apply]; ring
  rw [q1, q2, q3] at p
  exact p

end
end Theory.KitaevCut.Window
