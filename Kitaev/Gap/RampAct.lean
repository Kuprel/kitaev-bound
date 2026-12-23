import Kitaev.Gap.Cut
import Kitaev.Cut.RampAct

/-! The averaged soft end inside a window. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- `Λ` on the first `h` bits of a window with `h+j` bits, squared. -/
def L2 (h j : ℕ) (Λ : Mat) : Mat := fun x y => ∑ z ∈ range (2^(h+j)), rgt h Λ z x * rgt h Λ z y
/-- `Λ` on the first `h` bits times the flip of the bit `h`. -/
def LJ (h : ℕ) (Λ : Mat) : Mat := fun x y => rgt h Λ (x ^^^ ((2:ℕ) <<< (h-1))) y

theorem act_win {lo h j u z v : ℕ} (hu : u < 2^lo) (hz : z < 2^(h+j)) (Λ : Mat) (φ : ℕ → ℝ) :
    act (lo+h) (wide lo Λ) φ (u+2^lo*(z+2^(h+j)*v)) = ∑ y ∈ range (2^(h+j)),
    rgt h Λ z y * φ (u+2^lo*(y+2^(h+j)*v)) := by
  have m := Nat.mod_lt z (show 0 < 2^h by positivity)
  have e : z = z%2^h + 2^h*(z/2^h) := (Nat.mod_add_div _ _).symm
  have h1 : z/2^h < 2^j := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hz
  have b : u+2^lo*(z%2^h) < 2^(lo+h) := by
    rw [pow_add]
    calc _ < 2^lo + 2^lo*(z%2^h) := by omega
      _ = 2^lo*(z%2^h+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m
  have s : u+2^lo*(z+2^(h+j)*v) = (u+2^lo*(z%2^h)) + 2^(lo+h)*(z/2^h+2^j*v) := by
    conv_lhs => rw [e]
    rw [pow_add, pow_add]; ring
  rw [s, act_apply _ _ b, split_pow]
  rw [sum_eq_single u]
  · symm
    rw [split_pow, sum_comm, sum_eq_single (z/2^h)]
    · refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.1 hy
      rw [rgt, (low_div hy).1, (low_div hy).2, if_pos rfl, wide, (low_div hu).1, (low_div hu).1,
          (low_div hu).2, (low_div hu).2, if_pos rfl]
      congr 2; rw [pow_add, pow_add]; ring
    · intro c _ hc
      refine sum_eq_zero fun y hy => ?_
      rw [rgt, (low_div (mem_range.1 hy)).2, if_neg (Ne.symm hc), zero_mul]
    · intro hn; exact absurd (mem_range.2 h1) hn
  · intro u' hu' hne
    refine sum_eq_zero fun y _ => ?_
    rw [wide, (low_div hu).1, (low_div (mem_range.1 hu')).1, if_neg (Ne.symm hne), zero_mul]
  · intro hn; exact absurd (mem_range.2 hu) hn

theorem Q_L2 {n lo h j : ℕ} (hn : lo+h+j ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+j) (L2 h j Λ) φ = ∑ x ∈ range (2^n), act (lo+h) (wide lo Λ) φ x^2 := by
  rw [split3 (show lo+(h+j) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
  symm
  rw [sum_congr rfl fun z hz => by rw [act_win (mem_range.1 hu) (mem_range.1 hz)]]
  symm
  simp only [L2, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [pow_two, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem Q_LJ {n lo h j : ℕ} (hn : lo+(h+1)+(j+1) ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+1+(j+1)) (LJ (h+1) Λ) φ = ∑ x ∈ range (2^n),
    φ x * act (lo+(h+1)) (wide lo Λ) φ (x ^^^ ((2:ℕ) <<< (lo+h))) := by
  rw [split3 (show lo+(h+1+(j+1)) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t : (2:ℕ) <<< h < 2^(h+1+(j+1)) := two_lt (by omega)
  have e : (2:ℕ) <<< (lo+h) = ((2:ℕ) <<< h) <<< lo := by rw [← Nat.shiftLeft_add, add_comm]
  rw [e, xor_mid hu hx t, act_win hu (Nat.xor_lt_two_pow hx t), mul_sum]
  exact sum_congr rfl fun y _ => by rw [LJ, Nat.add_sub_cancel]; ring

/-- `Λ` keeps the last of its spins. -/
theorem wide_keep {lo h : ℕ} {Λ : Mat} (k : Keep h Λ) : Keep (lo+h) (wide lo Λ) := by
  intro u hu w hw c
  rw [wide]
  split_ifs with e
  · have f : ∀ z < 2^(lo+h+1), z/2^lo < 2^(h+1) := fun z hz => by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show h+1+lo = lo+h+1 by ring]; exact hz
    refine k _ (f u hu) _ (f w hw) ?_
    have g : ∀ z, sgnb (z/2^lo) h = sgnb z (lo+h) := fun z => by
      rw [sgnb, sgnb, Nat.testBit_div_two_pow, add_comm]
    rwa [g, g]
  · rfl

/-- **The soft right end for one window.** -/
theorem soft_win {g : ℝ} {n lo h j : ℕ} (hn : lo+(h+1)+(j+1) ≤ n) {Λ : Mat}
    (sΛ : ∀ u < 2^(h+1), ∀ w < 2^(h+1), Λ u w = Λ w u) (kΛ : Keep h Λ) (φ : ℕ → ℝ) :
    2 * Q n lo (h+1+(j+1)) (LJ (h+1) Λ) φ - Q n lo (h+1+(j+1)) (L2 (h+1) (j+1) Λ) φ
    + ∑ k ∈ range (lo+h+1), hh g n k φ ≤ En g n φ := by
  have s := soft_right (g := g) (show lo+h+1 < n by omega) (Λ := wide lo Λ) (fun u hu w hw => by
    have f : ∀ z < 2^(lo+h+1), z/2^lo < 2^(h+1) := fun z hz => by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show h+1+lo = lo+h+1 by ring]; exact hz
    rw [wide, wide]
    by_cases c : u%2^lo = w%2^lo
    · rw [if_pos c, if_pos c.symm, sΛ _ (f u hu) _ (f w hw)]
    · rw [if_neg c, if_neg (Ne.symm c)]) (wide_keep kΛ) φ
  rw [Q_L2 (by omega), Q_LJ hn, En, show n-1 = (lo+h+1)+(n-2-(lo+h)) by omega,
      sum_range_add _ (lo+h+1) (n-2-(lo+h))]
  rw [show n-1 = (lo+h+1)+(n-2-(lo+h)) by omega] at s
  rw [show lo+(h+1) = lo+h+1 by ring]
  linarith

end
end Theory.KitaevGap.Window
