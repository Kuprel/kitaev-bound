import Kitaev.Cut.Right

/-! The averaged soft end inside a window. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

/-- `Λ` on the first `h` sites of a window, squared. -/
def L2 (h : ℕ) (Λ : Mat) : Mat := fun x y => ∑ z ∈ range (2^(h+2)), rgt h Λ z x * rgt h Λ z y
/-- `Λ` times the flip of the last two sites of a window with `h+2` sites. -/
def LJ (h : ℕ) (Λ : Mat) : Mat := fun x y => rgt h Λ (x ^^^ (3 <<< h)) y
/-- `Λ` on the sites `lo, …, lo+h-1` of the chain. -/
def wide (lo : ℕ) (Λ : Mat) : Mat := fun u w => if u%2^lo = w%2^lo then Λ (u/2^lo) (w/2^lo) else 0

theorem low_div {lo u z : ℕ} (hu : u < 2^lo) : (u+2^lo*z)%2^lo = u ∧ (u+2^lo*z)/2^lo = z := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]

theorem act_win {lo h u z v : ℕ} (hu : u < 2^lo) (hz : z < 2^(h+2)) (Λ : Mat) (φ : ℕ → ℝ) :
    act (lo+h) (wide lo Λ) φ (u+2^lo*(z+2^(h+2)*v)) = ∑ y ∈ range (2^(h+2)), rgt h Λ z y * φ (u+2^lo*(y+2^(h+2)*v)) := by
  have m := Nat.mod_lt z (show 0 < 2^h by positivity)
  have e : z = z%2^h + 2^h*(z/2^h) := (Nat.mod_add_div _ _).symm
  have h1 : z/2^h < 2^2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hz
  have b : u+2^lo*(z%2^h) < 2^(lo+h) := by
    rw [pow_add]
    calc _ < 2^lo + 2^lo*(z%2^h) := by omega
      _ = 2^lo*(z%2^h+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m
  have s : u+2^lo*(z+2^(h+2)*v) = (u+2^lo*(z%2^h)) + 2^(lo+h)*(z/2^h+4*v) := by
    conv_lhs => rw [e]
    rw [pow_add, pow_add]; ring
  rw [s, act_apply _ _ b, split_pow]
  rw [sum_eq_single u]
  · symm
    rw [split_pow, sum_comm, sum_eq_single (z/2^h)]
    · refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.1 hy
      rw [rgt, (low_div hy).1, (low_div hy).2, if_pos rfl, wide, (low_div hu).1, (low_div hu).1, (low_div hu).2, (low_div hu).2, if_pos rfl]
      congr 2; rw [pow_add, pow_add]; ring
    · intro c _ hc
      refine sum_eq_zero fun y hy => ?_
      rw [rgt, (low_div (mem_range.1 hy)).2, if_neg (Ne.symm hc), zero_mul]
    · intro hn; exact absurd (mem_range.2 h1) hn
  · intro u' hu' hne
    refine sum_eq_zero fun y _ => ?_
    rw [wide, (low_div hu).1, (low_div (mem_range.1 hu')).1, if_neg (Ne.symm hne), zero_mul]
  · intro hn; exact absurd (mem_range.2 hu) hn

theorem Q_L2 {n lo h : ℕ} (hn : lo+h+2 ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+2) (L2 h Λ) φ = ∑ x ∈ range (2^n), act (lo+h) (wide lo Λ) φ x^2 := by
  rw [split3 (show lo+(h+2) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
  symm
  rw [sum_congr rfl fun z hz => by rw [act_win (mem_range.1 hu) (mem_range.1 hz)]]
  symm
  simp only [L2, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [pow_two, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem Q_LJ {n lo h : ℕ} (hn : lo+h+2 ≤ n) (Λ : Mat) (φ : ℕ → ℝ) :
    Q n lo (h+2) (LJ h Λ) φ = ∑ x ∈ range (2^n), φ x * act (lo+h) (wide lo Λ) φ (x ^^^ msk n (lo+h)) := by
  rw [split3 (show lo+(h+2) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t : 3 <<< h < 2^(h+2) := three_lt (by omega)
  have e : msk n (lo+h) = (3 <<< h) <<< lo := by
    rw [msk, Nat.mod_eq_of_lt (three_lt (by omega)), ← Nat.shiftLeft_add, add_comm]
  rw [e, xor_mid hu hx t, act_win hu (Nat.xor_lt_two_pow hx t), mul_sum]
  exact sum_congr rfl fun y _ => by rw [LJ]; ring

/-- **The soft right end for one window.** -/
theorem soft_win {e : ℝ} (he : 0 < e) {n lo h : ℕ} (hn : lo+h+2 ≤ n) {Λ : Mat}
    (sΛ : ∀ u < 2^h, ∀ w < 2^h, Λ u w = Λ w u) (φ : ℕ → ℝ) :
    2 * Q n lo (h+2) (LJ h Λ) φ - Q n lo (h+2) (L2 h Λ) φ + ∑ k ∈ range (lo+h+1), hh (1+e) n k φ ≤ En (1+e) n φ := by
  have s := soft_right he (show lo+h < n by omega) (Λ := wide lo Λ) (fun u hu w hw => by
    have f : ∀ z < 2^(lo+h), z/2^lo < 2^h := fun z hz => by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hz
    rw [wide, wide]
    by_cases c : u%2^lo = w%2^lo
    · rw [if_pos c, if_pos c.symm, sΛ _ (f u hu) _ (f w hw)]
    · rw [if_neg c, if_neg (Ne.symm c)]) φ
  rw [Q_L2 hn, Q_LJ hn, En, show n+1 = (lo+h+1)+(n-(lo+h)) by omega, sum_range_add _ (lo+h+1) (n-(lo+h))]
  have : ∑ k ∈ range (n-(lo+h)), hh (1+e) n (lo+h+(k+1)) φ = ∑ k ∈ range (n-(lo+h)), hh (1+e) n (lo+h+1+k) φ :=
    sum_congr rfl fun k _ => by rw [show lo+h+(k+1) = lo+h+1+k by ring]
  rw [this] at s
  linarith

/-- The word without occupied sites. -/
def zz : Mat := fun x y => if x = 0 ∧ y = 0 then 1 else 0
/-- Sites `lo, …, lo+w-1` are empty. -/
def emp (lo w x : ℕ) : ℝ := if x/2^lo%2^w = 0 then 1 else 0

theorem Q_zz {n lo w : ℕ} (hn : lo+w ≤ n) (φ : ℕ → ℝ) : Q n lo w zz φ = ∑ x ∈ range (2^n), emp lo w x * φ x^2 := by
  rw [split3 hn, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  rw [emp, (low_div (mem_range.1 hu)).2, (low_div (mem_range.1 hx)).1, sum_eq_single 0]
  · by_cases c : x = 0
    · rw [zz, if_pos ⟨c, rfl⟩, if_pos c, c]; ring
    · rw [zz, if_neg (by tauto), if_neg c]; ring
  · intro y _ hy; rw [zz, if_neg (by tauto), zero_mul]
  · intro h; exact absurd (mem_range.2 (by positivity)) h

end
end Theory.KitaevCut.Window
