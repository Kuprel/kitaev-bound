import Kitaev.Cut.Pack
import Kitaev.Cut.Step

/-! What a successful run of the packed test says about the real table. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Pack
open Finset

theorem every_eq {p : ℕ → Bool} {n : ℕ} : every p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    have e : every p (n+1) = cond (p n) (every p n) false := rfl
    rw [e]
    constructor
    · intro h i hi
      cases hp : p n with
      | false => rw [hp] at h; cases h
      | true =>
        rw [hp] at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
        · exact ih.1 h i h1
        · rw [h1, hp]
    · intro h
      rw [h n n.lt_succ_self]
      exact ih.2 fun i hi => h i (by omega)

def pk (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2^(32*i)

theorem pk_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^32) : pk f n < 2^(32*n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n n.lt_succ_self
    rw [pk, sum_range_succ, ← pk, show 32*(n+1) = 32 + 32*n by ring, pow_add]
    have : (f n + 1) * 2^(32*n) ≤ 2^32 * 2^(32*n) := Nat.mul_le_mul_right _ b
    linarith [this, add_mul (f n) 1 (2^(32*n))]

theorem dig_eq (x i : ℕ) : dig x i = x / 2^(32*i) % 2^32 := by
  have : dig x i = (x >>> (32*i)) &&& (2^32-1) := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem dig_pk {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^32) {i : ℕ} (hi : i < n) : dig (pk f n) i = f i := by
  rw [dig_eq]
  induction n with
  | zero => omega
  | succ n ih =>
    have a := pk_lt fun i (hi : i < n) => h i (by omega)
    rw [pk, sum_range_succ, ← pk]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · have e : f n * 2^(32*n) = 2^(32*i) * (2^32 * (f n * 2^(32*(n-i-1)))) := by
        have : 32*n = 32*i + (32 + 32*(n-i-1)) := by omega
        rw [this, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih (fun i hi => h i (by omega)) h1
    · subst h1
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a, zero_add, Nat.mod_eq_of_lt (h i hi)]

theorem unpack (x n : ℕ) (h : x < 2^(32*n)) : pk (dig x) n = x := by
  induction n generalizing x with
  | zero => simp [pk] at h ⊢; omega
  | succ n ih =>
    have hm : x % 2^(32*n) < 2^(32*n) := Nat.mod_lt _ (by positivity)
    have e : pk (dig x) n = pk (dig (x % 2^(32*n))) n := by
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      congr 1
      rw [dig_eq, dig_eq, show 32*n = 32*i + 32*(n-i) by omega, pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    rw [pk, sum_range_succ, ← pk, e, ih _ hm, dig_eq, Nat.mod_eq_of_lt (a := x / 2^(32*n))]
    · exact Nat.mod_add_div' _ _
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lane_sound {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2^31) (hg : ∀ i < n, g i < 2^31)
    (h : lane (pk (fun _ => 2^31) n) (pk f n) (pk g n) = true) : ∀ i < n, f i ≤ g i := by
  intro i hi
  have h : (pk g n + pk (fun _ => 2^31) n - pk f n) &&& pk (fun _ => 2^31) n = pk (fun _ => 2^31) n :=
    Nat.eq_of_beq_eq_true h
  have e : pk g n + pk (fun _ => 2^31) n - pk f n = pk (fun i => g i + 2^31 - f i) n := by
    apply Nat.sub_eq_of_eq_add
    simp only [pk, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := hf j (mem_range.1 hj)
    rw [← add_mul, ← add_mul]; congr 1; omega
  have z : ∀ j < n, g j + 2^31 - f j < 2^32 := fun j hj => by have := hg j hj; omega
  have k := congrArg (fun y => dig y i) h
  simp only [e] at k
  have d : dig (pk (fun i => g i + 2^31 - f i) n &&& pk (fun _ => 2^31) n) i =
      dig (pk (fun i => g i + 2^31 - f i) n) i &&& dig (pk (fun _ => 2^31) n) i := by
    rw [dig_eq, dig_eq, dig_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [d, dig_pk z hi, dig_pk (fun _ _ => by norm_num) hi] at k
  have := Nat.and_le_left (n := g i + 2^31 - f i) (m := 2^31)
  rw [k] at this
  have := hf i hi
  omega

/-- A packed row with `n` entries below `2^17`. -/
def Row (n x : ℕ) : Prop := x < 2^(32*n) ∧ ∀ i < n, dig x i < 2^17

theorem small_sound {n x : ℕ} (h : small (pk (fun _ => 2^17-1) n) x = true) : Row n x := by
  have h : x &&& pk (fun _ => 2^17-1) n = x := Nat.eq_of_beq_eq_true h
  have p : ∀ i < n, (fun _ : ℕ => 2^17-1) i < 2^32 := fun _ _ => by norm_num
  constructor
  · rw [← h]; exact Nat.and_le_right.trans_lt (pk_lt p)
  · intro i hi
    have d : dig (x &&& pk (fun _ => 2^17-1) n) i = dig x i &&& dig (pk (fun _ => 2^17-1) n) i := by
      rw [dig_eq, dig_eq, dig_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow]
    rw [h, dig_pk p hi] at d
    have := Nat.and_le_right (n := dig x i) (m := 2^17-1)
    omega

theorem ineq_sound {n O I a c l : ℕ} (hO : Row n O) (hI : Row n I) (ha : a < 2^17) (hc : c < 2^17) (hl : l ≤ 4096)
    (h : ineq (pk (fun _ => 1) n) (pk (fun _ => 2^31) n) O I a c l = true) :
    ∀ i < n, 4096 * (dig O i + c) ≤ l*a + (4096-l) * dig I i := by
  have e1 : Nat.mul 4096 (Nat.add O (Nat.mul c (pk (fun _ => 1) n))) = pk (fun i => 4096*(dig O i + c)) n := by
    show 4096 * (O + c * pk (fun _ => 1) n) = _
    conv_lhs => rw [← unpack O n hO.1]
    simp only [pk, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : Nat.add (Nat.mul (Nat.mul l a) (pk (fun _ => 1) n)) (Nat.mul (Nat.sub 4096 l) I) =
      pk (fun i => l*a + (4096-l) * dig I i) n := by
    show l*a * pk (fun _ => 1) n + (4096-l) * I = _
    conv_lhs => rw [← unpack I n hI.1]
    simp only [pk, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ineq, e1, e2] at h
  refine lane_sound (fun i hi => ?_) (fun i hi => ?_) h
  · have := hO.2 i hi; omega
  · have := hI.2 i hi
    have a1 : l*a ≤ l*2^17 := Nat.mul_le_mul_left _ ha.le
    have a2 : (4096-l) * dig I i ≤ (4096-l)*2^17 := Nat.mul_le_mul_left _ this.le
    have a3 : l*2^17 + (4096-l)*2^17 = 4096*2^17 := by rw [← add_mul]; congr 1; omega
    omega

/-- The number behind a table entry. -/
noncomputable def val (x : ℕ) : ℝ := ((x:ℝ) - 65536)/131072

theorem ineq_real {o i a c l : ℕ} (hl : l ≤ 4096) (h : 4096 * (o + c) ≤ l*a + (4096-l) * i) :
    val o ≤ (l:ℝ)/4096 * val a + (1-(l:ℝ)/4096) * val i - (c:ℝ)/131072 := by
  have h : ((4096 * (o + c) : ℕ):ℝ) ≤ ((l*a + (4096-l) * i : ℕ):ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hl] at h
  simp only [val]
  have e : (l:ℝ)/4096 * (((a:ℝ)-65536)/131072) + (1-(l:ℝ)/4096) * (((i:ℝ)-65536)/131072) - (c:ℝ)/131072 -
    ((o:ℝ)-65536)/131072 = ((l*a + (4096-l)*i) - 4096*(o+c))/(4096*131072) := by ring
  have : 0 ≤ (((l:ℝ)*a + (4096-l)*i) - 4096*(o+c))/(4096*131072) := div_nonneg (by linarith) (by norm_num)
  linarith

/-! ### Weights -/

theorem weight_eq {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) :
    (num (14*W4-2*b) b : ℝ) / den (14*W4-2*b) b = 4096 * mS ((b:ℝ)/W4 - 1)^2 := by
  have n1 : num (14*W4-2*b) b = 409600 * ((14*W4-2*b)*(14*W4-2*b) * (b*b)) := rfl
  have d1 : den (14*W4-2*b) b = ((14*W4-2*b)*(14*W4-2*b) + 25*(b*b))^2 := rfl
  have W0 : (W4:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have Wp : (0:ℝ) < W4 := by exact_mod_cast hW
  rw [n1, d1]
  push_cast [Nat.cast_sub (show 2*b ≤ 14*W4 by omega)]
  have hD := (mD_pos ((b:ℝ)/W4-1)).ne'
  have e : ((14*(W4:ℝ)-2*b)*(14*W4-2*b) + 25*(b*b)) = 25*W4^2 * mD ((b:ℝ)/W4-1) := by
    rw [mD]; field_simp; ring
  rw [e, mS, div_pow, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

theorem lo_le {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : (lo W4 b : ℝ)/4096 ≤ mS ((b:ℝ)/W4 - 1)^2 := by
  have : (lo W4 b : ℝ) ≤ (num (14*W4-2*b) b : ℝ) / den (14*W4-2*b) b := Nat.cast_div_le
  rw [weight_eq hW hb] at this
  linarith

theorem mS_sq_le (u : ℝ) : mS u^2 ≤ 1 := by nlinarith [m_circle u, sq_nonneg (mC u)]

theorem lo_le' {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : lo W4 b ≤ 4096 := by
  have := lo_le hW hb
  have := mS_sq_le ((b:ℝ)/W4 - 1)
  have : (lo W4 b : ℝ) ≤ 4096 := by linarith
  exact_mod_cast this

theorem hi_le (W4 b : ℕ) : hi W4 b ≤ 4096 := by
  rw [hi]
  cases h : Nat.ble 4096 (lo W4 b) with
  | true => simp
  | false =>
    have : ¬ 4096 ≤ lo W4 b := fun k => by rw [Nat.ble_eq_true_of_le k] at h; cases h
    show lo W4 b + 1 ≤ 4096
    omega

theorem le_hi {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : mS ((b:ℝ)/W4 - 1)^2 ≤ (hi W4 b : ℝ)/4096 := by
  rw [hi]
  cases h : Nat.ble 4096 (lo W4 b) with
  | true =>
    simp only [cond_true]; push_cast; linarith [mS_sq_le ((b:ℝ)/W4 - 1)]
  | false =>
    have k : (num (14*W4-2*b) b : ℝ) / den (14*W4-2*b) b < (lo W4 b : ℝ) + 1 := by
      have d0 : 0 < den (14*W4-2*b) b := by
        have d1 : den (14*W4-2*b) b = ((14*W4-2*b)*(14*W4-2*b) + 25*(b*b))^2 := rfl
        have : 0 < (14*W4-2*b)*(14*W4-2*b) := Nat.mul_pos (by omega) (by omega)
        rw [d1]; positivity
      rw [div_lt_iff₀ (by exact_mod_cast d0)]
      exact_mod_cast (Nat.div_lt_iff_lt_mul d0).1 (Nat.lt_succ_self (num (14*W4-2*b) b / den (14*W4-2*b) b))
    rw [weight_eq hW hb] at k
    simp only [cond_false]; push_cast; linarith

end Theory.KitaevCut.Pack
