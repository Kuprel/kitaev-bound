import Kitaev.Gap.Ops
import Kitaev.Cut.Right

/-! Both soft ends of a chain of spins. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section
variable {g : ℝ} {n : ℕ}

theorem Jo_sq (k : ℕ) (φ : ℕ → ℝ) (x : ℕ) : (Jo k * Jo k) φ x = φ x := by rw [JJ]; rfl
theorem Lo_sq (k : ℕ) (φ : ℕ → ℝ) (x : ℕ) : (Lo k * Lo k) φ x = φ x := by rw [LL]; rfl

theorem Lm_left (c : ℕ) (φ : ℕ → ℝ) (x : ℕ) : Soft.Lm (sc 1) Lo c φ x = sl x c * φ x := by
  rcases c with _ | c
  · show sc 1 φ x = _; rw [sc_apply, sl, if_pos rfl]
  · show ss x (c+1) * φ x = _; rw [sl, if_neg (by omega)]

/-- **Soft left end on words.** -/
theorem soft_left {c : ℕ} (hc : c < n) {Λ : Op} (sΛ : Sy n Λ) (cL : ∀ i < c, Commute Λ (Lo i))
    (cJ : ∀ i < c, Commute Λ (Jo i)) (φ : ℕ → ℝ) :
    0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range c, hh g n k φ + ∑ x ∈ range (2^n), (Λ φ x)^2 -
      2 * ∑ x ∈ range (2^n), sl x c * φ x * Λ φ x := by
  have s := soft_sum (l := 1) (n := n) (rel g c) (fun i _ => Lo_sy n i)
      (fun i hi => Jo_sy (by omega)) le_rfl sΛ cL cJ φ
  have e : ∀ k ∈ range c, ∑ x ∈ range (2^n), φ x * Soft.h (sc 1) (sc g) Lo Jo k φ x = hh g n k φ :=
    fun k _ => by
    refine sum_congr rfl fun x _ => ?_
    have j : (Jo k * Soft.Lm (sc 1) Lo k) φ x = sl x k * φ (x ^^^ ((2:ℕ) <<< k)) := by
      show Soft.Lm (sc 1) Lo k φ (x ^^^ ((2:ℕ) <<< k)) = _; rw [Lm_left, sl_flip]
    rw [h_apply, Jo_sq, Lm_left, j, Jo_apply]
    rcases sl_sq x k with h | h <;> rw [h] <;> ring
  rw [sum_congr rfl e] at s
  simp only [Lm_left, one_pow, one_mul] at s
  exact s

/-- `Λ` acts on the spins `0, …, a` and keeps the spin `a`. -/
def Keep (a : ℕ) (Λ : Mat) : Prop := ∀ u < 2^(a+1), ∀ w < 2^(a+1), sgnb u a ≠ sgnb w a → Λ u w = 0

def actO (a : ℕ) (Λ : Mat) : Op where
  toFun φ := act a Λ φ
  map_add' _ _ := by funext x; simp [act, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext x
    simp only [act, mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => by ring

theorem split_at {a : ℕ} (x : ℕ) :
    x % 2^a + 2^a*(x/2^a) = x ∧ x % 2^a < 2^a := ⟨Nat.mod_add_div _ _, Nat.mod_lt _ (by positivity)⟩

theorem xor_high {a k u y : ℕ} (hu : u < 2^a) (h : a ≤ k+1) :
    (u+2^a*y) ^^^ ((2:ℕ) <<< k) = u + 2^a*(y ^^^ 2^(k+1-a)) := by
  have e : (2:ℕ) <<< k = (2^(k+1-a)) <<< a := by
    rw [two_shl, Nat.shiftLeft_eq, ← pow_add]; congr 1; omega
  obtain ⟨m, h1, h2⟩ : ∃ m, y < 2^m ∧ 2^(k+1-a) < 2^m := by
    refine ⟨y+(k+1-a)+1, ?_, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [e]; simpa using xor_mid (v := 0) hu h1 h2

theorem actO_J {a k : ℕ} (Λ : Mat) (h : a ≤ k) : Commute (actO (a+1) Λ) (Jo k) := by
  ext φ x
  show act (a+1) Λ (fun x => φ (x ^^^ ((2:ℕ) <<< k))) x = act (a+1) Λ φ (x ^^^ ((2:ℕ) <<< k))
  obtain ⟨e, l⟩ := split_at (a := a+1) x
  conv_rhs => rw [← e, xor_high l (by omega), act_apply _ _ l]
  rw [act]
  exact sum_congr rfl fun w hw => by rw [xor_high (mem_range.1 hw) (by omega)]

theorem sgnb_low {a u y i : ℕ} (hu : u < 2^a) (h : i < a) : sgnb (u+2^a*y) i = sgnb u i := by
  rw [sgnb, sgnb, add_comm, Nat.testBit_two_pow_mul_add _ hu, if_pos h]
theorem sgnb_high {a u y i : ℕ} (hu : u < 2^a) (h : a ≤ i) : sgnb (u+2^a*y) i = sgnb y (i-a) := by
  rw [sgnb, sgnb, add_comm, Nat.testBit_two_pow_mul_add _ hu, if_neg (by omega : ¬ i < a)]

theorem actO_L {a k : ℕ} {Λ : Mat} (hΛ : Keep a Λ) (h : a ≤ k) : Commute (actO (a+1) Λ) (Lo k) := by
  ext φ x
  show act (a+1) Λ (fun x => ss x (k+1) * φ x) x = ss x (k+1) * act (a+1) Λ φ x
  obtain ⟨e, l⟩ := split_at (a := a+1) x
  rw [act, act, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw := mem_range.1 hw
  by_cases c : sgnb (x%2^(a+1)) a = sgnb w a
  · have : ss (w+2^(a+1)*(x/2^(a+1))) (k+1) = ss x (k+1) := by
      conv_rhs => rw [← e]
      rw [ss, ss, Nat.add_sub_cancel, sgnb_high (i := k+1) hw (by omega),
          sgnb_high (i := k+1) l (by omega)]
      congr 1
      rcases Nat.eq_or_lt_of_le h with e' | e'
      · rw [← e', sgnb_low hw (by omega), sgnb_low l (by omega), c]
      · rw [sgnb_high hw (by omega), sgnb_high l (by omega)]
    rw [this]; ring
  · rw [hΛ _ l w hw c]; ring

theorem actO_sy {a : ℕ} {Λ : Mat} (h : a ≤ n) (sΛ : ∀ u < 2^a, ∀ w < 2^a, Λ u w = Λ w u) :
    Sy n (actO a Λ) := fun φ ψ => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  show ∑ x ∈ range (2^(a+m)), act a Λ φ x * ψ x = ∑ x ∈ range (2^(a+m)), φ x * act a Λ ψ x
  rw [split_pow, split_pow, sum_comm, sum_comm (s := range (2^a))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun u hu => by rw [act_apply Λ φ (mem_range.1 hu), sum_mul]]
  conv_rhs => rw [sum_congr rfl fun u hu => by rw [act_apply Λ ψ (mem_range.1 hu), mul_sum]]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
  rw [sΛ w (mem_range.1 hw) u (mem_range.1 hu)]; ring

/-- **Soft right end on words.** `Λ` acts on the spins `0, …, a`. -/
theorem soft_right {a : ℕ} (ha : a+1 < n) {Λ : Mat} (sΛ : ∀ u < 2^(a+1), ∀ w < 2^(a+1), Λ u w
    = Λ w u) (kΛ : Keep a Λ) (φ : ℕ → ℝ) :
    0 ≤ ∑ k ∈ range (n-2-a), hh g n (a+1+k) φ + ∑ x ∈ range (2^n), (g - sl x (n-1))^2 * φ x^2 +
      ∑ x ∈ range (2^n), act (a+1) Λ φ x^2 - 2 * ∑ x ∈ range (2^n),
      φ x * act (a+1) Λ φ (x ^^^ ((2:ℕ) <<< a)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a+2+m := ⟨n-(a+2), by omega⟩
  have s := soft_sum (l := 0) (n := a+2+m) (Λ := actO (a+1) Λ) (rel' g (a+m+1))
      (fun i _ => Jo_sy (by omega)) (fun i _ => Lo_sy _ _)
    (c := m+1) (by omega) (actO_sy (by omega) sΛ) (fun i _ => actO_J Λ (by omega))
        (fun i _ => actO_L kΛ (by omega)) φ
  set L : ℕ → Op := fun k => Jo (a+m+1-1-k)
  set J : ℕ → Op := fun k => Lo (a+m+1-1-k)
  have e0 : ∑ x ∈ range (2^(a+2+m)), φ x * Soft.h (sc 0) (sc g) L J 0 φ x = ∑ x ∈ range (2^(a+2+m)),
      (g - sl x (a+2+m-1))^2 * φ x^2 := by
    refine sum_congr rfl fun x _ => ?_
    have z : ∀ ψ : ℕ → ℝ, sc 0 ψ = 0 := fun ψ => funext fun y => by rw [sc_apply, zero_mul]; rfl
    have j : (J 0 * Soft.Lm (sc 0) L 0) φ x = 0 := by show J 0 (sc 0 φ) x = 0; rw [z, map_zero]; rfl
    have l0 : Soft.Lm (sc 0) L 0 φ x = 0 := congrFun (z φ) x
    rw [h_apply, j, l0, show J 0 = Lo (a+m) from rfl, Lo_sq, Lo_apply, sl, if_neg (by omega),
        show a+2+m-1 = a+m+1 by omega]
    rcases ss_sq x (a+m+1) with h | h <;> rw [h] <;> ring
  have e1 : ∀ k ∈ range m, ∑ x ∈ range (2^(a+2+m)), φ x * Soft.h (sc 0) (sc g) L J (k+1) φ x
      = hh g (a+2+m) (a+1+(m-1-k)) φ := by
    intro k hk
    have hk := mem_range.1 hk
    refine sum_congr rfl fun x _ => ?_
    have t : L k = Jo (a+1+(m-1-k)) := by show Jo _ = _; congr 1; omega
    have t' : J (k+1) = Lo (a+(m-1-k)) := by show Lo _ = _; congr 1; omega
    have j : (J (k+1) * Soft.Lm (sc 0) L (k+1)) φ x = ss x (a+(m-1-k)+1) * φ
        (x ^^^ ((2:ℕ) <<< (a+1+(m-1-k)))) := by
      show J (k+1) (L k φ) x = _; rw [t, t']; rfl
    rw [h_apply, j, show Soft.Lm (sc 0) L (k+1) = L k from rfl, t, t', Lo_sq, Lo_apply, Jo_apply,
        sl, if_neg (by omega),
      show a+(m-1-k)+1 = a+1+(m-1-k) by omega]
    rcases ss_sq x (a+1+(m-1-k)) with h | h <;> rw [h] <;> ring
  have e2 : Soft.Lm (sc 0) L (m+1) = Jo a := by show Jo _ = _; congr 1; omega
  have e3 : ∑ k ∈ range m, hh g (a+2+m) (a+1+(m-1-k)) φ = ∑ k ∈ range m, hh g (a+2+m) (a+1+k) φ :=
    sum_range_reflect (fun k => hh g (a+2+m) (a+1+k) φ) m
  have e4 : ∑ x ∈ range (2^(a+2+m)), Jo a φ x * act (a+1) Λ φ x = ∑ x ∈ range (2^(a+2+m)),
      φ x * act (a+1) Λ φ (x ^^^ ((2:ℕ) <<< a)) :=
    Jo_sy (show a+1 < a+2+m by omega) φ (act (a+1) Λ φ)
  rw [sum_range_succ', e0, sum_congr rfl e1, e3, e2] at s
  rw [show a+2+m-2-a = m by omega, ← e4]
  have s' : 0 ≤ 0^2 * ∑ x ∈ range (2^(a+2+m)), φ x^2 + (∑ k ∈ range m, hh g (a+2+m) (a+1+k) φ +
    ∑ x ∈ range (2^(a+2+m)), (g - sl x (a+2+m-1))^2 * φ x^2) + ∑ x ∈ range (2^(a+2+m)),
        act (a+1) Λ φ x^2 -
      2 * ∑ x ∈ range (2^(a+2+m)), Jo a φ x * act (a+1) Λ φ x := s
  rw [zero_pow two_ne_zero, zero_mul, zero_add] at s'
  exact_mod_cast s'

/-- The first `c` bonds, from below. -/
theorem left_low {e : ℝ} (he : 0 ≤ e) {c : ℕ} (hc : c < n) (φ : ℕ → ℝ) :
    e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ ∑ k ∈ range c, hh (1+e) n k φ + ∑ x ∈ range (2^n),
    (1+e - sl x c)^2 * φ x^2 := by
  have s : 0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range c, hh (1+e) n k φ + ∑ x ∈ range (2^n), φ x^2 -
      2 * ∑ x ∈ range (2^n), sl x c * φ x * φ x :=
        soft_left (g := 1+e) hc (Λ := 1) Sy.one (fun _ _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) φ
  have t : ∑ x ∈ range (2^n), (e^2 * φ x^2 + (φ x^2 + φ x^2 - 2*(sl x c * φ x * φ x)))
      ≤ ∑ x ∈ range (2^n), (1+e - sl x c)^2 * φ x^2 := by
    refine sum_le_sum fun x _ => ?_
    rcases sl_sq x c with h | h <;> rw [h] <;> nlinarith
        [sq_nonneg (φ x), mul_nonneg he (sq_nonneg (φ x))]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at t
  linarith

/-- The chain has no negative energy. -/
theorem En_pos {e : ℝ} (he : 0 ≤ e) (hn : 1 ≤ n) (φ : ℕ → ℝ) :
    e^2 * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ :=
  left_low he (by omega) φ

end
end Theory.KitaevGap.Window
