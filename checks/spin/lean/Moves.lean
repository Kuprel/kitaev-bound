import Fields

/-! Field permutations and selection by parity. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset

variable {d m i j k x y : ℕ} {a : Move} {l : List Move} {p : Layout}

theorem Move.spec (h : a.ok d i = true) (x : ℕ) :
    a.eval x < powR d ∧ a.src i < d ∧ field (a.eval x) i = field x (a.src i) := by
  simp only [Move.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,cases⟩ := h
  refine ⟨?_,h4,?_⟩
  · simp only [powR, Nat.shiftLeft_eq, one_mul] at h1 h2 h3 ⊢
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.and_lt_two_pow _ h1) (Nat.and_lt_two_pow _ h2)) (Nat.and_lt_two_pow _ h3)
  · rw [Move.eval, field_or, field_or, field_and, field_and, field_and]
    simp only [and_assoc, or_assoc] at cases
    rcases cases with (⟨h1,h2,h3⟩|⟨h1,h2,h3,hi⟩|⟨h1,h2,h3⟩)
    · simp [h1,h2,h3,field_full,Move.src,field_right]
    · simp [h1,h2,h3,field_full,Move.src,field_left _ hi,show 0 ≠ mask by decide]
    · simp [h1,h2,h3,field_full,Move.src,show 0 ≠ mask by decide]

theorem route_field (h : routeOK d l i j = true) (x : ℕ) :
    field (route l x) i = field x j := by
  induction l generalizing i with
  | nil => simp only [routeOK, beq_iff_eq] at h; rw [route, h]
  | cons a l ih =>
    rw [routeOK, Bool.and_eq_true] at h
    rw [route, (a.spec h.1 _).2.2, ih h.2]

theorem route_bound (h : routeOK d l i j = true) (hx : x < powR d) :
    route l x < powR d := by
  cases l with
  | nil => exact hx
  | cons a l =>
    rw [routeOK, Bool.and_eq_true] at h
    exact (a.spec h.1 _).1

theorem layout_par (h : layoutTest m p = true) (hk : k ≤ m) (hj : j < 2^m) :
    (p.par k).ok j (phase k j == 1) = true := by
  simp only [layoutTest, Bool.and_eq_true, every_spec] at h
  exact h.1.1 _ (by omega) _ hj

theorem layout_toggle (h : layoutTest m p = true) (hk : k < m) (hj : j < 2^m) :
    (p.toggles k).ok (2^m) j = true ∧ (p.toggles k).src j = turn k j := by
  simp only [layoutTest, Bool.and_eq_true, every_spec, beq_iff_eq] at h
  exact h.1.2 _ hk _ hj

theorem layout_rot (h : layoutTest m p = true) (hj : j < 2^m) :
    routeOK (2^m) p.rotate j (j/2+j%2*2^(m-1)) = true := by
  simp only [layoutTest, Bool.and_eq_true, every_spec] at h
  exact h.2 _ hj

theorem turn_spec (h : layoutTest m p = true) (hk : k < m) (hj : j < 2^m) (x : ℕ) :
    (p.toggles k).eval x < powR (2^m) ∧ turn k j < 2^m ∧
    field ((p.toggles k).eval x) j = field x (turn k j) := by
  obtain ⟨ha,hb⟩ := layout_toggle h hk hj
  rw [← hb]
  exact Move.spec ha x

theorem turnBound (h : layoutTest m p = true) (hk : k < m) (hj : j < 2^m) :
    turn k j < 2^m := (turn_spec h hk hj 0).2.1

theorem toggle_bound (h : layoutTest m p = true) (hk : k < m) (x : ℕ) :
    (p.toggles k).eval x < powR (2^m) := (turn_spec h hk (j := 0) (by positivity) x).1

theorem val_toggle (h : layoutTest m p = true) (hk : k < m) (hj : j < 2^m) (x : ℕ) :
    val ((p.toggles k).eval x) j = val x (turn k j) := by
  rw [val, (turn_spec h hk hj x).2.2, val]

theorem dbl (hm : 1 ≤ m) : 2^m = 2^(m-1) + 2^(m-1) := by
  rcases m with _|m
  · omega
  · simp [pow_succ, mul_two]

theorem div_lt (hm : 1 ≤ m) (hi : i < 2^m) : i/2 < 2^(m-1) := by
  have := dbl hm
  omega

theorem repeat_lt (hm : 1 ≤ m) (hx : x < powR (2^(m-1))) :
    repeated m x < powR (2^m) := by
  rw [repeated, powR_eq, dbl hm, powR_eq, pow_add]
  rw [powR_eq] at hx
  have := Nat.mul_le_mul_right (radix ^ 2^(m-1)) hx
  rw [Nat.succ_mul] at this
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem repeat_field (hm : 1 ≤ m) (hx : x < powR (2^(m-1))) (hj : j < 2^m) :
    field (repeated m x) j = field x (j % 2^(m-1)) := by
  let h := 2^(m-1)
  have hz : 0 < h := by unfold h; positivity
  have hj' : j < h+h := dbl hm ▸ hj
  rw [powR_eq] at hx
  change x < radix^h at hx
  have he : repeated m x = x + radix^h*x := by
    rw [repeated, powR_eq]
    unfold h
    ring
  rw [he]
  by_cases hl : j < h
  · rw [Nat.mod_eq_of_lt hl, field_eq, field_eq, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self x, ← pow_succ]
    have hd : radix^(j+1) ∣ radix^h*x :=
      dvd_mul_of_dvd_left (pow_dvd_pow radix hl) x
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hl)
    have hk : k < h := by omega
    change field _ _ = field x ((h+k)%h)
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk, field_eq, field_eq, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
      Nat.div_eq_of_lt hx, zero_add]

theorem val_repeat (hm : 1 ≤ m) (hx : x < powR (2^(m-1))) (hj : j < 2^m) :
    val (repeated m x) j = val x (j % 2^(m-1)) := by rw [val, repeat_field hm hx hj, val]

theorem stretch_spec {b : Code} (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hx : b (i/2) < powR (2^(m-1))) (hj : j < 2^m) :
    stretched m p b i < powR (2^m) ∧ val (stretched m p b i) j = val (b (i/2)) (j/2) := by
  have hr := layout_rot hp hj
  refine ⟨route_bound hr (repeat_lt hm hx), ?_⟩
  have ht : j/2 + j%2*2^(m-1) < 2^m := by
    have := div_lt hm hj
    have := dbl hm
    rcases Nat.mod_two_eq_zero_or_one j with h|h <;> rw [h] <;> simp only [zero_mul, one_mul] <;> omega
  rw [stretched, val, route_field hr, repeat_field hm hx ht, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (div_lt hm hj), val]

end Theory.KitaevBatch
