import Moves

/-! Parity masks, row identities, and the two symmetries of the unknown operator. -/

set_option autoImplicit false
namespace Theory.KitaevBatch

variable {d m i j x s k : ℕ} {p : Layout} {w : Witness}

theorem selected_eq {F : ℕ → Prop} [DecidablePred F] (hx : x < powR d)
    (hs : ∀ j < d, field s j = if F j then mask else 0) :
    selected d x s = enc d (fun j => if F j then val x j else 0) := by
  have hb : bias < radix := by decide
  unfold selected
  rw [← enc_fields (lt_of_le_of_lt (Nat.and_le_left (n := x) (m := s)) hx),
    ← enc_fields (lt_of_le_of_lt (Nat.and_le_left (n := bias * ones d) (m := s)) (const_lt d hb)),
    ← enc_sub]
  refine enc_congr fun j hj => ?_
  rw [field_and, field_and, hs j hj]
  by_cases h : F j
  · simp [h, field_full, field_const hb hj, val, show bias &&& mask = bias by decide]
  · simp [h]

theorem phase_choice (k j : ℕ) : phase k j = 1 ∨ phase k j = -1 := by
  induction k generalizing j with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [phase, sg]
    rcases ih (j/2) with h|h <;> rw [h] <;> split <;> norm_num

theorem phase_one (j : ℕ) : phase 1 j = sg j := by rw [phase, phase, mul_one]

theorem sg_iff (i j : ℕ) : sg i = sg j ↔ i%2 = j%2 := by
  unfold sg
  split <;> split <;> omega

theorem phase_flip (hm : 1 ≤ m) (i : ℕ) : phase m (flip i) = -phase m i := by
  cases m with
  | zero => omega
  | succ n =>
    have e : sg (flip i) = -sg i := by
      unfold sg flip
      split <;> split <;> omega
    simp only [phase, e, show flip i / 2 = i/2 by unfold flip; omega, neg_mul]

theorem selected_same (hp : layoutTest m p = true) (hk : k ≤ m)
    (hx : x < powR (2^m)) (i : ℕ) :
    selected (2^m) x ((p.par k).choose (phase k i == 1)) =
      enc (2^m) (fun j => if phase k i = phase k j then val x j else 0) := by
  apply selected_eq (F := fun j => phase k i = phase k j) hx
  intro j hj
  have hs := layout_par hp hk hj
  simp only [Filter.ok, Bool.and_eq_true, beq_iff_eq] at hs
  rcases phase_choice k i with hi|hi <;> rcases phase_choice k j with hj'|hj' <;>
    simp [Filter.choose, hi, hj', hs.1, hs.2]

theorem selected_first (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hx : x < powR (2^m)) (i : ℕ) :
    selected (2^m) x ((p.par 1).choose (sg i == 1)) =
      enc (2^m) (fun j => if i%2 = j%2 then val x j else 0) := by
  simpa only [phase_one, sg_iff] using selected_same hp hm hx i

theorem signed_eq (hp : layoutTest m p = true) (hk : k ≤ m) (hx : x < powR (2^m)) :
    signed m p k x = enc (2^m) (fun j => phase k j * val x j) := by
  have hs (j : ℕ) (hj : j < 2^m) := layout_par hp hk hj
  simp only [Filter.ok, Bool.and_eq_true, beq_iff_eq] at hs
  have hyes : ∀ j < 2^m, field (p.par k).yes j = if phase k j = 1 then mask else 0 :=
    fun j hj => (hs _ hj).1
  have hno : ∀ j < 2^m, field (p.par k).no j = if phase k j ≠ 1 then mask else 0 :=
    fun j hj => by simpa only [ne_eq, ite_not] using (hs _ hj).2
  rw [signed, selected_eq (F := fun j => phase k j = 1) hx hyes,
    selected_eq (F := fun j => phase k j ≠ 1) hx hno, ← enc_sub]
  refine enc_congr fun j hj => ?_
  rcases phase_choice k j with h|h <;> simp [h]

theorem right_eq (hp : layoutTest m p = true) (hk : k ≤ m) (hx : x < powR (2^m)) (t : ℤ) :
    rightTerm m p t k x = enc (2^m) (fun j => times t k j * val x j) := by
  rw [rightTerm, signed_eq hp hk hx]
  by_cases h : k = 0
  · simp only [h, if_true, add_zero, times, mul_assoc, enc_mul]
  · rw [if_neg h, signed_eq hp (show k-1 ≤ m by omega) hx, ← enc_mul, ← enc_mul, ← enc_add]
    refine enc_congr fun j _ => ?_
    simp only [times, if_neg h, add_mul, mul_assoc]

structure Fixed (m : ℕ) (w : Witness) : Prop where
  d : ∀ i < 2^m, Good (2^m) (w.d i)
  s : ∀ i < 2^(m-1), Good (2^(m-1)) (w.s i)

theorem fixed (hm : 1 ≤ m) (hw : every (witnessRow m p w) (2^m) = true) : Fixed m w := by
  simp only [every_spec, witnessRow, Bool.and_eq_true] at hw
  refine ⟨fun i hi => good (hw i hi).1.1.1, ?_⟩
  intro i hi
  have h := good (hw i (by have := dbl hm; omega)).1.1.2
  rwa [Nat.mod_eq_of_lt hi] at h

def matchPar (m i j : ℕ) (v : ℤ) : ℤ := if phase m i = phase m j then v else 0
def rep (m : ℕ) (b : Code) (i j : ℕ) := val (b (i % 2^(m-1))) (j % 2^(m-1))

theorem repeat_spec {b : Code} (hm : 1 ≤ m) (hb : ∀ k < 2^(m-1), Good (2^(m-1)) (b k))
    (i : ℕ) (hj : j < 2^m) :
    repeatRow m b i < powR (2^m) ∧ val (repeatRow m b i) j = rep m b i j := by
  have hx := (hb (i%2^(m-1)) (Nat.mod_lt _ (by positivity))).1
  exact ⟨repeat_lt hm hx, val_repeat hm hx hj⟩

theorem rep_bound {b : Code} (hb : ∀ k < 2^(m-1), Good (2^(m-1)) (b k))
    (i j : ℕ) : (rep m b i j).natAbs ≤ bias :=
  (hb _ (Nat.mod_lt _ (by positivity))).bound (Nat.mod_lt _ (by positivity))

def base (m : ℕ) (w : Witness) (i j : ℕ) :=
  val (w.d i) j - if phase m i = phase m j then 0 else rep m w.s i j

theorem d_zero (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hw : every (witnessRow m p w) (2^m) = true)
    (hi : i < 2^m) (hj : j < 2^m) (he : phase m i = phase m j) :
    val (w.d i) j = 0 := by
  have hd := (fixed hm hw).d i hi
  have ht := every_spec.mp hw i hi
  simp only [witnessRow, Bool.and_eq_true, beq_iff_eq] at ht
  have hz := ht.1.2
  rw [selected_same hp le_rfl hd.1] at hz
  refine (if_pos he : (if phase m i = phase m j then val (w.d i) j else 0) = _).symm.trans
    (enc_zero ?_ hz j hj)
  intro k hk
  have := hd.bound hk
  have : bias < radix := by decide
  split <;> omega


theorem flip_bound (hm : 1 ≤ m) (hp : layoutTest m p = true) (hi : i < 2^m) :
    flip i < 2^m := turnBound hp (k := 0) hm hi

theorem base_odd (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hw : every (witnessRow m p w) (2^m) = true)
    (hi : i < 2^m) (hj : j < 2^m) (he : phase m i = phase m j) :
    base m w i j = 0 := by rw [base, if_pos he, d_zero hm hp hw hi hj he, sub_zero]

theorem base_anti (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hw : every (witnessRow m p w) (2^m) = true)
    (hi : i < 2^m) (hj : j < 2^m) :
    base m w (flip i) j = -base m w i (flip j) := by
  have h := fixed hm hw
  have hi' := flip_bound hm hp hi
  have hr := every_spec.mp hw i hi
  simp only [witnessRow, Bool.and_eq_true, beq_iff_eq] at hr
  have he := sub_eq_zero.mpr hr.2
  rw [decode_eq (h.d _ hi').1, decode_eq (toggle_bound hp (k := 0) hm _),
    selected_same hp le_rfl (repeat_spec hm h.s (flip i) hj).1,
    selected_same hp le_rfl (toggle_bound hp (k := 0) hm _),
    ← enc_add, ← enc_add, ← enc_sub] at he
  have hz : enc (2^m) (fun j => base m w (flip i) j + base m w i (flip j)) = 0 := by
    refine Eq.trans (enc_congr ?_) he
    intro j hj
    have hj' := flip_bound hm hp hj
    rw [val_toggle hp (k := 0) hm hj, val_toggle hp (k := 0) hm hj, turn,
      (repeat_spec hm h.s (flip i) hj).2, (repeat_spec hm h.s i hj').2]
    unfold base
    rw [phase_flip hm, phase_flip hm]
    rcases phase_choice m i with h₁|h₁ <;> rcases phase_choice m j with h₂|h₂ <;>
      simp [h₁,h₂] <;> ring
  have hb (j : ℕ) (hj : j < 2^m) :
      (base m w (flip i) j + base m w i (flip j)).natAbs < radix := by
    have h₁ := (h.d _ hi').bound hj
    have h₂ := (h.d _ hi).bound (flip_bound hm hp hj)
    have h₃ := rep_bound h.s (flip i) j
    have h₄ := rep_bound h.s i (flip j)
    have : 4*bias < radix := by decide
    unfold base
    split <;> split <;> omega
  exact eq_neg_of_add_eq_zero_left (enc_zero hb hz j hj)

end Theory.KitaevBatch
