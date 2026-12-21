import Kitaev.Model

/-!
# Connectivity of the pair flips on a ring

The reference configuration has Z = -1 on every site. We record its
parity as +1. Flipping a pair of neighbors preserves parity and these
flips connect all configurations of a fixed parity. The alternating
diagonal sign below reverses the sign of each interior pair flip.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring
open ManyBitPauli
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ}

def flip (i : Fin N) (x : Bits N) : Bits N :=
  fun j => if j = i then x j + 1 else x j

@[simp] theorem flip_same (i : Fin N) (x : Bits N) : flip i x i = x i + 1 := if_pos rfl

theorem flip_other {i j : Fin N} (h : j ≠ i) (x : Bits N) : flip i x j = x j := if_neg h

@[simp] theorem flip_twice (i : Fin N) (x : Bits N) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flip_same, flip_same, add_assoc, show (1 : Fin 2) + 1 = 0 by decide, add_zero]
  rw [flip_other h, flip_other h]

def z (a : Fin 2) : ℝ := if a = 0 then 1 else -1

theorem z_flip (a : Fin 2) : z (a+1) = -z a := by
  fin_cases a
  · norm_num [z]
  · change z (1+1) = -z 1
    rw [show (1 : Fin 2) + 1 = 0 by decide]
    norm_num [z]
theorem z_sq (a : Fin 2) : z a * z a = 1 := by unfold z; split <;> norm_num

def paritySign (x : Bits N) : ℝ := ∏ i, -z (x i)
def gauge (x : Bits N) : ℝ := ∏ i, (-z (x i))^i.val

abbrev negative (x : Bits N) := paritySign x = -1

theorem gauge_sq (x : Bits N) : gauge x * gauge x = 1 := by
  unfold gauge
  rw [← Finset.prod_mul_distrib]
  simp only [← mul_pow, neg_mul_neg, z_sq, one_pow, Finset.prod_const_one]

private theorem flip_sign (f : Fin N → ℕ) (x : Bits N) (i : Fin N) :
    (∏ j, (-z (flip i x j))^(f j)) = (-1 : ℝ)^(f i) * ∏ j, (-z (x j))^(f j) := by
  have e (j : Fin N) : (-z (flip i x j))^(f j) =
      (if i = j then (-1 : ℝ)^(f j) else 1) * (-z (x j))^(f j) := by
    by_cases h : i = j
    · subst j
      rw [flip_same, z_flip, if_pos rfl, ← mul_pow, neg_one_mul]
    rw [flip_other (Ne.symm h), if_neg h, one_mul]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq]

@[simp] theorem parity_flip (i : Fin N) (x : Bits N) :
    paritySign (flip i x) = -paritySign x := by
  simpa [paritySign] using flip_sign (fun _ => 1) x i

theorem gauge_flip (i : Fin N) (x : Bits N) :
    gauge (flip i x) = (-1 : ℝ)^i.val * gauge x := flip_sign Fin.val x i

theorem parity_vacuum : paritySign (fun _ : Fin N => 1) = 1 := by simp [paritySign, z]
theorem gauge_vacuum : gauge (fun _ : Fin N => 1) = 1 := by simp [gauge, z]

variable [NeZero N]

def pairFlip (i : Fin N) (x : Bits N) : Bits N := flip (i+1) (flip i x)

@[simp] theorem parity_pair (i : Fin N) (x : Bits N) :
    paritySign (pairFlip i x) = paritySign x := by simp [pairFlip]

private theorem toggle {a b : Fin 2} (h : a ≠ b) : a+1 = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact (h rfl).elim

omit [NeZero N] in
private theorem flip_comm (i j : Fin N) (x : Bits N) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split <;> split <;> rfl

private theorem closer {i a : Fin N} (h : i ≠ a) :
    (i-1-a).val < (i-a).val := by
  have he := sub_ne_zero.mpr h
  rw [sub_right_comm, Fin.val_sub_one_of_ne_zero he]
  exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr he)) Nat.one_pos

omit [NeZero N] in
private theorem active {x : Bits N} (h : negative x) : ∃ i, x i = 0 := by
  by_contra! hn
  have e : x = fun _ => 1 := funext fun j => Fin.eq_one_of_ne_zero _ (hn j)
  rw [e, negative, parity_vacuum] at h
  norm_num at h

/-- If site a is occupied, flips on all bonds avoiding a are possible.
Enable the previous site as needed, make the flip, then undo the helper. -/
private theorem enabled {P : Bits N → Prop}
    (h : ∀ j x, P x → x j = 0 → P (pairFlip (j+1) x))
    {a i : Fin N} (hi : i ≠ a) (hj : i+1 ≠ a) {x : Bits N}
    (hx : P x) (ha : x a = 0) : P (pairFlip i x) := by
  by_cases e : x (i-1) = 0
  · simpa only [sub_add_cancel] using h (i-1) x hx e
  have hn : i-1 ≠ a := fun he => e (he.symm ▸ ha)
  have hs {y : Bits N} (hp : P y) (hy : y a = 0) : P (pairFlip (i-1) y) :=
    enabled h hn (by simpa only [sub_add_cancel] using hi) hp hy
  have hh : P (pairFlip (i-1) x) := hs hx ha
  have h₁ : pairFlip (i-1) x (i-1) = 0 := by
    rw [pairFlip, sub_add_cancel, flip_other (show i-1 ≠ i by
      intro w
      have z := closer hi
      rw [w] at z
      exact lt_irrefl _ z), flip_same, toggle e]
  have h₂ : P (pairFlip i (pairFlip (i-1) x)) := by
    simpa only [sub_add_cancel] using h (i-1) _ hh h₁
  have h₃ := hs h₂ (by
    rw [pairFlip, pairFlip, sub_add_cancel, flip_other hj.symm, flip_other hi.symm,
      flip_other hi.symm, flip_other hn.symm, ha])
  simpa only [pairFlip, flip_comm, flip_twice] using h₃
termination_by (i-a).val
decreasing_by exact closer hi

/-- Transfer a toggle along the arc that starts at a+1 and avoids a. -/
private theorem along {P : Bits N → Prop}
    (h : ∀ j x, P x → x j = 0 → P (pairFlip (j+1) x))
    {a i : Fin N} (hi : i ≠ a) {x : Bits N}
    (hx : P x) (ha : x a = 0) (he : a+1 ≠ a) : P (flip i (flip (a+1) x)) := by
  by_cases e : i-1 = a
  · simpa only [← sub_eq_iff_eq_add.mp e, flip_twice] using hx
  have t := along h e hx ha he
  have v := enabled h e (by simpa only [sub_add_cancel] using hi) t
    (by rw [flip_other (Ne.symm e), flip_other he.symm, ha])
  simpa only [pairFlip, sub_add_cancel, flip_twice] using v
termination_by (i-a).val
decreasing_by exact closer hi

/-- The allowed flips connect the negative sector even at α = 1/2.
First occupy the same site a as the target, then match the other
sites while keeping a occupied. Parity fixes the final bit. -/
theorem connected (hN : 2 < N) {P : Bits N → Prop}
    (h : ∀ j x, P x → x j = 0 → P (pairFlip (j+1) x))
    (hp : ∀ x, P x → negative x) {x y : Bits N} (hx : P x) (hy : negative y) : P y := by
  obtain ⟨a, ha⟩ := active hy
  have h1 : (1 : Fin N) ≠ 0 := by
    have e : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact Fin.val_ne_zero_iff.mp (by omega)
  have h2 : (2 : Fin N) ≠ 0 := by
    have e : (2 : Fin N).val = 2 := Nat.mod_eq_of_lt hN
    exact Fin.val_ne_zero_iff.mp (by omega)
  have he : a+1 ≠ a := fun h => h1 (add_eq_left.mp h)
  have seed : ∃ v, P v ∧ v a = 0 := by
    by_cases hz : x a = 0
    · exact ⟨_, hx, hz⟩
    obtain ⟨b, hb⟩ := active (hp x hx)
    have ne : a ≠ b := by rintro rfl; contradiction
    by_cases hb' : a+1 = b
    · subst b
      have w : a-1 ≠ a+1 := by
        intro e
        have z : a = a+(1+1) := by rw [← add_assoc, ← e, sub_add_cancel]
        exact h2 (by simpa [one_add_one_eq_two] using (add_eq_left.mp z.symm))
      refine ⟨_, enabled h w (by simpa only [sub_add_cancel] using ne) hx hb, ?_⟩
      rw [pairFlip, sub_add_cancel, flip_same, flip_other (show a ≠ a-1 by
        intro e
        apply he
        exact (congrArg (·+1) e).trans (sub_add_cancel ..)), toggle hz]
    refine ⟨_, enabled h ne hb' hx hb, ?_⟩
    rw [pairFlip, flip_other he.symm, flip_same, toggle hz]
  have match_bits (s : Finset (Fin N)) :
      ∃ v, P v ∧ v a = 0 ∧ ∀ i ∈ s, i ≠ a+1 → v i = y i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv, hv₀⟩ := seed
      exact ⟨_, hv, hv₀, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v, hv, hv₀, hvy⟩ := ih
      by_cases h₀ : i ≠ a+1 ∧ v i ≠ y i
      · have u : i ≠ a := by rintro rfl; exact h₀.2 (hv₀.trans ha.symm)
        refine ⟨_, along h u hv hv₀ he, ?_, ?_⟩
        · rw [flip_other u.symm, flip_other he.symm, hv₀]
        intro j hj hj₀
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [flip_same, flip_other h₀.1, toggle h₀.2]
        · rw [flip_other (show j ≠ i from fun e => hi (e ▸ hj)), flip_other hj₀, hvy j hj hj₀]
      · refine ⟨v, hv, hv₀, ?_⟩
        intro j hj hj₀
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact by_contra fun h' => h₀ ⟨hj₀, h'⟩
        · exact hvy j hj hj₀
  obtain ⟨v, hv, _, eq⟩ := match_bits Finset.univ
  by_cases h₀ : v (a+1) = y (a+1)
  · have e : v = y := funext fun j => if w : j = a+1 then w ▸ h₀ else eq j (Finset.mem_univ _) w
    exact e ▸ hv
  · have e : flip (a+1) v = y := by
      funext j
      by_cases w : j = a+1
      · subst j
        rw [flip_same, toggle h₀]
      rw [flip_other w, eq j (Finset.mem_univ _) w]
    rw [← e, negative, parity_flip, hp v hv] at hy
    norm_num at hy

end
end Theory.KitaevPauli.Ring
