import Kitaev.Cut.Noise
import Kitaev.Cut.Bottom

/-! The change of a run in the coordinates of the stored vectors. The rows `f0 ≤ i < d` of the tensors are
indicator functions of words; only lower bounds are needed. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

theorem mdl {a n b : ℕ} (h : b < n) : (a*n+b)%n = b := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

section point
variable {d h : ℕ} (F : Fam d (h+1))
/-- A single word from one step to the next. -/
theorem point_vec {z v0 : ℕ} (hz : z < d) (hv : v0 < 2^(h+1)) (b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = v0 then 1 else 0)
    (hR : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0) : ∀ k, ∀ w < 2^(h+1+k), F.V k z w = if w = v0 then 1 else 0
  | 0, w, hw => b0 w hw
  | k+1, w, hw => by
    have p : 0 < 2^(h+1+k) := by positivity
    have q : 2^(h+1) ≤ 2^(h+1+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t : w/2^(h+1+k) < 2 := by rw [Nat.div_lt_iff_lt_mul p, mul_comm, ← pow_succ]; exact hw
    have l := Nat.mod_lt w p
    have e := Nat.mod_add_div w (2^(h+1+k))
    conv_lhs => rw [← e]
    rw [F.hR k z hz _ l _ t, sum_eq_single z]
    · rw [hR _ t z hz, point_vec hz hv b0 hR k _ l]
      by_cases c1 : w/2^(h+1+k) = 0
      · rw [c1, mul_zero, add_zero] at e
        rw [if_pos ⟨c1, rfl⟩, one_mul, e]
      · have : 2^(h+1+k) ≤ w := by
          by_contra H; exact c1 (Nat.div_eq_of_lt (by omega))
        rw [if_neg (by tauto), zero_mul, if_neg (by omega)]
    · intro o ho hne; rw [hR _ t o (mem_range.1 ho), if_neg (by tauto), zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn

/-- Diagonal entries at the two empty words `0`, `1`. -/
def dgM (d z a : ℕ) : Mat := fun α β => if α = β ∧ (α%(2*d)/2 = z ∨ α%(2*d)/2 = a) then 1 else 0

theorem LV_dgM {z a k r : ℕ} (hz : z < d) (ha : a < d) (hne : z ≠ a) (hr : h+1+k = r+1)
    (ez : ∀ w < 2^(h+1+k), F.V k z w = if w = 0 then 1 else 0) (ea : ∀ w < 2^(h+1+k), F.V k a w = if w = 1 then 1 else 0)
    {x y : ℕ} (hx : x < 2^(h+1+k+2)) (hy : y < 2^(h+1+k+2)) : F.LV (dgM d z a) k x y = fullM r x y := by
  obtain ⟨tx, ex, wx, -, -⟩ := Fam.parts hx
  obtain ⟨ty, ey, wy, -, -⟩ := Fam.parts hy
  have fx : full r x = if x/2%2^(h+1+k) = 0 ∨ x/2%2^(h+1+k) = 1 then 1 else 0 := by
    have : x/4%2^r = x/2%2^(h+1+k)/2 := by
      rw [hr, pow_succ', Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    rw [full, this]
    by_cases c : x/2%2^(h+1+k) = 0 ∨ x/2%2^(h+1+k) = 1
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
  have same : x = y ↔ x%2 = y%2 ∧ x/2/2^(h+1+k) = y/2/2^(h+1+k) ∧ x/2%2^(h+1+k) = y/2%2^(h+1+k) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩; rw [h2, h3, ← ey] at ex; omega
  have ix : ∀ i < d, ∀ j < d, dgM d z a (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) =
      if (x%2 = y%2 ∧ x/2/2^(h+1+k) = y/2/2^(h+1+k)) ∧ i = j ∧ (i = z ∨ i = a) then 1 else 0 := by
    intro i hi j hj
    generalize x/2/2^(h+1+k) = X at *
    generalize y/2/2^(h+1+k) = Y at *
    have l1 : 2*i+X < 2*d := by omega
    have l2 : 2*j+Y < 2*d := by omega
    have m1 : (x%2*(2*d)+(2*i+X))%(2*d)/2 = i := by rw [mdl l1]; omega
    have q : x%2*(2*d)+(2*i+X) = y%2*(2*d)+(2*j+Y) ↔ x%2 = y%2 ∧ X = Y ∧ i = j := by
      constructor
      · intro H
        have H1 := congrArg (· / (2*d)) H
        have H2 := congrArg (· % (2*d)) H
        simp only [mdl l1, mdl l2] at H2
        have p : 0 < 2*d := by omega
        simp only [mul_comm _ (2*d), Nat.mul_add_div p, Nat.div_eq_of_lt l1, Nat.div_eq_of_lt l2, add_zero] at H1
        exact ⟨H1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
    rw [dgM, m1]
    exact if_congr (by rw [q]; tauto) rfl rfl
  rw [Fam.LV, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [ix i (mem_range.1 hi) j (mem_range.1 hj)]]
  have s : ∀ i < d, ∑ j ∈ range d, (if (x%2 = y%2 ∧ x/2/2^(h+1+k) = y/2/2^(h+1+k)) ∧ i = j ∧ (i = z ∨ i = a) then (1:ℝ) else 0) *
      (F.V k i (x/2%2^(h+1+k)) * F.V k j (y/2%2^(h+1+k))) = if i = z ∨ i = a then
        (if x%2 = y%2 ∧ x/2/2^(h+1+k) = y/2/2^(h+1+k) then (1:ℝ) else 0) * (F.V k i (x/2%2^(h+1+k)) * F.V k i (y/2%2^(h+1+k))) else 0 := by
    intro i hi
    rw [sum_eq_single i]
    · by_cases c : i = z ∨ i = a
      · rw [if_pos c]; congr 1; exact if_congr (by tauto) rfl rfl
      · rw [if_neg c, if_neg (by tauto), zero_mul]
    · intro j _ hj; rw [if_neg (by tauto), zero_mul]
    · intro hn; exact absurd (mem_range.2 hi) hn
  rw [sum_congr rfl fun i hi => s i (mem_range.1 hi), ← sum_filter,
    show (range d).filter (fun i => i = z ∨ i = a) = {z, a} from by
      ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      exact ⟨fun H => H.2, fun H => ⟨by rcases H with H | H <;> rw [H] <;> assumption, H⟩⟩,
    sum_pair hne, ez _ wx, ez _ wy, ea _ wx, ea _ wy, fullM, fx]
  by_cases c : x = y
  · subst c
    rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
    by_cases c0 : x/2%2^(h+1+k) = 0
    · simp [c0]
    · by_cases c1 : x/2%2^(h+1+k) = 1 <;> simp [c0, c1]
  · rw [if_neg c]
    by_cases c0 : x%2 = y%2 ∧ x/2/2^(h+1+k) = y/2/2^(h+1+k)
    · have c2 : ¬ x/2%2^(h+1+k) = y/2%2^(h+1+k) := fun H => c (same.2 ⟨c0.1, c0.2, H⟩)
      rw [if_pos c0]
      by_cases a0 : x/2%2^(h+1+k) = 0
      · rw [a0] at c2 ⊢; simp [Ne.symm (fun H => c2 H.symm : ¬ y/2%2^(h+1+k) = 0)]
        intro H; exact absurd H.symm c2
      · by_cases a1 : x/2%2^(h+1+k) = 1
        · rw [a1] at c2 ⊢; simp
          intro H; exact c2 H.symm
        · simp [a0, a1]
    · rw [if_neg c0]; ring
end point

/-! ### Lower bounds for the change of a run -/
section touch
variable {d h wt s w su T : ℕ} {Rc Lc Uc : Code} (t : Ten d (h+1) wt s w su T Rc Lc Uc)

/-- The value one is reached through ones of the tensors. -/
def hit (d f0 nb wt s w su T : ℕ) (Rc Uc : Code) : ℕ → ℕ → ℕ → Bool
  | 0, i, x => decide (iM w su Uc i x = 2^(T*nb))
  | k+1, i, x => (List.range (d-f0)).any fun o =>
      decide (iM wt s Rc i (2*(f0+o)+x/2^(nb+k)) = 2^T) && hit d f0 nb wt s w su T Rc Uc k (f0+o) (x%2^(nb+k))

/-- The rows from `f0` on are nonnegative and closed under the tensors. -/
structure FamPos (d f0 nb wt s w su : ℕ) (Rc Uc : Code) : Prop where
  u : ∀ i < d, f0 ≤ i → ∀ x < 2^nb, 0 ≤ iM w su Uc i x
  r : ∀ i < d, f0 ≤ i → ∀ q < 2, ∀ o < d, 0 ≤ iM wt s Rc i (2*o+q) ∧ (o < f0 → iM wt s Rc i (2*o+q) = 0)

variable {f0 : ℕ} (hp : FamPos d f0 (h+1) wt s w su Rc Uc)

include hp in
theorem V_term {k i x o : ℕ} (hi : i < d) (fi : f0 ≤ i) (hx : x < 2^(h+1+(k+1))) (ho : o < d)
    (ih : ∀ o < d, f0 ≤ o → 0 ≤ (fam t).V k o (x%2^(h+1+k))) :
    0 ≤ (iM wt s Rc i (2*o+x/2^(h+1+k)) : ℝ)/2^T * (fam t).V k o (x%2^(h+1+k)) := by
  have q : x/2^(h+1+k) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
  obtain ⟨a, b⟩ := hp.r i hi fi _ q o ho
  by_cases c : o < f0
  · rw [b c]; simp
  · exact mul_nonneg (div_nonneg (by exact_mod_cast a) (by positivity)) (ih o ho (by omega))

include hp in
theorem V_nonneg : ∀ k, ∀ i < d, f0 ≤ i → ∀ x < 2^(h+1+k), 0 ≤ (fam t).V k i x
  | 0, i, hi, fi, x, hx => div_nonneg (by exact_mod_cast hp.u i hi fi x hx) (by positivity)
  | k+1, i, hi, fi, x, hx => sum_nonneg fun o ho => V_term t hp hi fi hx (mem_range.1 ho) fun o ho fo =>
      V_nonneg k o ho fo _ (Nat.mod_lt _ (by positivity))

include hp in
theorem V_hit : ∀ k, ∀ i < d, f0 ≤ i → ∀ x < 2^(h+1+k), hit d f0 (h+1) wt s w su T Rc Uc k i x = true → 1 ≤ (fam t).V k i x
  | 0, i, hi, fi, x, hx, e => by
    have e : iM w su Uc i x = 2^(T*(h+1)) := of_decide_eq_true e
    show 1 ≤ (iM w su Uc i x : ℝ)/2^(T*(h+1))
    rw [e]; push_cast; rw [div_self (by positivity)]
  | k+1, i, hi, fi, x, hx, e => by
    rw [hit, List.any_eq_true] at e
    obtain ⟨o, ho, e⟩ := e
    have ho := List.mem_range.1 ho
    rw [Bool.and_eq_true] at e
    have e1 := of_decide_eq_true e.1
    have l : x%2^(h+1+k) < 2^(h+1+k) := Nat.mod_lt _ (by positivity)
    have v := V_hit k (f0+o) (by omega) (by omega) _ l e.2
    have m := single_le_sum (f := fun o => (iM wt s Rc i (2*o+x/2^(h+1+k)) : ℝ)/2^T * (fam t).V k o (x%2^(h+1+k)))
      (fun o ho => V_term t hp hi fi hx (mem_range.1 ho) fun o ho fo => V_nonneg t hp k o ho fo _ l) (mem_range.2 (show f0+o < d by omega))
    refine le_trans ?_ m
    show 1 ≤ (iM wt s Rc i (2*(f0+o)+x/2^(h+1+k)) : ℝ)/2^T * _
    rw [e1]; push_cast; rw [div_self (by positivity), one_mul]; exact v

/-- `N` majorises the change of a run: one entry of `N` for every flip of a full run. `ia`: the row of the empty word
`a`, `ij a j`: the row of the word after flip `j`. -/
def cover (d f0 nb wt s w su T k r u sN : ℕ) (gn gd : ℤ) (Rc Uc N : Code) (ij : ℕ → ℕ → ℕ) (x j : ℕ) : Bool :=
  (fun y => (fun α β => decide (Int.sub gn (Int.mul gd (sg x j)) ≤ iM u sN N α β) && decide (Int.sub gn (Int.mul gd (sg y j)) ≤ iM u sN N β α) &&
      (hit d f0 nb wt s w su T Rc Uc k (f0+x/2%2) (x/2%2^(nb+k)) && hit d f0 nb wt s w su T Rc Uc k (ij (x/2%2) j) (y/2%2^(nb+k))))
    (x%2*(2*d)+(2*(f0+x/2%2)+x/2/2^(nb+k))) (y%2*(2*d)+(2*(ij (x/2%2) j)+y/2/2^(nb+k)))) (x ^^^ (3 <<< (j+1)))

include hp in
theorem touch_le {k r u sN : ℕ} {gn gd : ℤ} {g : ℝ} {N : Code} {ij : ℕ → ℕ → ℕ} (hr : h+1+k = r+1) (hr1 : 1 ≤ r) (h0 : (0:ℝ) < gd) (hg : (gn:ℝ) = g*gd)
    (hf : f0+2 ≤ d) (hij : ∀ a < 2, ∀ j ≤ r, f0 ≤ ij a j ∧ ij a j < d)
    (pN : ∀ α < 4*d, ∀ β < 4*d, 0 ≤ iM u sN N α β ∧ (iM u sN N α β ≠ 0 → f0 ≤ α%(2*d)/2 ∧ f0 ≤ β%(2*d)/2))
    (cN : ∀ v < 4, ∀ q < 2, ∀ j < r+1, cover d f0 (h+1) wt s w su T k r u sN gn gd Rc Uc N ij (v+2^(r+2)*q) j = true)
    {x y : ℕ} (hx : x < 2^(h+1+k+2)) (hy : y < 2^(h+1+k+2)) :
    touch g r x y ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x y := by
  have hd : 0 < d := by omega
  -- every summand is nonnegative
  have ix : ∀ x, x < 2^(h+1+k+2) → ∀ i < d, x%2*(2*d)+(2*i+x/2/2^(h+1+k)) < 4*d ∧ (x%2*(2*d)+(2*i+x/2/2^(h+1+k)))%(2*d)/2 = i := by
    intro x hx i hi
    have tx := (Fam.parts hx).1
    generalize x/2/2^(h+1+k) = X at *
    have l1 : 2*i+X < 2*d := by omega
    refine ⟨?_, by rw [mdl l1]; omega⟩
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with s | s <;> rw [s] <;> omega
  have pos : ∀ i ∈ range d, ∀ j ∈ range d, 0 ≤ (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
      ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k))) := by
    intro i hi j hj
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    obtain ⟨a1, a2⟩ := ix x hx i hi
    obtain ⟨b1, b2⟩ := ix y hy j hj
    obtain ⟨p1, p2⟩ := pN _ a1 _ b1
    by_cases c : iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) = 0
    · rw [c]; simp
    · have q := p2 c
      rw [a2, b2] at q
      exact mul_nonneg (div_nonneg (by exact_mod_cast p1) h0.le)
        (mul_nonneg (V_nonneg t hp k i hi q.1 _ (Nat.mod_lt _ (by positivity))) (V_nonneg t hp k j hj q.2 _ (Nat.mod_lt _ (by positivity))))
  have LV0 : 0 ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x y := sum_nonneg fun i hi => sum_nonneg fun j hj => pos i hi j hj
  have LV1 : ∀ i < d, ∀ j < d, f0 ≤ i → f0 ≤ j → hit d f0 (h+1) wt s w su T Rc Uc k i (x/2%2^(h+1+k)) = true →
      hit d f0 (h+1) wt s w su T Rc Uc k j (y/2%2^(h+1+k)) = true →
      (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd ≤ (fam t).LV (fun α β => (iM u sN N α β : ℝ)/gd) k x y := by
    intro i hi j hj fi fj vi vj
    have v1 := V_hit t hp k i hi fi _ (Nat.mod_lt _ (by positivity)) vi
    have v2 := V_hit t hp k j hj fj _ (Nat.mod_lt _ (by positivity)) vj
    have n0 : (0:ℝ) ≤ (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd :=
      div_nonneg (by exact_mod_cast (pN _ (ix x hx i hi).1 _ (ix y hy j hj).1).1) h0.le
    refine le_trans (le_mul_of_one_le_right n0 (one_le_mul_of_one_le_of_one_le v1 v2)) ?_
    exact le_trans (single_le_sum (f := fun j => (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
        ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k)))) (fun j hj => pos i (mem_range.2 hi) j hj) (mem_range.2 hj))
      (single_le_sum (f := fun i => ∑ j ∈ range d, (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*j+y/2/2^(h+1+k))) : ℝ)/gd *
        ((fam t).V k i (x/2%2^(h+1+k)) * (fam t).V k j (y/2%2^(h+1+k)))) (fun i hi => sum_nonneg fun j hj => pos i hi j hj) (mem_range.2 hi))
  -- full words
  have fu : ∀ x, x < 2^(h+1+k+2) → full r x ≠ 0 → ∃ v < 4, ∃ q < 2, x = v+2^(r+2)*q := by
    intro x hx hf
    have e : x/4%2^r = 0 := by by_contra H; exact hf (if_neg H)
    refine ⟨x%4, Nat.mod_lt _ (by norm_num), x/4/2^r, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [show h+1+k+2 = r+1+2 by omega, pow_add, pow_succ] at hx; linarith
    · have := Nat.div_add_mod (x/4) (2^r)
      rw [e] at this
      rw [pow_add, show 2^r*2^2*(x/4/2^r) = 4*(2^r*(x/4/2^r)) by ring]; omega
  have key : ∀ x y, x < 2^(h+1+k+2) → full r x ≠ 0 → ∀ j < r+1, y = x ^^^ (3 <<< (j+1)) →
      ∃ i < d, ∃ i' < d, f0 ≤ i ∧ f0 ≤ i' ∧ hit d f0 (h+1) wt s w su T Rc Uc k i (x/2%2^(h+1+k)) = true ∧
        hit d f0 (h+1) wt s w su T Rc Uc k i' (y/2%2^(h+1+k)) = true ∧
        g - sgnb x j ≤ (iM u sN N (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) (y%2*(2*d)+(2*i'+y/2/2^(h+1+k))) : ℝ)/gd ∧
        g - sgnb y j ≤ (iM u sN N (y%2*(2*d)+(2*i'+y/2/2^(h+1+k))) (x%2*(2*d)+(2*i+x/2/2^(h+1+k))) : ℝ)/gd := by
    rintro x y hx hf j hj rfl
    obtain ⟨v, hv, q, hq, rfl⟩ := fu x hx hf
    have c := cN v hv q hq j hj
    generalize v+2^(r+2)*q = X at *
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
    have b := hij (X/2%2) (Nat.mod_lt _ (by norm_num)) j (by omega)
    have cast : ∀ z M, Int.sub gn (Int.mul gd (sg z j)) ≤ M → g - sgnb z j ≤ (M:ℝ)/gd := by
      intro z M H
      have H : ((gn - gd * sg z j : ℤ):ℝ) ≤ M := Int.cast_le.2 H
      push_cast at H
      rw [hg, sg_eq] at H
      rw [le_div_iff₀ h0]; linarith
    exact ⟨f0+X/2%2, by omega, ij (X/2%2) j, b.2, by omega, b.1, c3, c4, cast _ _ c1, cast _ _ c2⟩
  by_cases H : ∃ j < r+1, y = x ^^^ (3 <<< (j+1))
  · obtain ⟨j, hj, e⟩ := H
    have single : touch g r x y = (g - sgnb x j) * |full r x - full r y| := by
      rw [touch, sum_eq_single j, if_pos e]
      · intro i _ hne
        rw [if_neg]
        intro e'
        have e2 := Nat.xor_right_inj.1 (e'.symm.trans e)
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at e2
        have := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left (by norm_num) e2)
        exact hne (by simpa using this)
      · intro hn; exact absurd (mem_range.2 hj) hn
    have f01 : ∀ x, full r x = 0 ∨ full r x = 1 := fun x => by unfold full; split_ifs <;> simp
    rw [single]
    rcases f01 x with fx | fx <;> rcases f01 y with fy | fy <;> rw [fx, fy]
    · simpa using LV0
    · have e' : x = y ^^^ (3 <<< (j+1)) := by rw [e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      obtain ⟨i, hi, i', hi', f1, f2, v1, v2, -, m⟩ := key y x hy (by rw [fy]; norm_num) j hj e'
      simpa using le_trans m (LV1 i' hi' i hi f2 f1 v2 v1)
    · obtain ⟨i, hi, i', hi', f1, f2, v1, v2, m, -⟩ := key x y hx (by rw [fx]; norm_num) j hj e
      simpa using le_trans m (LV1 i hi i' hi' f1 f2 v1 v2)
    · simpa using LV0
  · rw [touch, sum_eq_zero fun j hj => if_neg fun e => H ⟨j, mem_range.1 hj, e⟩]; exact LV0
end touch

end Theory.KitaevCut.Cert
