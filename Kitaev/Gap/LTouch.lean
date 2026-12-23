import Kitaev.Gap.LRawW
import Kitaev.Cut.Touch

/-! The change of a run in the coordinates of the stored vectors with definite end spins. The rows
with `J i` are
nonnegative; only lower bounds of their entries are needed. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt sgnb Fam full fullM)

section
variable {d nb wt s w su T : ℕ} {Rc Lc Uc : Code} (t : Ten d nb wt s w su T Rc Lc Uc)

/-- The value `u0` is reached through ones of the tensors. -/
def hitL (d nb wt s w su T u0 : ℕ) (J : ℕ → Bool) (Rc Uc : Code) : ℕ → ℕ → ℕ → Bool
  | 0, i, x => decide (iM w su Uc i x = u0)
  | k+1, i, x => (List.range d).any fun o =>
      J o && (decide (iM wt s Rc i (2*o+x/2^(nb+k)) = 2^T) && hitL d nb wt s w su T u0 J Rc Uc k o
      (x%2^(nb+k)))

/-- The rows with `J` are nonnegative and closed under the tensors. -/
structure PosL (d nb wt s w su : ℕ) (J : ℕ → Bool) (Rc Uc : Code) : Prop where
  u : ∀ i < d, J i = true → ∀ x < 2^nb, 0 ≤ iM w su Uc i x
  r : ∀ i < d, J i = true → ∀ q < 2, ∀ o < d, 0 ≤ iM wt s Rc i (2*o+q) ∧
      (J o = false → iM wt s Rc i (2*o+q) = 0)

variable {J : ℕ → Bool} {u0 : ℕ} (hp : PosL d nb wt s w su J Rc Uc)

include hp in
theorem VL_term {k i x o : ℕ} (hi : i < d) (fi : J i = true) (hx : x < 2^(nb+(k+1))) (ho : o < d)
    (ih : ∀ o < d, J o = true → 0 ≤ (fam t).V k o (x%2^(nb+k))) :
    0 ≤ (iM wt s Rc i (2*o+x/2^(nb+k)) : ℝ)/2^T * (fam t).V k o (x%2^(nb+k)) := by
  have q : x/2^(nb+k) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
  obtain ⟨a, b⟩ := hp.r i hi fi _ q o ho
  cases c : J o
  · rw [b c]; simp
  · exact mul_nonneg (div_nonneg (by exact_mod_cast a) (by positivity)) (ih o ho c)

include hp in
theorem VL_nonneg : ∀ k, ∀ i < d, J i = true → ∀ x < 2^(nb+k), 0 ≤ (fam t).V k i x
  | 0, i, hi, fi, x, hx => div_nonneg (by exact_mod_cast hp.u i hi fi x hx) (by positivity)
  | k+1, i, hi, fi, x, hx => sum_nonneg fun o ho =>
      VL_term t hp hi fi hx (mem_range.1 ho) fun o ho fo =>
        VL_nonneg k o ho fo _ (Nat.mod_lt _ (by positivity))

include hp in
theorem VL_hit : ∀ k, ∀ i < d, J i = true → ∀ x < 2^(nb+k), hitL d nb wt s w su T u0 J Rc Uc k i x
    = true → (u0:ℝ)/2^(T*nb) ≤ (fam t).V k i x
  | 0, i, hi, fi, x, hx, e => by
    have e : iM w su Uc i x = u0 := of_decide_eq_true e
    show _ ≤ (iM w su Uc i x : ℝ)/2^(T*nb)
    rw [e]; push_cast; exact le_refl _
  | k+1, i, hi, fi, x, hx, e => by
    rw [hitL, List.any_eq_true] at e
    obtain ⟨o, ho, e⟩ := e
    have ho := List.mem_range.1 ho
    rw [Bool.and_eq_true, Bool.and_eq_true] at e
    have e1 := of_decide_eq_true e.2.1
    have l : x%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
    have v := VL_hit k o ho e.1 _ l e.2.2
    have m := single_le_sum (f :=
      fun o => (iM wt s Rc i (2*o+x/2^(nb+k)) : ℝ)/2^T * (fam t).V k o (x%2^(nb+k)))
      (fun o ho => VL_term t hp hi fi hx (mem_range.1 ho) fun o ho fo =>
          VL_nonneg t hp k o ho fo _ l) (mem_range.2 ho)
    refine le_trans ?_ m
    show _ ≤ (iM wt s Rc i (2*o+x/2^(nb+k)) : ℝ)/2^T * _
    rw [e1]; push_cast; rw [div_self (by positivity), one_mul]; exact v
end

/-- A window that is full, and its flips. -/
theorem full_parts {r x : ℕ} (hr : 1 ≤ r) (hx : x < 2^(r+3)) (hf : full r x ≠ 0) :
    x/2%2^(r+1) = x/2%2 := by
  have e : x/4%2^r = 0 := by by_contra H; exact hf (if_neg H)
  have : x/2%2^(r+1)/2 = 0 := by
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]; exact e
  have m : x/2%2^(r+1)%2 = x/2%2 := Nat.mod_mod_of_dvd _ ⟨2^r, by rw [pow_succ']⟩
  omega

theorem flip_parts {r x j : ℕ} (hj : j < r) (hx : x < 2^(r+3)) :
    (x ^^^ ((2:ℕ) <<< (j+1)))%2 = x%2 ∧ (x ^^^ ((2:ℕ) <<< (j+1)))/2^(r+2) = x/2^(r+2) ∧
    (x ^^^ ((2:ℕ) <<< (j+1)))/2%2^(r+1) = (x/2%2^(r+1)) ^^^ 2^(j+1) := by
  have a := flip_ends (w := r+2) (i := j+1) (x := x) (by omega)
  refine ⟨a.1, a.2, ?_⟩
  rw [two_shl]
  have h1 : (x ^^^ 2^(j+1+1))/2 = (x/2) ^^^ 2^(j+1) := by
    have := Nat.xor_div_two_pow (a := x) (b := 2^(j+1+1)) (n := 1)
    rw [pow_one] at this
    rw [this, pow_succ 2 (j+1), Nat.mul_div_cancel _ (by norm_num)]
  rw [h1, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num)
      (show j+1 < r+1 by omega))]

section
variable {d0 d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} (h0 : d0 ≤ d) (h1 : 1 ≤ nb)
    (t : Ten (2*d) nb wt s wu su T Rc Lc Uc)
  (e : Ends d0 d nb wt s wu su Rc Uc) {J : ℕ → Bool} {u0 : ℕ}
  (hp : PosL (2*d) nb wt s wu su J Rc Uc)

/-- One entry of `N` for every flip of a full run with first spin `a`, window with first spin `v`.
`ia a`: row of the full word,
`ij a j`: row of the word after the flip `j`. -/
def cvr (D nb wt s wu su T u0 k : ℕ) (J : ℕ → Bool) (Rc Uc : Code) (gn gd : ℤ) (N : ℕ → ℕ → ℕ → ℤ)
    (ia : ℕ → ℕ) (ij : ℕ → ℕ → ℕ) (v a j : ℕ) : Bool :=
  (decide (gn - gd * (sg (v+2*a) j * sg (v+2*a) (j+1)) ≤ N v (ia a) (ij a j)) && decide
      (gn - gd * (sg (v+2*a) j * sg (v+2*a) (j+1)) ≤ N v (ij a j) (ia a))) &&
    ((decide (ia a < D) && (J (ia a) && hitL D nb wt s wu su T u0 J Rc Uc k (ia a) a)) &&
      (decide (ij a j < D) && (J (ij a j) && hitL D nb wt s wu su T u0 J Rc Uc k (ij a j)
          (a ^^^ 2^(j+1)))))

include hp in
theorem touch_leL {k r : ℕ} {gn gd : ℤ} {g : ℝ} {N : ℕ → ℕ → ℕ → ℤ} {ia : ℕ → ℕ} {ij : ℕ → ℕ → ℕ}
    (hr : nb+k = r+1) (hr1 : 1 ≤ r) (hu : 0 < u0)
    (hd : (0:ℝ) < gd) (hg : (gn:ℝ) = g*gd) (pN : ∀ v < 2, ∀ i < 2*d, ∀ j < 2*d, 0 ≤ N v i j ∧
    (N v i j ≠ 0 → J i = true ∧ J j = true))
    (cN : ∀ v < 2, ∀ a < 2, ∀ j < r, cvr (2*d) nb wt s wu su T u0 k J Rc Uc gn gd N ia ij v a j
    = true)
    {x y : ℕ} (hx : x < 2^(r+3)) (hy : y < 2^(r+3)) :
    touch g r x y ≤ (lfam h0 h1 t e).Z (fun v _ i j => (N v i j : ℝ)/gd * (2^(T*nb)/u0)^2) k x y :=
  by
  have hu' : (0:ℝ) < u0 := by exact_mod_cast hu
  set c : ℝ := (u0:ℝ)/2^(T*nb) with hc
  have c0 : 0 < c := by positivity
  have cc : ((2:ℝ)^(T*nb)/u0)^2 = 1/c^2 := by rw [hc]; field_simp
  have mid : ∀ z : ℕ, z/2%2^(nb+k) < 2^(nb+k) := fun z => Nat.mod_lt _ (by positivity)
  have pos : ∀ v < 2, ∀ i ∈ range (2*d), ∀ j ∈ range (2*d), 0
      ≤ (N v i j : ℝ)/gd * (2^(T*nb)/u0)^2 * ((fam t).V k i (x/2%2^(nb+k)) * (fam t).V k j
      (y/2%2^(nb+k))) := by
    intro v hv i hi j hj
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    obtain ⟨p1, p2⟩ := pN v hv i hi j hj
    by_cases z : N v i j = 0
    · rw [z]; simp
    · obtain ⟨q1, q2⟩ := p2 z
      exact mul_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast p1) hd.le) (sq_nonneg _))
        (mul_nonneg (VL_nonneg t hp k i hi q1 _ (mid x)) (VL_nonneg t hp k j hj q2 _ (mid y)))
  have x2 : x%2 < 2 := Nat.mod_lt _ (by norm_num)
  have Z0 : 0 ≤ (lfam h0 h1 t e).Z (fun v _ i j => (N v i j : ℝ)/gd * (2^(T*nb)/u0)^2) k x y := by
    rw [LFam.Z]; split_ifs
    · exact sum_nonneg fun i hi => sum_nonneg fun j hj => pos _ x2 i hi j hj
    · exact le_refl _
  have Z1 : x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1) → ∀ i < 2*d, ∀ j < 2*d, c
      ≤ (fam t).V k i (x/2%2^(nb+k)) → c ≤ (fam t).V k j (y/2%2^(nb+k)) →
      0 ≤ N (x%2) i j → (N (x%2) i j : ℝ)/gd ≤ (lfam h0 h1 t e).Z
          (fun v _ i j => (N v i j : ℝ)/gd * (2^(T*nb)/u0)^2) k x y := by
    intro ends i hi j hj v1 v2 n0
    rw [LFam.Z, if_pos ends]
    have b := le_trans (single_le_sum (fun j hj => pos _ x2 i (mem_range.2 hi) j hj)
        (mem_range.2 hj)) (single_le_sum (f := fun i => ∑ j ∈ range (2*d),
      (N (x%2) i j : ℝ)/gd * (2^(T*nb)/u0)^2 * ((fam t).V k i (x/2%2^(nb+k)) * (fam t).V k j
          (y/2%2^(nb+k)))) (fun i hi => sum_nonneg fun j hj => pos _ x2 i hi j hj) (mem_range.2 hi))
    refine le_trans ?_ b
    have n0 : (0:ℝ) ≤ (N (x%2) i j : ℝ)/gd := div_nonneg (by exact_mod_cast n0) hd.le
    have m : c^2 ≤ (fam t).V k i (x/2%2^(nb+k)) * (fam t).V k j (y/2%2^(nb+k)) := by
      rw [pow_two]; exact mul_le_mul v1 v2 c0.le (le_trans c0.le v1)
    calc (N (x%2) i j : ℝ)/gd = (N (x%2) i j : ℝ)/gd * (2^(T*nb)/u0)^2 * c^2 := by
          rw [cc]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left m (mul_nonneg n0 (sq_nonneg _))
  -- a full window and its flip
  have key : ∀ x y, x < 2^(r+3) → full r x ≠ 0 → ∀ j < r, y = x ^^^ ((2:ℕ) <<< (j+1)) →
      ∃ i < 2*d, ∃ i' < 2*d, c ≤ (fam t).V k i (x/2%2^(nb+k)) ∧ c ≤ (fam t).V k i' (y/2%2^(nb+k)) ∧
          x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1) ∧
        g - ss x (j+1) ≤ (N (x%2) i i' : ℝ)/gd ∧ g - ss x (j+1) ≤ (N (x%2) i' i : ℝ)/gd := by
    rintro x y hx hf j hj rfl
    have fp := full_parts hr1 hx hf
    obtain ⟨e1, e2, e3⟩ := flip_parts hj hx
    have a2 : x/2%2 < 2 := Nat.mod_lt _ (by norm_num)
    have q := cN (x%2) (Nat.mod_lt _ (by norm_num)) (x/2%2) a2 j hj
    simp only [cvr, Bool.and_eq_true, decide_eq_true_eq] at q
    obtain ⟨⟨c1, c2⟩, ⟨c3, c4, c5⟩, c6, c7, c8⟩ := q
    -- the signs of the window are those of its first two spins
    have sx : ∀ i ≤ j+1, sg (x%2+2*(x/2%2)) i = sg x i := by
      intro i hi
      have b : (x%2+2*(x/2%2)).testBit i = x.testBit i := by
        rcases Nat.lt_or_ge i 2 with c | c
        · rw [show x%2+2*(x/2%2) = x%2^2 by omega, Nat.testBit_mod_two_pow, decide_eq_true c,
              Bool.true_and]
        · have l : x%2+2*(x/2%2) < 2^i :=
            lt_of_lt_of_le (show _ < 2^2 by omega) (Nat.pow_le_pow_right (by norm_num) c)
          rw [Nat.testBit_lt_two_pow l]
          have z : x/2^2%2^r = 0 := by by_contra H; exact hf (if_neg H)
          have := Nat.testBit_mod_two_pow (x/2^2) r (i-2)
          rw [z, Nat.zero_testBit, decide_eq_true (show i-2 < r by omega), Bool.true_and,
              Nat.testBit_div_two_pow, Nat.sub_add_cancel c] at this
          exact this
      have := congrArg (fun b : Bool => if b then (-1:ℝ) else 1) b
      have s1 := sg_eq (x%2+2*(x/2%2)) i
      have s2 := sg_eq x i
      simp only [sgnb] at s1 s2
      have h3 : (sg (x%2+2*(x/2%2)) i : ℝ) = sg x i := by rw [s1, s2]; exact this
      exact_mod_cast h3
    have cast : ∀ M : ℤ, gn - gd * (sg (x%2+2*(x/2%2)) j * sg (x%2+2*(x/2%2)) (j+1)) ≤ M →
        g - ss x (j+1) ≤ (M:ℝ)/gd := by
      intro M H
      rw [sx j (by omega), sx (j+1) (le_refl _)] at H
      have H : ((gn - gd * (sg x j * sg x (j+1)) : ℤ):ℝ) ≤ M := Int.cast_le.2 H
      push_cast at H
      rw [hg, sg_eq, sg_eq] at H
      rw [le_div_iff₀ hd, ss, Nat.add_sub_cancel]; linarith
    have v1 := VL_hit t hp k _ c3 c4 _ (show x/2%2 < 2^(nb+k)
        by rw [hr, pow_succ']; have := Nat.one_le_two_pow (n := r); omega) c5
    have v2 := VL_hit t hp k _ c6 c7 ((x/2%2) ^^^ 2^(j+1)) (by
      rw [hr]
      exact Nat.xor_lt_two_pow (by rw [pow_succ']; have := Nat.one_le_two_pow (n := r); omega)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))) c8
    rw [show nb+k+1 = r+2 by omega, hr]
    refine ⟨_, c3, _, c6, ?_, ?_, e1.symm, e2.symm, cast _ c1, cast _ c2⟩
    · rw [fp]; exact v1
    · rw [e3, fp]; exact v2
  have f01 : ∀ x, full r x = 0 ∨ full r x = 1 := fun x => by unfold full; split_ifs <;> simp
  by_cases H : ∃ j < r, y = x ^^^ ((2:ℕ) <<< (j+1))
  · obtain ⟨j, hj, q⟩ := H
    have single : touch g r x y = (g - ss x (j+1)) * |full r x - full r y| := by
      rw [touch, sum_eq_single j, if_pos q]
      · intro i _ hne
        rw [if_neg]
        intro e'
        have e2 := Nat.xor_right_inj.1 (e'.symm.trans q)
        rw [two_shl, two_shl] at e2
        have := Nat.pow_right_injective (le_refl 2) e2
        exact hne (by simpa using this)
      · intro hn; exact absurd (mem_range.2 hj) hn
    rw [single]
    rcases f01 x with fx | fx <;> rcases f01 y with fy | fy <;> rw [fx, fy]
    · simpa using Z0
    · have e' : x = y ^^^ ((2:ℕ) <<< (j+1)) := by rw [q, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      obtain ⟨i, hi, i', hi', v1, v2, s1, s2, -, m⟩ := key y x hy (by rw [fy]; norm_num) j hj e'
      have ssy : ss y (j+1) = ss x (j+1) := by
        have nb : ∀ i ≤ j+1, y.testBit i = x.testBit i := fun i hi => by
          rw [q, Nat.testBit_xor, two_shl, Nat.testBit_two_pow, decide_eq_false (by omega),
              Bool.xor_false]
        rw [ss, ss, sgnb, sgnb, sgnb, sgnb, nb _ (by omega), nb _ (le_refl _)]
      rw [ssy, s1] at m
      have n0 : 0 ≤ N (x%2) i' i := (pN _ x2 _ hi' _ hi).1
      simpa using le_trans m (Z1 ⟨s1.symm, s2.symm⟩ i' hi' i hi v2 v1 n0)
    · obtain ⟨i, hi, i', hi', v1, v2, s1, s2, m, -⟩ := key x y hx (by rw [fx]; norm_num) j hj q
      have n0 : 0 ≤ N (x%2) i i' := (pN _ x2 _ hi _ hi').1
      simpa using le_trans m (Z1 ⟨s1, s2⟩ i hi i' hi' v1 v2 n0)
    · simpa using Z0
  · rw [touch, sum_eq_zero fun j hj => if_neg fun e => H ⟨j, mem_range.1 hj, e⟩]; exact Z0

/-- The diagonal at two words, as a matrix of a level. -/
theorem Z_full {k r z a : ℕ} {v : ℝ} (hr : nb+k = r+1) (hr1 : 1 ≤ r) (hz : z < 2*d) (ha : a < 2*d)
    (hne : z ≠ a) (hv : v ≠ 0)
    (ez : ∀ x < 2^(nb+k), (fam t).V k z x = if x = 0 then v else 0)
    (ea : ∀ x < 2^(nb+k), (fam t).V k a x = if x = 1 then v else 0) {x y : ℕ} (hx : x < 2^(r+3))
    (hy : y < 2^(r+3)) :
    (lfam h0 h1 t e).Z (fun _ _ i j => if i = j ∧ (i = z ∨ i = a) then 1/v^2 else 0) k x y
    = fullM r x y := by
  have fx : full r x = if x/2%2^(nb+k) = 0 ∨ x/2%2^(nb+k) = 1 then 1 else 0 := by
    have : x/4%2^r = x/2%2^(nb+k)/2 := by
      rw [hr, pow_succ', Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    rw [full, this]
    by_cases c : x/2%2^(nb+k) = 0 ∨ x/2%2^(nb+k) = 1
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
  have same : x = y ↔ (x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)) ∧ x/2%2^(nb+k) = y/2%2^(nb+k) := by
    constructor
    · rintro rfl; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩
      have b : ∀ x : ℕ, x = x%2+2*(x/2%2^(nb+k)+2^(nb+k)*(x/2^(nb+k+1))) := fun x => by
        have := Nat.mod_add_div (x/2) (2^(nb+k))
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at this
        rw [this]; omega
      rw [b x, b y, a1, a2, a3]
  have ef : fullM r x y = if (x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)) ∧
      x/2%2^(nb+k) = y/2%2^(nb+k) then (if x/2%2^(nb+k) = 0 ∨ x/2%2^(nb+k) = 1 then 1 else 0) else 0
      := by
    rw [← fx, fullM]; exact if_congr same rfl rfl
  have s : ∀ i ∈ range (2*d), ∑ j ∈ range (2*d), (if i = j ∧ (i = z ∨ i = a) then 1/v^2 else 0)
      * ((fam t).V k i (x/2%2^(nb+k)) * (fam t).V k j (y/2%2^(nb+k))) =
      if i = z ∨ i = a then 1/v^2 * ((fam t).V k i (x/2%2^(nb+k)) * (fam t).V k i (y/2%2^(nb+k)))
          else 0 := by
    intro i hi
    rw [sum_eq_single i]
    · by_cases c : i = z ∨ i = a
      · rw [if_pos c, if_pos ⟨rfl, c⟩]
      · rw [if_neg c, if_neg (fun h => c h.2), zero_mul]
    · intro j _ hj; rw [if_neg (fun h => hj h.1.symm), zero_mul]
    · intro hn; exact absurd hi hn
  have mx : x/2%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
  have my : y/2%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
  rw [LFam.Z]
  show (if _ then ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), (if i = j ∧
      (i = z ∨ i = a) then 1/v^2 else 0) * ((fam t).V k i (x/2%2^(nb+k)) * (fam t).V k j
      (y/2%2^(nb+k))) else 0) = _
  rw [sum_congr rfl s, ← sum_filter, show (range (2*d)).filter (fun i => i = z ∨ i = a)
      = {z, a} from by
      ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      exact ⟨fun H => H.2, fun H => ⟨by rcases H with H | H <;> rw [H] <;> assumption, H⟩⟩,
    sum_pair hne, ez _ mx, ez _ my, ea _ mx, ea _ my, ef]
  have v2 : 1/v^2*(v*v) = 1 := by field_simp
  clear same fx ef s mx my ez ea
  generalize x/2%2^(nb+k) = X at *
  generalize y/2%2^(nb+k) = Y at *
  by_cases c : x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)
  · rw [if_pos c, if_congr (show ((x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)) ∧ X = Y) ↔
        X = Y from ⟨fun h => h.2, fun h => ⟨c, h⟩⟩) rfl rfl]
    split_ifs <;> first
      | omega
      | (simp only [mul_zero, zero_mul, add_zero, zero_add]; done)
      | (simp only [mul_zero, add_zero, zero_add]; exact v2)
  · rw [if_neg c, if_neg fun h => c h.1]
end

end Theory.KitaevGap.LCert
