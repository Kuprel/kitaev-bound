import Kitaev.Cut.Bridge

/-! The inequalities on words from stored integers. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

section
variable {d h wt s w su T : ℕ} {Rc Lc Uc RR LL E1 E2 : Code} (t : Ten d (h+1) wt s w su T Rc Lc Uc) (r : Rows d (h+1) wt s w su Rc Lc Uc RR LL E1 E2)
variable (u sP B : ℕ) (A : Code) {x y : ℕ}

theorem lft_sem {D : ℕ} (hy : y < 2*D) (c : ℤ) : ((tl c D u sP A).sem w x y : ℝ) = c * 2^B * lft (mk u sP B A) x y := pR_sem u sP B A hy c
theorem rgt_sem (l : ℕ) (c : ℤ) : ((th c (2^l) u sP A).sem w x y : ℝ) = c * 2^B * rgt l (mk u sP B A) x y := pL_sem u sP B A (by positivity) c

/-- `Λ` times the flip of the last two sites. -/
def tj (c : ℤ) (l u a : ℕ) (A : Code) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) (Nat.pow 2 l) u a A (fun α => Nat.mod α (Nat.pow 2 l)) 1 (fun α => Nat.mul (Nat.pow 2 l) (Nat.sub 3 (Nat.div α (Nat.pow 2 l))))

theorem flip_div {l x : ℕ} (hx : x < 2^(l+2)) : (x ^^^ (3 <<< l))/2^l = 3 - x/2^l ∧ (x ^^^ (3 <<< l))%2^l = x%2^l := by
  have h4 : x/2^l < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_add] at hx; omega
  constructor
  · rw [Nat.xor_div_two_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]
    interval_cases x/2^l <;> rfl
  · rw [Nat.xor_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.xor_zero]

theorem LJ_sem (l : ℕ) (hx : x < 2^(l+2)) (c : ℤ) : ((tj c l u sP A).sem w x y : ℝ) = c * 2^B * LJ l (mk u sP B A) x y := by
  have p : 0 < 2^l := by positivity
  have e : (tj c l u sP A).sem w x y = c * if 3-x/2^l = y/2^l then en u sP (A (x%2^l)) (y%2^l) else 0 := by
    show c * (∑ q ∈ range (2^l), if y = 2^l*(3-x/2^l)+1*q then en u sP (A (x%2^l)) q else 0) = _
    rw [pl_sum (r := y%2^l) (P := 3-x/2^l = y/2^l) (fun q => 2^l*(3-x/2^l)+1*q) _ (fun _ => Nat.mod_lt _ p) fun q hq => by
      rw [one_mul, add_comm]
      constructor
      · intro e
        have e1 : y/2^l = 3-x/2^l := by rw [e, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hq, zero_add]
        have e2 : y%2^l = q := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
        exact ⟨e1.symm, e2.symm⟩
      · rintro ⟨h, rfl⟩; rw [h]; exact (Nat.mod_add_div _ _).symm]
  obtain ⟨f1, f2⟩ := flip_div hx
  rw [e, LJ, rgt, f1, f2]
  split_ifs
  · push_cast; rw [en_real u sP B]; ring
  · simp

theorem L2_eq (l : ℕ) (Λ : Mat) (hx : x < 2^(l+2)) (hy : y < 2^(l+2)) :
    L2 l Λ x y = rgt l (fun i j => ∑ z ∈ range (2^l), Λ z i * Λ z j) x y := by
  have h1 : ∀ x, x < 2^(l+2) → x/2^l < 2^2 := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
  rw [L2, split_pow, sum_comm, sum_eq_single (x/2^l)]
  · rw [rgt]
    by_cases c : x/2^l = y/2^l
    · rw [if_pos c]
      refine sum_congr rfl fun z hz => ?_
      have hz := mem_range.1 hz
      rw [rgt, rgt, (low_div hz).1, (low_div hz).2, if_pos rfl, if_pos c]
    · rw [if_neg c]
      refine sum_eq_zero fun z hz => ?_
      rw [rgt, rgt, (low_div (mem_range.1 hz)).2, if_neg c, mul_zero]
  · intro b _ hb
    refine sum_eq_zero fun z hz => ?_
    rw [rgt, (low_div (mem_range.1 hz)).2, if_neg hb, zero_mul]
  · intro hn; exact absurd (mem_range.2 (h1 x hx)) hn

/-- `Λ²`, stored as `Y` and compared once. -/
theorem L2_sem (l : ℕ) {uy sy uΛ sΛ : ℕ} {Y Λ : Code} (hY : ∀ i < 2^l, ∀ j < 2^l, iM uy sy Y i j = ∑ z ∈ range (2^l), iM uΛ sΛ Λ z i * iM uΛ sΛ Λ z j)
    (hx : x < 2^(l+2)) (hy : y < 2^(l+2)) (c : ℤ) :
    ((th c (2^l) uy sy Y).sem w x y : ℝ) = c * (2^B*2^B) * L2 l (mk uΛ sΛ B Λ) x y := by
  have p : 0 < 2^l := by positivity
  rw [th_sem p, L2_eq l _ hx hy, rgt]
  by_cases q : x/2^l = y/2^l
  · rw [if_pos q, if_pos q]
    have e : (en uy sy (Y (x%2^l)) (y%2^l) : ℝ) = ∑ z ∈ range (2^l), (iM uΛ sΛ Λ z (x%2^l) : ℝ) * (iM uΛ sΛ Λ z (y%2^l) : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) (hY _ (Nat.mod_lt x p) _ (Nat.mod_lt y p))
      push_cast at this; exact this
    rw [Int.cast_mul, e, mul_assoc]
    congr 1
    rw [mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [mk]
    field_simp
  · rw [if_neg q, if_neg q]; simp

include r in
theorem PL_sem (hx : x < 2^(h+2)) (hy : y < 2^(h+2)) (c : ℤ) : ((Tm.cj c (2*d) u sP A su E1).sem w x y : ℝ) =
    c * (2^B*(2^(T*(h+1))*2^(T*(h+1)))) * (fam t).PL (mk u sP B A) 0 x y := by
  rw [cj_sem]
  erw [group_high r.d0 (iM u sP A) (iM w su E1) (fun i x => iM w su Uc i (x/2)) (fun x => x%2) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (by rintro z (rfl | rfl) p hp; exacts [r.e1 p hp _ hx, r.e1 p hp _ hy])]
  push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.PL, rd, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM w su Uc i (x/2) : ℝ)/2^(T*(h+1)) * ((iM w su Uc j (y/2) : ℝ)/2^(T*(h+1)))))
  field_simp

include r in
theorem QR_sem (hx : x < 2^(h+2)) (hy : y < 2^(h+2)) (c : ℤ) : ((Tm.cj c (2*d) u sP A su E2).sem w x y : ℝ) =
    c * (2^B*(2^(T*(h+1))*2^(T*(h+1)))) * (fam t).QR (mk u sP B A) 0 x y := by
  have q : ∀ z < 2^(h+2), z/2^(h+1) < 2 := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hz
  rw [cj_sem]
  erw [group_low (iM u sP A) (iM w su E2) (fun i x => iM w su Uc i (x%2^(h+1))) (fun x => x/2^(h+1)) (q x hx) (q y hy)
    (by rintro z (rfl | rfl) p hp; exacts [r.e2 p hp _ hx, r.e2 p hp _ hy])]
  push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.QR, rd, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM w su Uc i (x%2^(h+1)) : ℝ)/2^(T*(h+1)) * ((iM w su Uc j (y%2^(h+1)) : ℝ)/2^(T*(h+1)))))
  field_simp

theorem CF_sem (c : ℤ) : ((Tm.cj c d u sP A su Uc).sem w x y : ℝ) =
    c * (2^B*(2^(T*(h+1))*2^(T*(h+1)))) * (fam t).CF (mk u sP B A) 0 x y := by
  rw [cj_sem]; push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.CF, rd, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM w su Uc i x : ℝ)/2^(T*(h+1)) * ((iM w su Uc j y : ℝ)/2^(T*(h+1)))))
  simp only [iM]; field_simp

end

/-! ### The chain -/

/-- The sign of bit `i`. -/
def sg (x i : ℕ) : ℤ := cond (Nat.beq (Nat.mod (Nat.shiftRight x i) 2) 1) (-1) 1
theorem sg_eq (x i : ℕ) : (sg x i : ℝ) = sgnb x i := by
  have e : Nat.mod (Nat.shiftRight x i) 2 = x/2^i%2 := by rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [sg, sgnb, e, Nat.testBit_eq_decide_div_mod_eq]
  by_cases c : x/2^i%2 = 1
  · rw [c]; simp
  · have : Nat.beq (x/2^i%2) 1 = false := by
      cases q : Nat.beq (x/2^i%2) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true q) c
    rw [this, decide_eq_false c]; simp

/-- `gn - gd L`. -/
def gl (gn gd : ℤ) (x i : ℕ) : ℤ := Int.sub gn (Int.mul gd (sg x i))
def idT (c : ℤ) : Tm := .dg (fun _ => c) (Int.natAbs c) (fun α => α)
/-- Bond `i ≥ 1` of a window, times `c gd²`. `m` bounds `gn + gd`. -/
def bdD (c gn gd : ℤ) (m i : ℕ) : Tm :=
  .dg (fun x => Int.mul c (Int.mul (gl gn gd x (Nat.pred i)) (gl gn gd x (Nat.pred i)))) (Nat.mul (Int.natAbs c) (Nat.mul m m)) (fun α => α)
def bdF (c gn gd : ℤ) (m i : ℕ) : Tm :=
  .dg (fun x => Int.neg (Int.mul c (Int.mul (Int.mul 2 gd) (gl gn gd x (Nat.pred i))))) (Nat.mul (Int.natAbs c) (Nat.mul (Nat.mul 2 m) m))
    (fun α => Nat.xor α (Nat.shiftLeft 3 i))

theorem gl_eq {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (x i : ℕ) : (gl gn gd x i : ℝ) = gd * (g - sgnb x i) := by
  show ((gn - gd * sg x i : ℤ):ℝ) = _
  push_cast; rw [sg_eq, hg]; ring

theorem id_sem' {w x y : ℕ} (c : ℤ) : ((idT c).sem w x y : ℝ) = c * one x y := by
  show ((c * (if y = x then 1 else 0) : ℤ):ℝ) = _
  rw [one]; by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem bd_sem {w m x y i : ℕ} {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (c : ℤ) :
    ((bdD c gn gd m i).sem w x y : ℝ) + ((bdF c gn gd m i).sem w x y : ℝ) = c * gd^2 * bond g i x y := by
  have e1 : ((bdD c gn gd m i).sem w x y : ℝ) = c * (gd * (g - sgnb x (i-1)))^2 * if y = x then 1 else 0 := by
    show ((c * (gl gn gd x (i-1) * gl gn gd x (i-1)) * (if y = x then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gl_eq hg]; ring
  have e2 : ((bdF c gn gd m i).sem w x y : ℝ) = -(c * (2 * gd * (gd * (g - sgnb x (i-1))))) * if y = x ^^^ (3 <<< i) then 1 else 0 := by
    show ((-(c * (2 * gd * gl gn gd x (i-1))) * (if y = x ^^^ (3 <<< i) then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gl_eq hg]
  rw [e1, e2, bond]
  by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]; split_ifs <;> ring
  · rw [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> ring

theorem semT_append {w α β : ℕ} (a b : List Tm) : semT w α β (a ++ b) = semT w α β a + semT w α β b := by
  induction a with
  | nil => simp [semT]
  | cons t a ih => rw [List.cons_append, semT, semT, ih]; ring

/-- Bonds `i, …, i+n-1`. -/
def bds (c gn gd : ℤ) (m i : ℕ) : ℕ → List Tm
  | 0 => []
  | n+1 => bdD c gn gd m (Nat.add i n) :: bdF c gn gd m (Nat.add i n) :: bds c gn gd m i n

theorem bds_sem {w m x y i : ℕ} {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (c : ℤ) : ∀ n,
    (semT w x y (bds c gn gd m i n) : ℝ) = c * gd^2 * ∑ l ∈ range n, bond g (i+l) x y
  | 0 => by simp [bds, semT]
  | n+1 => by
    rw [sum_range_succ, mul_add, ← bds_sem hg c n, ← bd_sem (m := m) (w := w) hg]
    show ((_ + (_ + _) : ℤ):ℝ) = _
    push_cast
    show ((bdD c gn gd m (i+n)).sem w x y : ℝ) + (((bdF c gn gd m (i+n)).sem w x y : ℝ) + _) = _
    ring

/-- A flip by a fixed mask. -/
def flT (c : ℤ) (k : ℕ) : Tm := .dg (fun _ => c) (Int.natAbs c) (fun α => Nat.xor α k)
theorem fl_sem {w x y k : ℕ} (c : ℤ) : ((flT c k).sem w x y : ℝ) = c * if y = x ^^^ k then 1 else 0 := by
  show ((c * (if y = x ^^^ k then 1 else 0) : ℤ):ℝ) = _
  push_cast; rfl

/-- The last two bonds. -/
def laD (c gn gd : ℤ) (m h : ℕ) : Tm := .dg (fun x => Int.mul c (Int.add (Int.mul (gl gn gd x (Nat.pred h)) (gl gn gd x (Nat.pred h)))
  (Int.sub (Int.mul (gl gn gd x h) (gl gn gd x h)) (Int.mul (Int.mul 2 gd) (gl gn gd x h))))) (Nat.mul (Int.natAbs c) (Nat.mul 4 (Nat.mul m m))) (fun α => α)
def laF (c gn gd : ℤ) (m h : ℕ) : Tm := .dg (fun x => Int.neg (Int.mul c (Int.mul (Int.mul 2 gd) (gl gn gd x (Nat.pred h)))))
  (Nat.mul (Int.natAbs c) (Nat.mul (Nat.mul 2 m) m)) (fun α => Nat.xor α (Nat.pow 2 h))
theorem la_sem {w m x y h : ℕ} {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (c : ℤ) :
    ((laD c gn gd m h).sem w x y : ℝ) + ((laF c gn gd m h).sem w x y : ℝ) = c * gd^2 * last g h x y := by
  have e1 : ((laD c gn gd m h).sem w x y : ℝ) = c * ((gd * (g - sgnb x (h-1)))^2 + ((gd * (g - sgnb x h))^2 - 2*gd*(gd * (g - sgnb x h)))) * if y = x then 1 else 0 := by
    show ((c * (gl gn gd x (h-1) * gl gn gd x (h-1) + (gl gn gd x h * gl gn gd x h - 2 * gd * gl gn gd x h)) * (if y = x then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gl_eq hg, gl_eq hg]; ring
  have e2 : ((laF c gn gd m h).sem w x y : ℝ) = -(c * (2 * gd * (gd * (g - sgnb x (h-1))))) * if y = x ^^^ (2^h) then 1 else 0 := by
    show ((-(c * (2 * gd * gl gn gd x (h-1))) * (if y = x ^^^ (2^h) then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gl_eq hg]
  rw [e1, e2, last]
  by_cases h' : x = y
  · rw [if_pos h', if_pos h'.symm, if_pos h']; split_ifs <;> ring
  · rw [if_neg h', if_neg (Ne.symm h'), if_neg h']; split_ifs <;> ring

end Theory.KitaevCut.Cert
