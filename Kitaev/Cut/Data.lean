import Kitaev.Cut.RawN

/-! Boolean checks of the stored tensors and rows. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

def ieq (a b : ℤ) : Bool := decide (a = b)
theorem ieq_eq {a b : ℤ} (h : ieq a b = true) : a = b := of_decide_eq_true h

noncomputable def tenB (d nb wt s wu su : ℕ) (Rc Lc Uc : Code) : Bool :=
  and (every (fun i => every (fun w => every (fun q => ieq
      (total (fun o => Int.mul (en wt s (Rc i) (Nat.add (Nat.mul 2 o) (Nat.div (Nat.add q (Nat.mul 2 w)) (Nat.pow 2 nb)))) (en wu su (Uc o) (Nat.mod (Nat.add q (Nat.mul 2 w)) (Nat.pow 2 nb)))) d)
      (total (fun o => Int.mul (en wt s (Lc i) (Nat.add (Nat.mul q d) o)) (en wu su (Uc o) w)) d)) 2) (Nat.pow 2 nb)) d)
    (every (fun i => every (fun t => every (fun q => every (fun o' => ieq
      (total (fun o => Int.mul (en wt s (Rc i) (Nat.add (Nat.mul 2 o) t)) (en wt s (Lc o) (Nat.add (Nat.mul q d) o'))) d)
      (total (fun o => Int.mul (en wt s (Lc i) (Nat.add (Nat.mul q d) o)) (en wt s (Rc o) (Nat.add (Nat.mul 2 o') t))) d)) d) 2) 2) d)

theorem ten_of {d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} (h : tenB d nb wt s wu su Rc Lc Uc = true) : Ten d nb wt s wu su T Rc Lc Uc := by
  have h := Bool.and_eq_true_iff.1 h
  constructor
  · intro i hi w hw q hq
    have := ieq_eq (every_eq (every_eq (every_eq h.1 i hi) w hw) q hq)
    rw [total_eq, total_eq] at this; exact this
  · intro i hi t ht q hq o' ho
    have := ieq_eq (every_eq (every_eq (every_eq (every_eq h.2 i hi) t ht) q hq) o' ho)
    rw [total_eq, total_eq] at this; exact this

noncomputable def rowsB (d nb wt s wu su : ℕ) (Rc Lc Uc RR LL E1 E2 : Code) : Bool :=
  and (and (every (fun p => every (fun α => ieq (en wt s (RR p) α) (cond (Nat.beq (Nat.div α (Nat.mul 2 d)) (Nat.div p d)) (en wt s (Rc (Nat.mod p d)) (Nat.mod α (Nat.mul 2 d))) 0)) (Nat.mul 4 d)) (Nat.mul 2 d))
    (every (fun p => every (fun α => ieq (en wt s (LL p) α) (cond (Nat.beq (Nat.mod α 2) (Nat.mod p 2))
      (en wt s (Lc (Nat.div p 2)) (Nat.add (Nat.mul (Nat.div α (Nat.mul 2 d)) d) (Nat.div (Nat.mod α (Nat.mul 2 d)) 2))) 0)) (Nat.mul 4 d)) (Nat.mul 2 d)))
   (and (every (fun p => every (fun x => ieq (en wu su (E1 p) x) (cond (Nat.beq (Nat.mod x 2) (Nat.div p d)) (en wu su (Uc (Nat.mod p d)) (Nat.div x 2)) 0)) (Nat.pow 2 (Nat.succ nb))) (Nat.mul 2 d))
    (every (fun p => every (fun x => ieq (en wu su (E2 p) x) (cond (Nat.beq (Nat.div x (Nat.pow 2 nb)) (Nat.mod p 2)) (en wu su (Uc (Nat.div p 2)) (Nat.mod x (Nat.pow 2 nb))) 0)) (Nat.pow 2 (Nat.succ nb))) (Nat.mul 2 d)))

theorem cond_beq (a b : ℕ) (x y : ℤ) : (cond (Nat.beq a b) x y) = if a = b then x else y := by
  by_cases h : a = b
  · subst h; rw [if_pos rfl, show Nat.beq a a = true from Nat.beq_refl a]; rfl
  · rw [if_neg h]; cases q : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true q) h

theorem rows_of {d nb wt s wu su : ℕ} {Rc Lc Uc RR LL E1 E2 : Code} (hd : 0 < d) (h : rowsB d nb wt s wu su Rc Lc Uc RR LL E1 E2 = true) :
    Rows d nb wt s wu su Rc Lc Uc RR LL E1 E2 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h1
  obtain ⟨c, e⟩ := Bool.and_eq_true_iff.1 h2
  exact ⟨hd, fun p hp α hα => (ieq_eq (every_eq (every_eq a p hp) α hα)).trans (cond_beq _ _ _ _),
    fun p hp α hα => (ieq_eq (every_eq (every_eq b p hp) α hα)).trans (cond_beq _ _ _ _),
    fun p hp x hx => (ieq_eq (every_eq (every_eq c p hp) x hx)).trans (cond_beq _ _ _ _),
    fun p hp x hx => (ieq_eq (every_eq (every_eq e p hp) x hx)).trans (cond_beq _ _ _ _)⟩

/-- `Λ` symmetric. -/
noncomputable def symB (u s n : ℕ) (A : Code) : Bool := every (fun i => every (fun j => ieq (en u s (A i) j) (en u s (A j) i)) n) n
theorem sym_of {u s n : ℕ} {A : Code} (h : symB u s n A = true) : ∀ i < n, ∀ j < n, iM u s A i j = iM u s A j i :=
  fun i hi j hj => ieq_eq (every_eq (every_eq h i hi) j hj)
/-- `Y = Λᵀ Λ`. -/
noncomputable def squB (uy sy u s n : ℕ) (Y A : Code) : Bool :=
  every (fun i => every (fun j => ieq (en uy sy (Y i) j) (total (fun z => Int.mul (en u s (A z) i) (en u s (A z) j)) n)) n) n
theorem squ_of {uy sy u s n : ℕ} {Y A : Code} (h : squB uy sy u s n Y A = true) :
    ∀ i < n, ∀ j < n, iM uy sy Y i j = ∑ z ∈ range n, iM u s A z i * iM u s A z j := fun i hi j hj => by
  have := ieq_eq (every_eq (every_eq h i hi) j hj)
  rw [total_eq] at this; exact this
/-- A word, and a tensor row, with a single entry. -/
noncomputable def oneB (w s n v : ℕ) (c : ℤ) (x : ℕ) : Bool := every (fun j => ieq (en w s x j) (cond (Nat.beq j v) c 0)) n
theorem one_of {w s n v : ℕ} {c : ℤ} {A : Code} {i : ℕ} (h : oneB w s n v c (A i) = true) : ∀ x < n, iM w s A i x = if x = v then c else 0 :=
  fun x hx => (ieq_eq (every_eq h x hx)).trans (cond_beq _ _ _ _)
theorem one_row {w s d z : ℕ} {c : ℤ} {A : Code} {i : ℕ} (h : oneB w s (2*d) (2*z) c (A i) = true) :
    ∀ q < 2, ∀ o < d, iM w s A i (2*o+q) = if q = 0 ∧ o = z then c else 0 := fun q hq o ho => by
  rw [one_of h _ (by omega)]; exact if_congr (by omega) rfl rfl

/-- The family rows are nonnegative. -/
noncomputable def fpB (d f0 nb wt s w su : ℕ) (Rc Uc : Code) : Bool :=
  and (every (fun i => cond (Nat.ble f0 i) (every (fun x => decide (0 ≤ en w su (Uc i) x)) (Nat.pow 2 nb)) true) d)
    (every (fun i => cond (Nat.ble f0 i) (every (fun q => every (fun o => and (decide (0 ≤ en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)))
      (cond (Nat.ble f0 o) true (ieq (en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)) 0))) d) 2) true) d)
theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.symm ▸ h
theorem ble_f {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases q : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true q) h
theorem fp_of {d f0 nb wt s w su : ℕ} {Rc Uc : Code} (h : fpB d f0 nb wt s w su Rc Uc = true) : FamPos d f0 nb wt s w su Rc Uc := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  constructor
  · intro i hi fi x hx
    have := every_eq a i hi
    rw [ble_t fi, cond_true] at this
    exact of_decide_eq_true (every_eq this x hx)
  · intro i hi fi q hq o ho
    have := every_eq b i hi
    rw [ble_t fi, cond_true] at this
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 (every_eq (every_eq this q hq) o ho)
    refine ⟨of_decide_eq_true c1, fun l => ?_⟩
    rw [ble_f (by omega), cond_false] at c2
    exact ieq_eq c2

/-- The matrix of the flips is nonnegative and lives on the family. -/
noncomputable def pnB (n m f0 u s : ℕ) (N : Code) : Bool := every (fun α => every (fun β => and (decide (0 ≤ en u s (N α) β))
  (or (ieq (en u s (N α) β) 0) (and (Nat.ble f0 (Nat.div (Nat.mod α m) 2)) (Nat.ble f0 (Nat.div (Nat.mod β m) 2))))) n) n
theorem pn_of {n m f0 u s : ℕ} {N : Code} (h : pnB n m f0 u s N = true) :
    ∀ α < n, ∀ β < n, 0 ≤ iM u s N α β ∧ (iM u s N α β ≠ 0 → f0 ≤ α%m/2 ∧ f0 ≤ β%m/2) := by
  intro α hα β hβ
  obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 (every_eq (every_eq h α hα) β hβ)
  refine ⟨of_decide_eq_true c1, fun ne => ?_⟩
  rcases Bool.or_eq_true_iff.1 c2 with c | c
  · exact absurd (ieq_eq c) ne
  · obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 c
    exact ⟨Nat.le_of_ble_eq_true e1, Nat.le_of_ble_eq_true e2⟩
end Theory.KitaevCut.Cert
