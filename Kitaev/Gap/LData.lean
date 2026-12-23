import Kitaev.Gap.LRawW

/-! Boolean checks of the stored tensors and rows. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code total total_eq)
open KitaevCut.Window (Mat)

theorem beq_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

noncomputable def endsB (d0 d nb wt s wu su : ℕ) (Rc Uc : Code) : Bool :=
  and (every
      (fun i =>
      every (fun t => every (fun o => or (ieq (en wt s (Rc i) (Nat.add (Nat.mul 2 o) t)) 0)
      (and (Nat.beq t (Ls d0 d i)) (Nat.beq (Nat.div o d) (Nat.div i d)))) (Nat.mul 2 d)) 2)
      (Nat.mul 2 d))
    (every (fun i => every (fun w => or (ieq (en wu su (Uc i) w) 0)
        (and (Nat.beq (Nat.mod w 2) (Nat.div i d)) (Nat.beq (Nat.div w (Nat.pow 2 (Nat.pred nb)))
        (Ls d0 d i)))) (Nat.pow 2 nb)) (Nat.mul 2 d))
theorem ends_of {d0 d nb wt s wu su : ℕ} {Rc Uc : Code} (h : endsB d0 d nb wt s wu su Rc Uc
    = true) : Ends d0 d nb wt s wu su Rc Uc := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  constructor
  · intro i hi t ht o ho z
    rcases Bool.or_eq_true_iff.1 (every_eq (every_eq (every_eq a i hi) t ht) o ho) with c | c
    · exact absurd (ieq_eq c) z
    · obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
      exact ⟨beq_eq c1, beq_eq c2⟩
  · intro i hi w hw z
    rcases Bool.or_eq_true_iff.1 (every_eq (every_eq b i hi) w hw) with c | c
    · exact absurd (ieq_eq c) z
    · obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
      exact ⟨beq_eq c1, beq_eq c2⟩

/-- Rows of a stored matrix taken from another one. -/
noncomputable def takeB (w s n m : ℕ) (A C : Code) (f : ℕ → ℕ) (o : ℕ → ℕ) :
    Bool := every (fun p => every (fun i => ieq (en w s (A p) i) (en w s (C (f p)) (o i))) m) n
theorem take_of {w s n m : ℕ} {A C : Code} {f o : ℕ → ℕ} (h : takeB w s n m A C f o = true) :
    ∀ p < n, ∀ i < m, iM w s A p i = iM w s C (f p) (o i) :=
  fun p hp i hi => ieq_eq (every_eq (every_eq h p hp) i hi)

noncomputable def rowsLB (d0 d nb wt s wu su : ℕ) (Rc Lc Uc : Code) (RR LL RL : ℕ → Code)
    (LX : Code) (E1 E2 : ℕ → Code) : Bool :=
  and (takeB wt s d (Nat.mul 2 d) LX Lc (Pl d0 d 1) (fun i =>
      Nat.add (Nat.mul (Nat.div i d) (Nat.mul 2 d)) (Pl d0 d 1 (Nat.mod i d)))) (every (fun q =>
    and (and (takeB wt s d (Nat.mul 2 d) (RR q) Rc (Pl d0 d q) (fun i => Nat.add (Nat.mul 2 i) q))
        (takeB wt s d (Nat.mul 2 d) (LL q) Lc (fun p => Nat.add (Nat.mul q d) p)
        (fun i => Nat.add (Nat.mul q (Nat.mul 2 d)) i)))
     (and (takeB wt s d (Nat.mul 2 d) (RL q) Rc (fun p => Nat.add (Nat.mul q d) p)
         (fun i => Nat.add (Nat.mul 2 (Nat.add (Nat.mul q d) (Nat.mod i d))) (Nat.div i d)))
      (and (takeB wu su d (Nat.pow 2 (Nat.pred nb)) (E1 q) Uc (Pl d0 d q)
          (fun x => Nat.add x (Nat.mul (Nat.pow 2 (Nat.pred nb)) q)))
        (takeB wu su d (Nat.pow 2 (Nat.pred nb)) (E2 q) Uc (fun p => Nat.add (Nat.mul q d) p)
            (fun x => Nat.add q (Nat.mul 2 x)))))) 2)
theorem rowsL_of {d0 d nb wt s wu su : ℕ} {Rc Lc Uc : Code} {RR LL RL : ℕ → Code} {LX : Code}
    {E1 E2 : ℕ → Code}
    (h : rowsLB d0 d nb wt s wu su Rc Lc Uc RR LL RL LX E1 E2 = true) :
    RowsL d0 d nb wt s wu su Rc Lc Uc RR LL RL LX E1 E2 := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  have g : ∀ q < 2, _ := fun q hq => Bool.and_eq_true_iff.1 (every_eq b q hq)
  exact ⟨fun t ht => take_of (Bool.and_eq_true_iff.1 (g t ht).1).1, fun t ht =>
      take_of (Bool.and_eq_true_iff.1 (g t ht).1).2, fun t ht =>
      take_of (Bool.and_eq_true_iff.1 (g t ht).2).1,
    take_of a, fun t ht => take_of (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (g t ht).2).2).1,
        fun t ht => take_of (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (g t ht).2).2).2⟩

/-- The blocks of `Λ` are symmetric. -/
noncomputable def symL (u s n : ℕ) (A : Code) :
    Bool :=
  every
    (fun v =>
    every (fun i => every (fun j => ieq (en u s (A (Nat.add (Nat.mul v n) i)) j)
    (en u s (A (Nat.add (Nat.mul v n) j)) i)) n) n) 4
theorem symL_of {u s n : ℕ} {A : Code} (h : symL u s n A = true) :
    ∀ v < 4, ∀ i < n, ∀ j < n, iM u s A (v*n+i) j = iM u s A (v*n+j) i :=
  fun v hv i hi j hj => ieq_eq (every_eq (every_eq (every_eq h v hv) i hi) j hj)
/-- Their squares. -/
noncomputable def squL (uy sy u s n : ℕ) (Y A : Code) :
    Bool := every (fun v => every (fun i => every (fun j =>
  ieq (en uy sy (Y (Nat.add (Nat.mul v n) i)) j) (total (fun z =>
      Int.mul (en u s (A (Nat.add (Nat.mul v n) z)) i) (en u s (A (Nat.add (Nat.mul v n) z)) j)) n))
      n) n) 4
theorem squL_of {uy sy u s n : ℕ} {Y A : Code} (h : squL uy sy u s n Y A = true) :
    ∀ v < 4, ∀ i < n, ∀ j < n, iM uy sy Y (v*n+i) j = ∑ z ∈ range n,
    iM u s A (v*n+z) i * iM u s A (v*n+z) j := fun v hv i hi j hj => by
  have := ieq_eq (every_eq (every_eq (every_eq h v hv) i hi) j hj)
  rw [total_eq] at this; exact this

/-! The two tests of the tensors, split by the first index. -/
noncomputable def ten1B (d nb wt s wu su : ℕ) (Rc Lc Uc : Code) (i : ℕ) :
    Bool := every (fun w => every (fun q => ieq
  (total
      (fun o =>
      Int.mul
      (en wt s (Rc i) (Nat.add (Nat.mul 2 o) (Nat.div (Nat.add q (Nat.mul 2 w)) (Nat.pow 2 nb))))
      (en wu su (Uc o) (Nat.mod (Nat.add q (Nat.mul 2 w)) (Nat.pow 2 nb)))) d)
  (total (fun o => Int.mul (en wt s (Lc i) (Nat.add (Nat.mul q d) o)) (en wu su (Uc o) w)) d)) 2)
      (Nat.pow 2 nb)
noncomputable def ten2B (d wt s : ℕ) (Rc Lc : Code) (i : ℕ) :
    Bool := every (fun t => every (fun q => every (fun o' => ieq
  (total (fun o => Int.mul (en wt s (Rc i) (Nat.add (Nat.mul 2 o) t))
      (en wt s (Lc o) (Nat.add (Nat.mul q d) o'))) d)
  (total (fun o => Int.mul (en wt s (Lc i) (Nat.add (Nat.mul q d) o))
      (en wt s (Rc o) (Nat.add (Nat.mul 2 o') t))) d)) d) 2) 2
theorem ten_of' {d nb wt s wu su T : ℕ} {Rc Lc Uc : Code}
    (h1 : ∀ i < d, ten1B d nb wt s wu su Rc Lc Uc i = true)
    (h2 : ∀ i < d, ten2B d wt s Rc Lc i = true) :
    Ten d nb wt s wu su T Rc Lc Uc := by
  constructor
  · intro i hi w hw q hq
    have := ieq_eq (every_eq (every_eq (h1 i hi) w hw) q hq)
    rw [total_eq, total_eq] at this; exact this
  · intro i hi t ht q hq o' ho
    have := ieq_eq (every_eq (every_eq (every_eq (h2 i hi) t ht) q hq) o' ho)
    rw [total_eq, total_eq] at this; exact this
end Theory.KitaevGap.LCert
