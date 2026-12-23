import Kitaev.Gap.LCertN

/-! Boolean checks of the data of the noise certificates. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code total total_eq)

noncomputable def posLB (d nb wt s wu su : ℕ) (J : ℕ → Bool) (Rc Uc : Code) :
    Bool := every (fun i => or (Bool.not (J i))
  (and (every (fun x => Int.ble' 0 (en wu su (Uc i) x)) (Nat.pow 2 nb))
    (every (fun q => every (fun o => and (Int.ble' 0 (en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)))
        (or (J o) (ieq (en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)) 0))) d) 2))) d
theorem pos_of {d nb wt s wu su : ℕ} {J : ℕ → Bool} {Rc Uc : Code}
    (h : posLB d nb wt s wu su J Rc Uc = true) : PosL d nb wt s wu su J Rc Uc := by
  have g : ∀ i < d, J i = true → (every (fun x => Int.ble' 0 (en wu su (Uc i) x)) (Nat.pow 2 nb)
      = true ∧
      every (fun q => every (fun o => and (Int.ble' 0 (en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)))
          (or (J o) (ieq (en wt s (Rc i) (Nat.add (Nat.mul 2 o) q)) 0))) d) 2 = true) :=
        fun i hi j => by
    rcases Bool.or_eq_true_iff.1 (every_eq h i hi) with c | c
    · rw [j] at c; exact absurd c (by simp)
    · exact Bool.and_eq_true_iff.1 c
  constructor
  · intro i hi j x hx
    exact Eq.mp (Int.ble'_eq_true _ _) (every_eq (g i hi j).1 x hx)
  · intro i hi j q hq o ho
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (every_eq (every_eq (g i hi j).2 q hq) o ho)
    refine ⟨Eq.mp (Int.ble'_eq_true _ _) a, fun c => ?_⟩
    rcases Bool.or_eq_true_iff.1 b with e | e
    · rw [c] at e; exact absurd e (by simp)
    · exact ieq_eq e

noncomputable def sym1 (u s n : ℕ) (A : Code) :
    Bool := every (fun i => every (fun j => ieq (en u s (A i) j) (en u s (A j) i)) n) n
theorem sym1_of {u s n : ℕ} {A : Code} (h : sym1 u s n A = true) :
    ∀ i < n, ∀ j < n, iM u s A i j = iM u s A j i :=
  fun i hi j hj => ieq_eq (every_eq (every_eq h i hi) j hj)
noncomputable def squ1 (uy sy u s n : ℕ) (Y A : Code) :
    Bool :=
  every (fun i => every (fun j => ieq (en uy sy (Y i) j)
    (total (fun z => Int.mul (en u s (A z) i) (en u s (A z) j)) n)) n) n
theorem squ1_of {uy sy u s n : ℕ} {Y A : Code} (h : squ1 uy sy u s n Y A = true) :
    ∀ i < n, ∀ j < n, iM uy sy Y i j = ∑ z ∈ range n, iM u s A z i * iM u s A z j :=
  fun i hi j hj => by
  have := ieq_eq (every_eq (every_eq h i hi) j hj)
  rw [total_eq] at this; exact this

noncomputable def pnB (n : ℕ) (lo hi : ℤ) :
    Bool :=
  every
    (fun v =>
    every (fun i => every (fun j => and (Int.ble' 0 (nM lo hi v i j))
    (or (ieq (nM lo hi v i j) 0) (and (Jn i) (Jn j)))) n) n) 2
theorem pn_of {n : ℕ} {lo hi : ℤ} (h : pnB n lo hi = true) :
    ∀ v < 2, ∀ i < n, ∀ j < n, 0 ≤ nM lo hi v i j ∧ (nM lo hi v i j ≠ 0 → Jn i = true ∧ Jn j = true)
    := fun v hv i hi j hj => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 (every_eq (every_eq (every_eq h v hv) i hi) j hj)
  refine ⟨Eq.mp (Int.ble'_eq_true _ _) a, fun c => ?_⟩
  rcases Bool.or_eq_true_iff.1 b with e | e
  · exact absurd (ieq_eq e) c
  · exact Bool.and_eq_true_iff.1 e
noncomputable def cnB (D nb wt s wu su T u0 k : ℕ) (Rc Uc : Code) (gn gd : ℕ) (lo hi : ℤ) : Bool :=
  every
      (fun v =>
      every (fun a => every (fun j => cvr D nb wt s wu su T u0 k Jn Rc Uc gn gd (nM lo hi) iaN ijN v
      a j) 13) 2) 2
theorem cn_of {D nb wt s wu su T u0 k : ℕ} {Rc Uc : Code} {gn gd : ℕ} {lo hi : ℤ}
    (h : cnB D nb wt s wu su T u0 k Rc Uc gn gd lo hi = true) :
    ∀ v < 2, ∀ a < 2, ∀ j < 13, cvr D nb wt s wu su T u0 k Jn Rc Uc gn gd (nM lo hi) iaN ijN v a j
    = true := fun v hv a ha j hj => every_eq (every_eq (every_eq h v hv) a ha) j hj
end Theory.KitaevGap.LCert
