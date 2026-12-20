import Batch

set_option autoImplicit false
namespace Theory.KitaevBatch.Pack

def groupTest (f : Nat → Bool) (k d : Nat) : Prop := every (fun i => f (i+k)) d = true

structure group (f : Nat → Bool) (k d : Nat) : Prop where
  proof : groupTest f k d

private theorem allRows {p : Nat → Bool} {d : Nat} :
    every p d = true ↔ ∀ i < d, p i = true := by
  induction d with
  | zero => simp [every]
  | succ d ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun h j hj => if e : j = d then e ▸ h.1 else h.2 j (by omega),
      fun h => ⟨h d d.lt_succ_self, fun j hj => h j (by omega)⟩⟩

theorem join {f : Nat → Bool} {k d e : Nat}
    (a : group f k d) (b : group f (d+k) e) : group f k (d+e) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  constructor
  simp only [groupTest, allRows] at a b ⊢
  intro i hi
  by_cases h : i < d
  · exact a i h
  · have u := b (i-d) (by omega)
    simpa only [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_not_lt h)] using u

theorem whole {f : Nat → Bool} {d : Nat} (a : group f 0 d) : every f d = true := a.proof

theorem bump {f : Nat → Bool} {d : Nat} (part : every f d = true) (last : f d = true) :
    every f (d+1) = true := by
  rw [every, Bool.and_eq_true]
  exact ⟨last, part⟩

end Theory.KitaevBatch.Pack
