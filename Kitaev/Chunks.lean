import Kitaev.Check

namespace Theory.KitaevCheck

/-- Split a large finite check into independent groups of consecutive rows. -/
theorem splitRows (s : ℕ) {n : ℕ} {p : ℕ → Bool}
    (h : n = s+s) (l : every p s = true)
    (r : every (fun i => p (i+s)) s = true) : every p n = true := by
  rw [every_eq] at l r ⊢
  intro i hi
  by_cases h' : i < s
  · exact l i h'
  · have z := r (i-s) (by omega)
    simpa only [Nat.sub_add_cancel (Nat.le_of_not_lt h')] using z

end Theory.KitaevCheck
