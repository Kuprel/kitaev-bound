import Kitaev.Cone.Complement

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Distance and summation on the periodic chain -/

open scoped Classical

theorem rd_exists (N : ℕ) (i : ℤ) :
    ∃ d : ℕ, ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = d :=
  ⟨i.natAbs,i,Int.ModEq.refl _,rfl⟩

def rd (N : ℕ) (i : ℤ) : ℕ := Nat.find (rd_exists N i)

variable {N : ℕ} {i j : ℤ}

theorem rd_repr (N : ℕ) (i : ℤ) :
    ∃ j : ℤ, Int.ModEq N i j ∧ j.natAbs = rd N i := Nat.find_spec (rd_exists N i)

theorem rd_le (e : Int.ModEq N i j) : rd N i ≤ j.natAbs :=
  Nat.find_min' (rd_exists N i) ⟨j,e,rfl⟩

theorem rd_n (N : ℕ) (i : ℤ) : rd N (-i) ≤ rd N i := by
  obtain ⟨k,hk,h⟩ := rd_repr N i
  exact (rd_le hk.neg).trans_eq (by rw [Int.natAbs_neg,h])

@[simp] theorem rd_neg (N : ℕ) (i : ℤ) : rd N (-i) = rd N i :=
  (rd_n N i).antisymm (by simpa using rd_n N (-i))

variable [NeZero N]

end
end Theory.KitaevStrict
