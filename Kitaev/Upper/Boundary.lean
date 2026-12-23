import Kitaev.Upper.Wave

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Boundary estimates for an interaction crossing the edge of an interval -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

def Exterior (m : ℕ) (g : Register N) := ∀ y, Off 0 m y → Commute y g

theorem disjoint (hy : Off j n y) (ey : EvenOp y) (far : m+n < rd N j) :
    Exterior m y := by
  intro x hx
  symm
  apply commute_of_even ey
  intro i g hg
  rcases lt_or_ge n (rd N (j-i)) with e|e
  · exact Or.inl (hy _ _ hg e)
  exact Or.inr (hx _ _ hg (by rw [zero_sub,rd_neg];have := rd_tri N j i;omega))

theorem interior (hy : Off j n y) (h : rd N j+n ≤ m) :
    Off 0 m y := by
  intro i g hg hi
  rw [zero_sub,rd_neg] at hi
  have a := rd_tri N i j
  rw [rd_symm] at a
  exact hy _ _ hg (by omega)

namespace Weight
variable {W : Weight} {K : Register N} {I : ℝ}

/-- Remove an interior and an exterior Hamiltonian at every cut.  Only
the commutator with the remaining boundary interaction needs estimating. -/
def Rate (W : Weight) (K : Register N) (J : ℝ) : Prop :=
  ∀ (x : Register N) (D : ℝ), W.Has x D → ∀ m : ℕ,
    ∃ G H : Register N, IsSelfAdjoint G ∧ IsSelfAdjoint H ∧ Off 0 m G ∧ Exterior m H ∧
      ‖br (K-(G+H)) x‖ * W.w (m+1) ≤ J*D

theorem Rate.neg (hk : W.Rate K I) : W.Rate (-K) I := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := hk _ _ hx m
  refine ⟨-G,-H,a.neg,b.neg,fun i t ht hi => (c i t ht hi).neg_right,
    fun z hz => (d z hz).neg_right,?_⟩
  rw [show br (-K-(-G+ -H)) x = -br (K-(G+H)) x by unfold br; noncomm_ring,norm_neg]
  exact r

end Weight
end JW

end
end Theory.KitaevStrict
