import Kitaev.Goldstone.Density
import Kitaev.PeriodicRows

/-!
# The diagonal part of the charge square

The square of each individual density is diagonal in the spin basis.
Products at different sites flip two distinct bits. Thus removing the
mixed terms from Q² preserves every scalar lower bound on Q².
-/

set_option autoImplicit false

namespace Theory.Goldstone
open Matrix ManyBitPauli KitaevStrict KitaevPauli UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {α E : ℝ}

private theorem density_zero (i : Fin N) (α : ℝ) (x : Bits N) (u : Bits N → ℂ)
    (h : u (Ring.flip (i+1) x) = 0) : (density α i *ᵥ u) x = 0 := by
  rw [density, coeff, site_reflection, ← mulVec_mulVec, sub_mulVec,
    smul_mulVec, smul_mulVec, one_mulVec, neg_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.neg_apply, Ring.z_action, Ring.b_action, h]
  simp

private theorem entry_zero (α : ℝ) (i j : Fin N) (x y : Bits N)
    (h : Ring.flip (j+1) (Ring.flip (i+1) x) ≠ y) :
    (density α i * density α j) x y = 0 := by
  change Matrix.col (density α i * density α j) y x = 0
  rw [← Matrix.mulVec_single_one, ← mulVec_mulVec]
  exact density_zero _ _ _ _ (density_zero _ _ _ _ (Pi.single_eq_of_ne h 1))

theorem squares_lower (hN : 4 ≤ N) (hα : 0 < α)
    (lo : E • (1 : Register N) ≤ charge N α * charge N α) :
    E • (1 : Register N) ≤ ∑ i : Fin N, Goldstone.diag (density α) i := by
  rw [← sub_nonneg, nonneg_iff_posSemidef] at lo ⊢
  have h := PosSemidef.diagonal (d := Matrix.diag (charge N α * charge N α -
    E • (1 : Register N))) (fun _ => lo.diag_nonneg)
  suffices (∑ i : Fin N, Goldstone.diag (density α) i) - E • (1 : Register N) =
      Matrix.diagonal (Matrix.diag (charge N α * charge N α - E • (1 : Register N))) by
    rw [this]
    exact h
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [diagonal_apply_eq, Matrix.diag_apply, ← density_sum hα,
      (density_local hN hα).square hN, Finset.sum_add_distrib, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.add_apply]
    have hz (i : Fin N) : bond (density α) i x x = 0 := by
      rw [bond, Matrix.add_apply, entry_zero, entry_zero, add_zero]
      all_goals
        intro e
        have v := congrFun e (i+1)
        simp only [Ring.flip_same, Ring.flip_other (apart hN (i+1)).1.symm] at v
        exact (by decide : (1 : Fin 2) ≠ 0) (add_left_cancel (v.trans (add_zero _).symm))
    simp [Matrix.sum_apply, hz]
  rw [diagonal_apply_ne _ hxy, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, one_apply_ne hxy,
    smul_zero, sub_zero]
  exact Finset.sum_eq_zero fun i _ => entry_zero α i i x y (by simpa using hxy)

end
end Theory.Goldstone
