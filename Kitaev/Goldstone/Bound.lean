import Kitaev.Goldstone.Diagonal
import Kitaev.Goldstone.Phase
import Kitaev.Goldstone.Variational
import Kitaev.GroundMomentum

/-!
# Variational upper bound on the physical periodic gap

Combining the translation, current and matrix inequalities gives a
finite size estimate at every interior coupling. The step is
2 sin(π/N), including on rings of odd length.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open Matrix ManyBitPauli KitaevStrict KitaevPauli UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {α E δ : ℝ} {D : Register N}

def trial (N : ℕ) [NeZero N] (α : ℝ) : Register N := mode (density α) wave

theorem orthogonal (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (hE : ground N α E)
    (hd : GroundDoublet (hamiltonian N α) D E δ) : D * trial N α * D = 0 := by
  have e (i : Fin N) : D * density α i * D = D * density α 0 * D := by
    rw [← density_shift hα.1 i, Ring.translated_corner (by omega) hα hE hd]
  simp only [trial, mode, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e,
    ← Finset.sum_smul, wave_sum hN, zero_smul]

private theorem hamiltonian_eq (N : ℕ) [NeZero N] (α : ℝ) :
    hamiltonian N α = (1/2 : ℝ) • (charge N α * charge N α) := by
  rw [hamiltonian, pow_two, ← Complex.coe_smul]
  norm_num

private theorem trial_lower (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) :
    (4*E) • (1 : Register N) ≤
      star (trial N α) * trial N α + trial N α * star (trial N α) := by
  have q := density_local hN hα.1
  have e : E • (1 : Register N) ≤ hamiltonian N α := by
    rw [← sub_nonneg, ← Complex.coe_smul, nonneg_iff_posSemidef]
    exact hE.1
  have lo := smul_le_smul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)
  rw [hamiltonian_eq, smul_smul, smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul] at lo
  have sq := squares_lower hN hα.1 lo
  have square := q.square hN
  rw [density_sum hα.1, Finset.sum_add_distrib] at square
  have decomp : (∑ i, bond (density α) i) =
      charge N α * charge N α - ∑ i, Goldstone.diag (density α) i := by
    rw [square, add_sub_cancel_left]
  rw [trial, q.mode_square hN wave_norm, density_sum hα.1]
  simp_rw [wave_step, ← Finset.smul_sum, decomp]
  have t := add_le_add (smul_le_smul_of_nonneg_left lo (step_short hN))
    (smul_le_smul_of_nonneg_left sq (sq_nonneg (step N)))
  convert t using 1 <;> module


private theorem trial_cost (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) :
    let C := diff (hamiltonian N α) (trial N α)
    ‖C * star C + star C * C‖ ≤ 56*N*α^2*(1+α)^2*(step N)^2 := by
  have q := density_local hN hα.1
  have h := q.estimate wave (current_norm hN hα (fun i => (wave_step i).le))
  have t : diff (hamiltonian N α) (trial N α) =
      (1/2:ℝ) • (∑ i : Fin N, current (density α) wave i) := by
    rw [← q.commutator hN, density_sum hα.1, hamiltonian_eq, diff, diff, trial,
      smul_mul_assoc, mul_smul_comm, smul_sub]
  dsimp only
  rw [t, star_smul, star_trivial, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

/-- Every lower bound δ on the gap above the ground doublet obeys
the single-mode upper bound, including when δ is the exact gap. -/
theorem gap_bound (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) (hd : GroundDoublet (hamiltonian N α) D E δ) (hδ : 0 ≤ δ) :
    δ^2 * (2*E/N) ≤ 28*α^2*(1+α)^2*(step N)^2 := by
  have t := variational hd hδ (orthogonal hN hα hE hd)
    (trial_lower hN hα hE) (trial_cost hN hα)
  have n : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  field_simp
  linarith

end
end Theory.Goldstone
