import Kitaev.Upper.Restoration

/-!
# Uniform excitation gap in the physical normalization

The same projected Hamiltonian estimate that gives the total ground energy
also bounds the gap. The final statement is about actual eigenvalues and
the dimension of the ground eigenspace. No choice of projection, basis or
parametrization occurs in its conclusion.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict
open Matrix Set ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open scoped ComplexOrder MatrixOrder

variable {N : ℕ} [NeZero N] {α E : ℝ}

/-- Transported ground doublet, with the exact physical scaling factor. -/
theorem doublet_gap (hN : 2^30 ≤ N) (ha : α ∈ Icc pathLeft (1/2 : ℝ))
    (hE : ground N α E) :
    ∃ D, GroundDoublet (hamiltonian N α) D E ((2*α)^2 * (41/800)) := by
  obtain ⟨s, hs, e⟩ := path_parametrization ha
  rw [ground_unique hE (JW.exact_ground hN hs e)]
  exact ⟨_, JW.exact_doublet hN hs e⟩

/-- A single lower bound holds even at the left endpoint of the path. -/
theorem uniform_gap (ha : α ∈ Icc pathLeft (1/2 : ℝ)) :
    0.051 < (2*α)^2 * (41/800) := by
  calc
    _ < (2*pathLeft)^2 * (41/800) := by norm_num [path_exact, epsilonWidth]
    _ ≤ _ := by
      have := path_pos
      gcongr
      exact ha.1

/-- Wider restoration interval, including both endpoints. The spectral gap refers
to the next *distinct* eigenvalue, since the minimum is exactly twofold. -/
theorem restored_and_gapped (hN : 2^30 ≤ N)
    (ha : α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2)) (hE : ground N α E) :
    densityE α = 0 ∧ (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
    Module.finrank ℂ (Module.End.eigenspace (hamiltonian N α).toLin' (E : ℂ)) = 2 ∧
    ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (hamiltonian N α).toLin' (L : ℂ) →
      E + 0.051 < L := by
  rw [← path_numeric] at ha
  obtain ⟨D, hd⟩ := doublet_gap hN ha hE
  have lo := uniform_gap ha
  refine ⟨path_zero ha, path_rate hN ha hE, hd.dimension (lt_trans (by norm_num) lo), ?_⟩
  intro L ne eigen
  exact (add_lt_add_right lo E).trans_le (hd.eigenvalue_gap ne eigen)

end Theory.KitaevStrict
