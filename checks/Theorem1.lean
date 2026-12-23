import ProofAudit
import Kitaev.SpinGap
import Bound46010
import Zero

/-!
# Theorem 1

`checks/spin` proves positive energy density on [0, 0.4601] and `checks/cut` proves
zero energy density on [500/1031, 1/2]. The root library proves the thermodynamic limit
and the excitation gap near 1/2. This file joins them for the explicit Pauli Hamiltonian.

`sumGround N α E` says that `E` is the ground energy of the periodic chain with `N` sites,
and `Separated N α δ` that every other eigenvalue lies at least `δ` above it.
-/

set_option autoImplicit false
namespace Theory.KitaevPaper
open Filter Set KitaevLimit KitaevPauli
open scoped Topology

/-- The first zero `p` of the energy density `e`, the interval of zero density and the gap. -/
theorem theorem1 :
    ∃ (e : ℝ → ℝ) (p : ℝ),
      -- The density is the limit of the ground energies per site, and it is continuous.
      (∀ α ∈ Icc 0 (1/2 : ℝ),
        (∃ E : ℕ → ℝ, ∀ n, sumGround (n+3) α (E n)) ∧
        ∀ E : ℕ → ℝ, (∀ n, sumGround (n+3) α (E n)) →
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (e α)) ∧
          ∀ n, |E n / ((n+3 : ℕ) : ℝ) - e α| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ)) ∧
      ContinuousOn e (Icc 0 (1/2 : ℝ)) ∧
      -- Its first zero.
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ e α = 0} p ∧
      0.4601 < p ∧ p ≤ 500/1031 ∧ (500/1031 : ℝ) < 0.485 ∧
      (∀ α ∈ Icc 0 (0.4601 : ℝ), 1 / 10^55 < e α) ∧
      (∀ α ∈ Icc (500/1031 : ℝ) (1/2), e α = 0) ∧
      -- Energy, multiplicity and gap on long rings near 1/2.
      (∀ α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 2^30 ≤ N →
        ∀ E : ℝ, sumGround N α E →
          (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
          Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
          ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
            E + 0.051 < L) ∧
      -- One gap for all sizes on the same interval.
      ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2),
        ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ := by
  obtain ⟨p, lo, _, least⟩ := KitaevSpin46010.covered.least
  exact ⟨densityE, p, KitaevSpin.pauli_estimates, density_continuous, least, lo,
    KitaevCut.least_zero_le least, by norm_num, fun _ h => KitaevSpin46010.covered h,
    fun _ h => KitaevCut.density_zero_range h.1 h.2, fun _ h => (restored_and_gapped h).2,
    all_sizes_gap⟩

end Theory.KitaevPaper

#audit_theorem Theory.KitaevPaper.theorem1
