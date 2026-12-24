import ProofAudit
import Kitaev.CompactGap
import Bound46010
import Zero
import UniformGap

/-!
# Theorem 1

`checks/spin` proves positive energy density on [0, 0.4601], `checks/cut` proves zero
energy density on [500/1031, 1/2], and `checks/gap` proves one energy gap for all rings
on the same interval. The root library proves the thermodynamic limit and that there are
exactly two ground states. This file joins them for the explicit Pauli Hamiltonian.

`sumGround N α E` says that `E` is the ground energy of the periodic chain with `N` sites.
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
      -- Two ground states and one gap for all sizes on the interval of zero density. The gap is
      -- at least 6/10^4 for rings with 10^9 sites or more.
      ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (500/1031 : ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 2 < N →
        ∀ E : ℝ, sumGround N α E →
          Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
          ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
            E + δ ≤ L ∧ (10^9 ≤ N → E + 6/10^4 ≤ L) := by
  obtain ⟨p, lo, least⟩ := KitaevSpin46010.covered.least
  obtain ⟨δ, hδ, gap⟩ := KitaevGap.uniform_gap_range
  exact ⟨densityE, p, KitaevSpin.pauli_estimates, density_continuous, least, lo,
    KitaevCut.least_zero_le least, by norm_num, fun _ h => KitaevSpin46010.covered h,
    fun _ h => KitaevCut.density_zero_range h.1 h.2, δ, hδ, fun α h N _ hN E hE =>
      ⟨doublet_all hN ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩ hE, fun L ne ev =>
        ⟨gap α h N hN E hE L ne ev, fun big => KitaevGap.gap_large α h N big E hE L ne ev⟩⟩⟩

end Theory.KitaevPaper

#audit_theorem Theory.KitaevPaper.theorem1
