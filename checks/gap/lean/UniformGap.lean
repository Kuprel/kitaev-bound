import ProofAudit
import Kitaev.Exponential
import ChainRange
import RingRange

/-!
# One energy gap for all rings from 500/1031 to 1/2

`Separated N α δ` says that every eigenvalue of the periodic chain with `N` sites, except
the ground energy, lies at least `δ` above the ground energy.
-/

set_option autoImplicit false
namespace Theory.KitaevGap
open KitaevPauli

/-- **One gap for all rings and all couplings in [500/1031, 1/2].** This is Theorem 5. -/
theorem uniform_gap_range : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Icc (500/1031 : ℝ) (1/2),
    ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ :=
  Ring.gap_of_chains (c := (Tables.low : ℝ)) (by simp only [Tables.low]; norm_num)
    (by simp only [Tables.low]; norm_num) Tables.chain_all

/-- The ground energy decays exponentially with the length, at one rate on the interval. -/
theorem energy_range : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Ico (500/1031 : ℝ) (1/2),
    ∀ (N : ℕ) [NeZero N], 15 ≤ N → ∀ E : ℝ, sumGround N α E →
      E ≤ 130*N^2*(2:ℝ)^(-(((N-3)/2 : ℕ)*δ/(36/5+δ)) : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := uniform_gap_range
  exact ⟨δ, hδ, fun α ha N _ hN E hE => energy_of_gap hN
    ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩ hE hδ (h α ⟨ha.1, ha.2.le⟩ N (by omega))⟩

end Theory.KitaevGap

#audit_theorem Theory.KitaevGap.uniform_gap_range
#audit_theorem Theory.KitaevGap.energy_range
