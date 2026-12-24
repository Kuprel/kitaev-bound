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
open KitaevPauli Set

/-- **The gap of large rings.** With `10^9` sites or more it is at least `6/10^4` at every coupling
in [500/1031, 1/2]. This is the second part of Theorem 5. -/
theorem gap_large : ∀ α ∈ Icc (500/1031 : ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 10^9 ≤ N →
    Separated N α (6/10^4) := fun α hα _ _ hN =>
  Ring.large_rings (by
    rw [show (478/10^4 : ℝ) = (Tables.low : ℝ) by simp only [Tables.low]; norm_num]
    exact Tables.chain_all) hN α hα

/-- **One gap for all rings and all couplings in [500/1031, 1/2].** This is the first part of
Theorem 5. -/
theorem uniform_gap_range : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (500/1031 : ℝ) (1/2),
    ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ :=
  remove_cutoff isCompact_Icc (fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩) (by norm_num)
    gap_large

/-- The ground energy decays exponentially with the length, at one rate on the interval. -/
theorem energy_range : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Ico (500/1031 : ℝ) (1/2),
    ∀ (N : ℕ) [NeZero N], 15 ≤ N → ∀ E : ℝ, sumGround N α E →
      E ≤ 130*N^2*(2:ℝ)^(-(((N-3)/2 : ℕ)*δ/(36/5+δ)) : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := uniform_gap_range
  exact ⟨δ, hδ, fun α ha N _ hN E hE => energy_of_gap hN
    ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩ hE hδ (h α ⟨ha.1, ha.2.le⟩ N (by omega))⟩

/-- For rings with `10^9` sites or more the rate is explicit. -/
theorem energy_large : ∀ α ∈ Ico (500/1031 : ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 10^9 ≤ N →
    ∀ E : ℝ, sumGround N α E →
      E ≤ 130*N^2*(2:ℝ)^(-(((N-3)/2 : ℕ)*(6/10^4)/(36/5+6/10^4)) : ℝ) :=
  fun α ha N _ hN _ hE => energy_of_gap (by omega) ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩ hE
    (by norm_num) (gap_large α ⟨ha.1, ha.2.le⟩ N hN)

end Theory.KitaevGap

#audit_theorem Theory.KitaevGap.gap_large
#audit_theorem Theory.KitaevGap.uniform_gap_range
#audit_theorem Theory.KitaevGap.energy_range
#audit_theorem Theory.KitaevGap.energy_large
