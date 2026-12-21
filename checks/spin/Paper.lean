import ProofAudit
import Kitaev.Stages.Result
import Interval45900
import Interval45950
import Interval45980
import Interval46001

/-!
# The first zero of the ground energy density

`DensityBound x y` says the density exceeds 10⁻⁵⁵ everywhere on [x,y].
Each interval has already been checked at both ends with the same witness.
The four joins below suffice for the fourteen-site result. The fifteen-site
case in Bound46010.lean adds a final interval and uses the same upper bound.
-/

set_option autoImplicit false
namespace Theory.KitaevPaper
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevSpin
open scoped Topology

/-- The root library covers the first four intervals. The next four
use blocks of eleven, twelve, thirteen and fourteen sites. -/
theorem toCertificateEndpoint : DensityBound 0 0.46001 :=
  start.join Batched45900.bound
    |>.join Batched45950.bound
    |>.join Batched45980.bound
    |>.join Batched46001.bound

private theorem lower : DensityBound 0 0.46 :=
  toCertificateEndpoint.restrict (by norm_num)

theorem uniform {α : ℝ} (h : α ∈ Icc 0 (0.46 : ℝ)) : 1 / 10^55 < densityE α :=
  lower h

/-- Every nonnegative zero lies strictly beyond the closed interval. -/
theorem pauli_zero_gt_46 {p : ℝ} (hp : 0 ≤ p) (hz : KitaevPauli.restored p) : p > 0.46 :=
  lower.pauli_zero_gt (by norm_num) hp hz

theorem first_zero_pauli :
    ∃ p : ℝ, p > 0.46 ∧ p < 0.499247 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (10000000/20030167 : ℝ) (1/2), KitaevPauli.restored α :=
  lower.staged

/-- The same density bound holds for any sequence of Pauli ground energies. -/
theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.46 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  lower.pauli_limit (by norm_num) h g

/-- Bounds in the normalization of the periodic spin Hamiltonian.
The same statement applies to each certified lower endpoint. -/
def Bounds (b : ℝ) : Prop :=
    ∃ (e : ℝ → ℝ) (p : ℝ), b < p ∧ p < 0.49925 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ e α = 0} p ∧
      ContinuousOn e (Icc 0 (1/2 : ℝ)) ∧
      (∀ α ∈ Icc 0 b, 1 / 10^55 < e α) ∧
      (∀ α ∈ Icc 0 (1/2 : ℝ),
        (∃ E : ℕ → ℝ, ∀ n, KitaevPauli.sumGround (n+3) α (E n)) ∧
        ∀ E : ℕ → ℝ, (∀ n, KitaevPauli.sumGround (n+3) α (E n)) →
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (e α)) ∧
          ∀ n, |E n / ((n+3 : ℕ) : ℝ) - e α| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ)) ∧
      (∀ α ∈ Icc (0.49925 : ℝ) (1/2), e α = 0 ∧
        ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, KitaevPauli.sumGround N α E →
          (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
          Module.finrank ℂ (Module.End.eigenspace (KitaevPauli.spinSum N α).toLin' (E : ℂ)) = 2 ∧
          ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (KitaevPauli.spinSum N α).toLin' (L : ℂ) →
            E + 0.00628 < L) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (0.49925 : ℝ) (1/2),
        ∀ (N : ℕ) [NeZero N], 2 < N → KitaevPauli.Separated N α δ)

theorem combine {b : ℝ} (hb : DensityBound 0 b) : Bounds b := by
  obtain ⟨p, lo, _, least⟩ := hb.least
  obtain ⟨δ, hδ, hgap⟩ := KitaevStrict.span_49925.all_sizes
  refine ⟨densityE, p, lo, KitaevStrict.least_zero_lt_49925 least, least,
    density_continuous, fun _ ha => hb ha, pauli_estimates,
    fun _ ha => ⟨KitaevStrict.zero_from_49925 ha,
      (KitaevPauli.restored_and_gapped_49925 ha).2⟩, δ, hδ, ?_⟩
  intro α ha
  exact hgap α ⟨(by norm_num : (10000000/20030047 : ℝ) ≤ 0.49925).trans ha.1, ha.2⟩

/-- Fourteen-site corollary. -/
theorem paper : Bounds 0.46 := combine lower

end Theory.KitaevPaper

#print Theory.KitaevPaper.Bounds
#audit_theorem Theory.KitaevPaper.combine
#audit_theorem Theory.KitaevPaper.toCertificateEndpoint
#audit_theorem Theory.KitaevPaper.uniform
#audit_theorem Theory.KitaevPaper.pauli
#audit_theorem Theory.KitaevPaper.pauli_zero_gt_46
#audit_theorem Theory.KitaevPaper.first_zero_pauli
#audit_theorem Theory.KitaevPaper.paper
