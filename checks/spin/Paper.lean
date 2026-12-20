import ProofAudit
import Kitaev.SpinBase
import Interval45900
import Interval45950
import Interval45980
import Interval46001

/-!
# The first zero of the ground energy density

`DensityBound x y` says the density exceeds 10⁻⁵⁵ everywhere on [x,y].
Each interval has already been checked at both ends with the same witness.
Only the four joins and a restriction to the stated endpoint remain.
-/

set_option autoImplicit false
namespace Theory.KitaevPaper
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevSpin
open scoped Topology

noncomputable abbrev ε := KitaevStrict.epsilonWidth

theorem epsilon_value : ε = 1 / 10^6 := rfl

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
    ∃ p : ℝ, p > 0.46 ∧ p < 1/2 - ε ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (1/2 - ε/(1-ε) : ℝ) (1/2), KitaevPauli.restored α := by
  rw [← KitaevStrict.path_exact]
  exact lower.pauli

/-- The same density bound holds for any sequence of Pauli ground energies. -/
theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.46 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  lower.limit (by norm_num) h fun n => (KitaevPauli.sumGround_iff (by omega) _ _).mp (g n)

/-- Theorem 1, with the finite-size error and the quantitative lower bound. -/
theorem paper :
    ∃ (e : ℝ → ℝ) (p : ℝ), p > 0.46 ∧ p < 1/2 - ε ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ e α = 0} p ∧
      ContinuousOn e (Icc 0 (1/2 : ℝ)) ∧
      (∀ α ∈ Icc 0 (0.46 : ℝ), 1 / 10^55 < e α) ∧
      (∀ α ∈ Icc 0 (1/2 : ℝ),
        (∃ E : ℕ → ℝ, ∀ n, KitaevPauli.sumGround (n+3) α (E n)) ∧
        ∀ E : ℕ → ℝ, (∀ n, KitaevPauli.sumGround (n+3) α (E n)) →
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (e α)) ∧
          ∀ n, |E n / ((n+3 : ℕ) : ℝ) - e α| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ)) ∧
      (∀ α ∈ Icc (1/2 - ε/(1-ε) : ℝ) (1/2), e α = 0 ∧
        ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, KitaevPauli.sumGround N α E →
          0 ≤ E ∧ E ≤ (1/2 : ℝ)^49 / (N : ℝ)^2) := by
  rw [← KitaevStrict.path_exact]
  obtain ⟨p, lo, hi, least⟩ := lower.least
  refine ⟨densityE, p, lo, hi.trans_lt KitaevStrict.path_lt_upper, least,
    density_continuous, fun _ ha => uniform ha, ?_, ?_⟩
  · intro α ha
    refine ⟨⟨ringE α, fun n => (KitaevPauli.sumGround_iff (by omega) _ _).mpr
      (ring_ground α n)⟩, ?_⟩
    intro E g
    have he : E = ringE α := funext fun n =>
      ground_unique ((KitaevPauli.sumGround_iff (by omega) _ _).mp (g n)) (ring_ground α n)
    rw [he]
    exact ⟨ring_limit ha, fun n => KitaevPauli.spin_error ha n
      ((KitaevPauli.spinGround_iff _ _ _).mpr (ring_ground α n))⟩
  · intro α ha
    refine ⟨KitaevStrict.path_zero ha, ?_⟩
    intro N inst hN E g
    have b := KitaevStrict.path_rate (N := N) hN ha
      ((KitaevPauli.sumGround_iff (by omega) _ _).mp g)
    exact ⟨b.1, (le_div_iff₀ (by positivity)).2 ((mul_comm _ _).trans_le b.2)⟩

end Theory.KitaevPaper

#audit_theorem Theory.KitaevPaper.epsilon_value
#audit_theorem Theory.KitaevPaper.toCertificateEndpoint
#audit_theorem Theory.KitaevPaper.uniform
#audit_theorem Theory.KitaevPaper.pauli
#audit_theorem Theory.KitaevPaper.pauli_zero_gt_46
#audit_theorem Theory.KitaevPaper.first_zero_pauli
#audit_theorem Theory.KitaevPaper.paper
