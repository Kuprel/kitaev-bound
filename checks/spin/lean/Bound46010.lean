import ProofAudit
import Paper
import Interval46010

/-! The first-zero bounds with the fifteen-site certificate. -/

set_option autoImplicit false
namespace Theory.KitaevSpin46010
open Filter Set KitaevSpin KitaevPaper KitaevLimit
open scoped Topology

theorem covered : DensityBound 0 0.4601 :=
  toCertificateEndpoint.join Batched46010.bound

theorem first_zero_pauli :
    ∃ p : ℝ, p > 0.4601 ∧ p < 0.4992 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (2500000/5008013 : ℝ) (1/2), KitaevPauli.restored α :=
  covered.staged_4992

theorem uniform {α : ℝ} (h : α ∈ Icc 0 (0.4601 : ℝ)) : 1 / 10^55 < densityE α :=
  covered h

theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.4601 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  covered.pauli_limit (by norm_num) h g

/-- A sharper upper endpoint for the first zero. -/
theorem first_zero :
    ∃ p : ℝ, 0.4601 < p ∧ p < 0.4992 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p := by
  obtain ⟨p, lo, _, hp⟩ := covered.least
  exact ⟨p, lo, KitaevStrict.least_zero_lt_4992 hp, hp⟩

/-- The same first zero with the rational endpoint before rounding. -/
theorem first_zero_rational :
    ∃ p : ℝ, 0.4601 < p ∧ p ≤ 2500000/5008013 ∧ (2500000/5008013 : ℝ) < 0.4992 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p := by
  obtain ⟨p, lo, _, hp⟩ := first_zero
  exact ⟨p, lo, KitaevStrict.least_zero_le_staged_4992 hp, by norm_num, hp⟩

/-- Combined bounds on the first zero, energy and excitation gap. -/
theorem paper : Bounds 0.4601 := combine covered

end Theory.KitaevSpin46010

#audit_theorem Theory.KitaevSpin46010.covered
#audit_theorem Theory.KitaevSpin46010.uniform
#audit_theorem Theory.KitaevSpin46010.pauli
#audit_theorem Theory.KitaevSpin46010.first_zero_pauli
#audit_theorem Theory.KitaevSpin46010.first_zero
#audit_theorem Theory.KitaevSpin46010.first_zero_rational
#audit_theorem Theory.KitaevSpin46010.paper
