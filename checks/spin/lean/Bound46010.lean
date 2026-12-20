import ProofAudit
import Paper
import Interval46010

/-! Supplementary calculation on 15 sites. -/

set_option autoImplicit false
namespace Theory.KitaevSpin46010
open Filter Set KitaevSpin KitaevPaper KitaevLimit
open scoped Topology

theorem covered : DensityBound 0 0.4601 :=
  toCertificateEndpoint.join Batched46010.bound

theorem first_zero_pauli :
    ∃ p : ℝ, p > 0.4601 ∧ p < 1/2 - ε ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (1/2 - ε/(1-ε) : ℝ) (1/2), KitaevPauli.restored α := by
  rw [← KitaevStrict.path_exact]
  exact covered.pauli

theorem uniform {α : ℝ} (h : α ∈ Icc 0 (0.4601 : ℝ)) : 1 / 10^55 < densityE α :=
  covered h

theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.4601 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  covered.limit (by norm_num) h fun n => (KitaevPauli.sumGround_iff (by omega) _ _).mp (g n)

end Theory.KitaevSpin46010

#audit_theorem Theory.KitaevSpin46010.covered
#audit_theorem Theory.KitaevSpin46010.uniform
#audit_theorem Theory.KitaevSpin46010.pauli
#audit_theorem Theory.KitaevSpin46010.first_zero_pauli
