import Kitaev.Stages.Milestones
import Kitaev.SpinBase

/-!
# The first zero and the restored interval

The first zero need not be a threshold for an interval. A single zero
strictly below the claimed upper bound suffices. Here we also prove zero
density and a gap on a closed interval reaching the solvable point.
-/

open Set UnsolvedTargets.Kitaev
set_option autoImplicit false

namespace Theory.KitaevStrict
open KitaevLimit

variable {p α : ℝ}

theorem least_zero_le_staged
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    p ≤ 10000000/20030167 :=
  span_499247.least h

theorem least_zero_lt_499247
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) : p < 0.499247 :=
  (least_zero_le_staged h).trans_lt (by norm_num)

theorem least_zero_lt_49925
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) : p < 0.49925 :=
  (least_zero_lt_499247 h).trans (by norm_num)

theorem zero_from_499247 (ha : α ∈ Icc (0.499247 : ℝ) (1/2)) : densityE α = 0 :=
  span_499247.zero ⟨(by norm_num : (10000000/20030167 : ℝ) ≤ 0.499247).trans ha.1, ha.2⟩

theorem zero_from_49925 (ha : α ∈ Icc (0.49925 : ℝ) (1/2)) : densityE α = 0 :=
  zero_from_499247 ⟨(by norm_num : (0.499247 : ℝ) ≤ 0.49925).trans ha.1, ha.2⟩

/-- The original width convention with ε = 3/4000. Its left endpoint
is slightly lower than 0.49925, so the longer certificate is used here. -/
theorem staged_width :
    let ε : ℝ := 3/4000
    1/2 - ε = 0.49925 ∧
    (∀ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p → p < 1/2 - ε) ∧
    ∀ α ∈ Icc (1/2 - ε/(1-ε)) (1/2), densityE α = 0 := by
  dsimp only
  have h : (1/2 : ℝ) - 3/4000 = 0.49925 := by norm_num
  refine ⟨h, fun _ hp => (least_zero_lt_49925 hp).trans_eq h.symm, ?_⟩
  intro a ha
  exact zero_from_499247 ⟨le_trans (by norm_num) ha.1, ha.2⟩

theorem least_zero_le_staged_4992
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    p ≤ 2500000/5008013 :=
  span_4992.least h

theorem least_zero_lt_4992
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) : p < 0.4992 :=
  (span_4992.least h).trans_lt (by norm_num)

theorem zero_from_4992 (ha : α ∈ Icc (0.4992 : ℝ) (1/2)) : densityE α = 0 :=
  span_4992.zero ⟨(by norm_num : (2500000/5008013 : ℝ) ≤ 0.4992).trans ha.1, ha.2⟩

/-- The width here uses the decimal endpoint directly. -/
theorem staged_width_4992 :
    let ε : ℝ := 1/1250
    1/2 - ε = 0.4992 ∧
    (∀ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p → p < 1/2 - ε) ∧
    ∀ α ∈ Icc (1/2 - ε) (1/2), densityE α = 0 := by
  dsimp only
  rw [show (1/2:ℝ) - 1/1250 = 0.4992 by norm_num]
  exact ⟨rfl, fun _ h => least_zero_lt_4992 h, fun _ h => zero_from_4992 h⟩

end Theory.KitaevStrict

namespace Theory.KitaevPauli

theorem restored_and_gapped_49925 {α : ℝ}
    (ha : α ∈ Icc (0.49925 : ℝ) (1/2)) :
    restored α ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, sumGround N α E →
      (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + 0.00628 < L :=
  (KitaevStrict.span_49925.lower_gap (e:=0.00628) (by norm_num) (by norm_num)).pauli
    ⟨(by norm_num : (10000000/20030047:ℝ) ≤ 0.49925).trans ha.1,ha.2⟩

theorem restored_and_gapped_499247 {α : ℝ}
    (ha : α ∈ Icc (0.499247 : ℝ) (1/2)) :
    restored α ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, sumGround N α E →
      (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + 0.00501 < L :=
  (KitaevStrict.span_499247.lower_gap (e:=0.00501) (by norm_num) (by norm_num)).pauli
    ⟨(by norm_num : (10000000/20030167:ℝ) ≤ 0.499247).trans ha.1,ha.2⟩

theorem all_sizes_gap_499247 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (10000000/20030167 : ℝ) (1/2),
      ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ :=
  KitaevStrict.span_499247.all_sizes

theorem restored_and_gapped_4992 {α : ℝ}
    (ha : α ∈ Icc (0.4992 : ℝ) (1/2)) :
    restored α ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, sumGround N α E →
      (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + 0.00656 < L :=
  KitaevStrict.span_4992.pauli ⟨(by norm_num : (2500000/5008013:ℝ) ≤ 0.4992).trans ha.1,ha.2⟩

theorem all_sizes_gap_4992 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (2500000/5008013 : ℝ) (1/2),
      ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ :=
  KitaevStrict.span_4992.all_sizes

end Theory.KitaevPauli

namespace Theory.KitaevSpin
open KitaevStrict KitaevLimit

/-- Join any verified lower interval with the staged upper bound. -/
theorem DensityBound.staged {c : ℝ} (hc : DensityBound 0 c) :
    ∃ p : ℝ, c < p ∧ p < 0.499247 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (10000000/20030167 : ℝ) (1/2), KitaevPauli.restored α := by
  obtain ⟨p, lo, _, hp⟩ := hc.least
  refine ⟨p, lo, least_zero_lt_499247 hp, ?_, fun _ h => (span_499247.pauli h).1⟩
  exact ⟨⟨hp.1.1, (KitaevPauli.restored_iff hp.1.1).mpr hp.1.2⟩,
    fun _ h => hp.2 ⟨h.1, (KitaevPauli.restored_iff h.1).mp h.2⟩⟩

theorem first_zero_staged :
    ∃ p : ℝ, 0.4584 < p ∧ p < 0.499247 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (10000000/20030167 : ℝ) (1/2), KitaevPauli.restored α :=
  start.staged

/-- Join any verified lower interval with the staged_4992 upper bound. -/
theorem DensityBound.staged_4992 {c : ℝ} (hc : DensityBound 0 c) :
    ∃ p : ℝ, c < p ∧ p < 0.4992 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (2500000/5008013 : ℝ) (1/2), KitaevPauli.restored α := by
  obtain ⟨p, lo, _, hp⟩ := hc.least
  refine ⟨p, lo, least_zero_lt_4992 hp, ?_, fun _ h => (span_4992.pauli h).1⟩
  exact ⟨⟨hp.1.1, (KitaevPauli.restored_iff hp.1.1).mpr hp.1.2⟩,
    fun _ h => hp.2 ⟨h.1, (KitaevPauli.restored_iff h.1).mp h.2⟩⟩

theorem first_zero_staged_4992 :
    ∃ p : ℝ, 0.4584 < p ∧ p < 0.4992 ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (2500000/5008013 : ℝ) (1/2), KitaevPauli.restored α :=
  start.staged_4992

end Theory.KitaevSpin
