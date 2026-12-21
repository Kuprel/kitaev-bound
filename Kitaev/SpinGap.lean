import Kitaev.CompactGap
import Kitaev.Upper.Excitation

/-!
# Restoration and the spectral gap in the Pauli formulation

Here both the definition of restoration and the statement about excited
states use the explicit periodic spin sum. The excitation energy is
measured from the finite ring minimum, including at the path endpoints.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Set ManyBitPauli KitaevLimit

theorem restored_and_gapped {α : ℝ}
    (ha : α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2)) :
    restored α ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, sumGround N α E →
      (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + 0.051 < L := by
  constructor
  · rw [← KitaevStrict.path_numeric] at ha
    exact (restored_iff (KitaevStrict.path_mem ha)).mpr (KitaevStrict.path_zero ha)
  · intro N _ hN E hE
    have h : 2 < N := by omega
    rw [spinSum_eq h]
    exact (KitaevStrict.restored_and_gapped hN ha ((sumGround_iff h α E).mp hE)).2

/-- One positive lower bound works at every size and every coupling
of the formalized interval. The explicit 0.051 is for large rings. -/
theorem all_sizes_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2),
      ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ := by
  refine remove_cutoff isCompact_Icc ?_ (D := 0.051) (by norm_num) (k := 2^30) ?_
  · exact fun α h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩
  · intro α ha N _ hN E g L ne hv
    exact ((restored_and_gapped ha).2 N hN E g).2.2 L ne hv |>.le

end Theory.KitaevPauli
