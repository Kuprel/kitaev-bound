import Kitaev.Half.Normalization
import Kitaev.GroundSpace
import Kitaev.CompactGap

/-! The gap at the solvable point `α = 1/2`, straight from the two product states there. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Ring
open Matrix KitaevPauli KitaevStrict KitaevStrict.JW KitaevBound KitaevLimit UnsolvedTargets.Kitaev
    ManyBitPauli
open scoped ComplexOrder MatrixOrder

/-- On more than 512 sites every excitation at `α = 1/2` costs at least `1/60`. -/
theorem half_doublet {N : ℕ} [NeZero N] (hN : 512 < N) :
    GroundDoublet (hamiltonian N (1/2)) (P N) 0 (1/60) := by
  have e : hamiltonian N (1/2) = H N 0 := by
    rw [ham_rescale (by omega) 0 (1/2) (by norm_num)]; norm_num
  rw [e]
  exact ⟨proj (by omega), by rw [P, trace_add, tr_q, tr_p]; norm_num,
      by rw [annihilate (by omega), zero_smul], by rw [zero_smul, sub_zero]; exact reference hN⟩

/-- One gap for all rings at `α = 1/2`. -/
theorem gap_half : ∃ g : ℝ, 0 < g ∧ ∀ (N : ℕ) [NeZero N], 2 < N → Separated N (1/2) g := by
  obtain ⟨g, g0, h⟩ := remove_cutoff (s := {(1/2:ℝ)}) isCompact_singleton
      (by rintro _ rfl; constructor <;> norm_num) (D := 1/60) (by norm_num) (k := 513) (by
    rintro _ rfl N _ hN E hE L ne ev
    obtain rfl := ground_unique ((sumGround_iff (by omega) _ _).mp hE) (ground_half (by omega))
    rw [spinSum_eq (by omega)] at ev
    exact (half_doublet (by omega)).eigenvalue_gap ne ev)
  exact ⟨g, g0, fun N _ hN => h _ rfl N hN⟩

end Theory.KitaevGap.Ring
