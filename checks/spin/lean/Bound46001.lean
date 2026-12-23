import ProofAudit
import Kitaev.SpinBase
import Interval45900
import Interval45950
import Interval45980
import Interval46001

/-!
# Positive energy density through fourteen sites

`DensityBound x y` says the density exceeds 10⁻⁵⁵ everywhere on [x, y].
Each interval has already been checked at both ends with the same witness.
The root library covers [0, 0.4584]. The next four intervals use blocks of
eleven, twelve, thirteen and fourteen sites.
-/

set_option autoImplicit false
namespace Theory.KitaevSpin46001
open Filter Set KitaevSpin
open scoped Topology

theorem covered : DensityBound 0 0.46001 :=
  start.join Batched45900.bound
    |>.join Batched45950.bound
    |>.join Batched45980.bound
    |>.join Batched46001.bound

/-- The same bound for any sequence of ground energies of the Pauli Hamiltonian. -/
theorem pauli {α : ℝ} (h : α ∈ Icc 0 (0.46001 : ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  covered.pauli_limit (by norm_num) h g

/-- Every nonnegative zero lies strictly beyond the closed interval. -/
theorem zero_gt {p : ℝ} (hp : 0 ≤ p) (hz : KitaevPauli.restored p) : p > 0.46001 :=
  covered.pauli_zero_gt (by norm_num) hp hz

end Theory.KitaevSpin46001

#audit_theorem Theory.KitaevSpin46001.covered
#audit_theorem Theory.KitaevSpin46001.pauli
#audit_theorem Theory.KitaevSpin46001.zero_gt
