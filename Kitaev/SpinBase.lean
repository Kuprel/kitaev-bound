import Kitaev.SpinInterval
import Kitaev.SpinTests
import Kitaev.Four
import Kitaev.Spin
import Kitaev.Six
import Kitaev.Seven

/-!
# The small spin certificates and the first zero

Each local test proves the same inequality on a closed interval. The
conclusions about the first zero use only the resulting lower bound from
zero to c.
-/

set_option autoImplicit false
namespace Theory.KitaevSpin
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open scoped Topology

theorem four : DensityBound 0 0.44 :=
  small (x := 0) (y := 0.44) (by decide) (by decide)
    KitaevFour.witness_ok KitaevFour.lo_data KitaevFour.lo_gram KitaevFour.hi_data KitaevFour.hi_gram
    (by norm_num) (by norm_num) (by norm_num)

theorem six : DensityBound 0.439 0.455 :=
  small (x := 0.439) (y := 0.455) (by decide) (by decide)
    KitaevSix.witness_ok KitaevSix.lo_data KitaevSix.lo_gram KitaevSix.hi_data KitaevSix.hi_gram
    (by norm_num) (by norm_num) (by norm_num)

theorem seven : DensityBound 0.455 0.457 :=
  small (x := 0.455) (y := 0.457) (by decide) (by decide)
    KitaevSeven.witness_ok KitaevSeven.lo_data KitaevSeven.lo_gram KitaevSeven.hi_data KitaevSeven.hi_gram
    (by norm_num) (by norm_num) (by norm_num)

theorem nine : DensityBound 0.457 0.4584 :=
  small (x := 0.457) (y := 0.4584) (by decide) (by decide)
    witness_ok lo_data lo_gram hi_data hi_gram
    (by norm_num) (by norm_num) (by norm_num)

theorem start : DensityBound 0 0.4584 :=
  ((four.join six).join seven).join nine

/-- Common conclusions of all certificate runs, including those beyond
the root build. Any choice of periodic minima has the same limit and error. -/
theorem pauli_estimates (α : ℝ) (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    (∃ E : ℕ → ℝ, ∀ n, KitaevPauli.sumGround (n+3) α (E n)) ∧
    ∀ E : ℕ → ℝ, (∀ n, KitaevPauli.sumGround (n+3) α (E n)) →
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (densityE α)) ∧
      ∀ n, |E n / ((n+3 : ℕ) : ℝ) - densityE α| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ) := by
  refine ⟨⟨ringE α, fun n => (KitaevPauli.sumGround_iff (by omega) _ _).mpr
    (ring_ground α n)⟩, ?_⟩
  intro E g
  have h (n : ℕ) := (KitaevPauli.sumGround_iff (by omega) _ _).mp (g n)
  exact ⟨ground_limit ha h, fun n =>
    KitaevPauli.spin_error ha n ((KitaevPauli.spinGround_iff _ _ _).mpr (h n))⟩

namespace DensityBound
variable {c : ℝ}

/-- The same quantitative conclusion for the explicit Pauli sum. -/
theorem pauli_limit (hc : DensityBound 0 c) (hu : c ≤ 1/2) {α : ℝ} (ha : α ∈ Icc 0 c)
    {E : ℕ → ℝ} (g : ∀ n, KitaevPauli.sumGround (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  ⟨densityE α, ((pauli_estimates α ⟨ha.1, ha.2.trans hu⟩).2 E g).1, hc ha⟩

/-- Positivity at the endpoint makes the lower inequality strict. -/
theorem zero_gt (hc : DensityBound 0 c) {p : ℝ} (hp : 0 ≤ p) (hz : densityE p = 0) : p > c :=
  lt_of_not_ge fun h => (hc.positive ⟨hp, h⟩).ne' hz

theorem pauli_zero_gt (hc : DensityBound 0 c) (hu : c ≤ 1/2) {p : ℝ}
    (hp : 0 ≤ p) (hz : KitaevPauli.restored p) : p > c := by
  refine lt_of_not_ge fun h => ?_
  exact (hc.positive ⟨hp, h⟩).ne' ((KitaevPauli.restored_iff ⟨hp, h.trans hu⟩).mp hz)

/-- The least zero of the energy density lies above every certified interval. -/
theorem least (hc : DensityBound 0 c) :
    ∃ p : ℝ, p > c ∧ IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p := by
  obtain ⟨p, hp, _⟩ := least_zero
  exact ⟨p, hc.zero_gt hp.1.1.1 hp.1.2, hp⟩

end DensityBound
end Theory.KitaevSpin
