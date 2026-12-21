import Kitaev.SpinInterval
import Kitaev.SpinTests
import Kitaev.Four
import Kitaev.Spin
import Kitaev.Upper.Result

/-!
# The small spin certificates and the first zero

Each local test proves the same inequality on a closed interval.
The conclusions about the first zero use only the resulting lower
bound from zero to c and an interval of zero density near 1/2.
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

theorem pauli_path (α : ℝ) (ha : α ∈ Icc KitaevStrict.pathLeft (1/2 : ℝ)) :
    densityE α = 0 ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N →
      ∀ E : ℝ, KitaevPauli.sumGround N α E → 0 ≤ E ∧ E ≤ (1/2 : ℝ)^49 / (N : ℝ)^2 := by
  refine ⟨KitaevStrict.path_zero ha, ?_⟩
  intro N _ hN E g
  have b := KitaevStrict.path_rate hN ha ((KitaevPauli.sumGround_iff (by omega) _ _).mp g)
  exact ⟨b.1, (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le b.2)⟩

namespace DensityBound
variable {c : ℝ}

/-- Uniqueness of the ring energies transfers a certificate to any ground sequence. -/
theorem limit (hc : DensityBound 0 c) (hu : c ≤ 1/2) {α : ℝ} (ha : α ∈ Icc 0 c)
    {E : ℕ → ℝ} (h : ∀ n, ground (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1 / 10^55 < e :=
  ⟨densityE α, ground_limit ⟨ha.1, ha.2.trans hu⟩ h, hc ha⟩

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

/-- Take the least point of the closed zero set. The known zero at `pathLeft`
gives its upper bound. Monotonicity is unnecessary. -/
theorem least (hc : DensityBound 0 c) :
    ∃ p : ℝ, p > c ∧ p ≤ KitaevStrict.pathLeft ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p := by
  obtain ⟨p, hp, _⟩ := least_zero
  exact ⟨p, hc.zero_gt hp.1.1.1 hp.1.2, KitaevStrict.least_zero_le hp, hp⟩

theorem first (hc : DensityBound 0 c) :
    ∃ p : ℝ, c < p ∧ p ≤ KitaevStrict.pathLeft ∧ densityE p = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < p → 0 < densityE α := by
  obtain ⟨p, hp, pos⟩ := least_zero
  exact ⟨p, hc.zero_gt hp.1.1.1 hp.1.2, KitaevStrict.least_zero_le hp, hp.1.2, pos⟩

theorem strict (hc : DensityBound 0 c) :
    ∃ a : ℝ, c < a ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a, h, u, z, p⟩ := hc.first
  exact ⟨a, h, u.trans_lt KitaevStrict.path_lt_upper, z, p⟩

theorem target (hc : DensityBound 0 c) :
    ∃ a : ℝ, c < a ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (α < a → 0 < e) ∧ (α = a ∨ 1/2 - KitaevStrict.epsilonWidth ≤ α → e = 0) := by
  obtain ⟨a, h, u, z, p⟩ := hc.strict
  refine ⟨a, h, u, fun α ha =>
    ⟨ringE α, densityE α, ring_ground α, ring_limit ha, p α ha.1, ?_⟩⟩
  rintro (rfl | l)
  · exact z
  · exact KitaevStrict.zero_interval ⟨l, ha.2⟩

/-- A spin-only statement, including a uniform finite-size error and the
full terminal interval on which the energy per site tends to zero. -/
theorem spin (hc : DensityBound 0 c) :
    ∃ a : ℝ, c < a ∧ a ≤ KitaevStrict.pathLeft ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, KitaevPauli.spinGround (n+1) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (∀ n : ℕ, |E n / ((n+3 : ℕ) : ℝ) - e| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ)) ∧
          (α < a → 0 < e) ∧ (α = a ∨ KitaevStrict.pathLeft ≤ α → e = 0) := by
  obtain ⟨a, h, u, z, p⟩ := hc.first
  refine ⟨a, h, u, u.trans_lt KitaevStrict.path_lt_upper, ?_⟩
  intro α ha
  have hg (n : ℕ) : KitaevPauli.spinGround (n+1) α (ringE α n) :=
    (KitaevPauli.spinGround_iff _ _ _).mpr (ring_ground α n)
  refine ⟨ringE α, densityE α, hg, ring_limit ha, fun n => KitaevPauli.spin_error ha n (hg n),
    p α ha.1, ?_⟩
  rintro (rfl | l)
  · exact z
  · exact KitaevStrict.path_zero ⟨l, ha.2⟩

theorem critical (hc : DensityBound 0 c) (hmem : c ∈ Icc 0 (1/2 : ℝ)) (a : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (a ≤ α → e = 0)) :
    c < a ∧ a < 1/2 - KitaevStrict.epsilonWidth := by
  obtain ⟨E, e, g, l, _, hz⟩ := h c hmem
  refine ⟨lt_of_not_ge fun ha => ?_, (KitaevStrict.critical_strict a h).2⟩
  exact (hc.positive ⟨hmem.1, le_rfl⟩).ne'
    ((tendsto_nhds_unique (ground_limit hmem g) l).trans (hz ha))

/-- The first zero for the explicit Pauli Hamiltonian. -/
theorem pauli (hc : DensityBound 0 c) :
    ∃ p : ℝ, p > c ∧ p < 1/2 - KitaevStrict.epsilonWidth ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc KitaevStrict.pathLeft (1/2 : ℝ), KitaevPauli.restored α := by
  obtain ⟨p, lo, hi, hp⟩ := hc.least
  refine ⟨p, lo, hi.trans_lt KitaevStrict.path_lt_upper, ?_, ?_⟩
  · exact ⟨⟨hp.1.1, (KitaevPauli.restored_iff hp.1.1).mpr hp.1.2⟩,
      fun _ ha => hp.2 ⟨ha.1, (KitaevPauli.restored_iff ha.1).mp ha.2⟩⟩
  · exact fun _ ha => (KitaevPauli.restored_iff (KitaevStrict.path_mem ha)).mpr
      (KitaevStrict.path_zero ha)

end DensityBound
end Theory.KitaevSpin
