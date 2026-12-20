import Kitaev.SpinBase

/-! Bounds from the spin certificates through nine sites. -/

set_option autoImplicit false
namespace Theory.KitaevSpin
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open scoped Topology

theorem density_positive {α : ℝ} (h : α ∈ Icc 0 (0.4584 : ℝ)) : 0 < densityE α :=
  start.positive h

theorem positive {α : ℝ} (ha : α ∈ Icc 0 (0.4584 : ℝ))
    {E : ℕ → ℝ} (h : ∀ n, ground (n+3) α (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 0 < e :=
  by
    obtain ⟨e, he, hp⟩ := start.limit (by norm_num) ha h
    exact ⟨e, he, lt_trans (by norm_num) hp⟩

theorem first_zero_strict :
    ∃ a : ℝ, 0.4584 < a ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α :=
  start.strict

/-- The first zero of the Pauli Hamiltonian is strictly inside the given interval. -/
theorem first_zero_pauli :
    ∃ p : ℝ, p > 0.4584 ∧ p < 1/2 - KitaevStrict.epsilonWidth ∧
      IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ KitaevPauli.restored α} p ∧
      ∀ α ∈ Icc (KitaevStrict.pathLeft : ℝ) (1/2), KitaevPauli.restored α :=
  start.pauli

theorem first_zero_target :
    ∃ a : ℝ, 0.4584 < a ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (α < a → 0 < e) ∧ (α = a ∨ 1/2 - KitaevStrict.epsilonWidth ≤ α → e = 0) :=
  start.target

theorem first_zero_spin :
    ∃ a : ℝ, 0.4584 < a ∧ a ≤ KitaevStrict.pathLeft ∧ a < 1/2 - KitaevStrict.epsilonWidth ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, KitaevPauli.spinGround (n+1) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (∀ n : ℕ, |E n / ((n+3 : ℕ) : ℝ) - e| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ)) ∧
          (α < a → 0 < e) ∧ (α = a ∨ KitaevStrict.pathLeft ≤ α → e = 0) :=
  start.spin

theorem critical_strict (a : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (a ≤ α → e = 0)) :
    0.4584 < a ∧ a < 1/2 - KitaevStrict.epsilonWidth :=
  start.critical (by constructor <;> norm_num) a h

end Theory.KitaevSpin
