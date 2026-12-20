import Kitaev.Result
import Kitaev.Upper.Restoration

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The two-sided bound and the original U6 quantifiers -/

/-- The first zero exists, with no hypothesis on later phases. -/
theorem first_zero_strict :
    ∃ a : ℝ, 0.457 < a ∧ a ≤ 1/2 - 1/10^6 ∧ a < 1/2 ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a,h,_,z,p⟩ := Kitaev457.first_zero_gt_457
  have e : a ≤ upper := le_of_not_gt fun t =>
    (p upper upper_pos.le t).ne' (zero_interval ⟨le_rfl,upper_lt.le⟩)
  exact ⟨a,by norm_num at h ⊢; exact h,e.trans_eq upper_exact,
    lt_of_le_of_lt e upper_lt,z,p⟩

/-- Both strict endpoints in the original finite-ring language, with the final
implication limited to the first zero itself and the proved restoration interval. -/
theorem first_zero_target :
    ∃ a : ℝ, 0.457 < a ∧ a ≤ upper ∧ a < 1/2 ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (α < a → 0 < e) ∧ (α = a ∨ upper ≤ α → e = 0) := by
  obtain ⟨a,h,k,l,z,p⟩ := first_zero_strict
  refine ⟨a,h,k.trans_eq upper_exact.symm,l,fun α ha =>
    ⟨ringE α,densityE α,ring_ground α,ring_limit ha,p α ha.1,?_⟩⟩
  rintro (rfl | u)
  · exact z
  · exact zero_interval ⟨u,ha.2⟩

/-- Every critical point with U6's phase property satisfies the strict bounds. -/
theorem critical_strict (a : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (a ≤ α → e = 0)) :
    0.457 < a ∧ a ≤ upper ∧ a < 1/2 := by
  have k := (Kitaev457.critical_window a h).1
  have e : a ≤ upper := by
    obtain ⟨E,e,g,l,p,_⟩ := h upper ⟨upper_pos.le,upper_lt.le⟩
    have t := tendsto_nhds_unique l (restoration ⟨le_rfl,upper_lt.le⟩ g)
    exact le_of_not_gt (fun v => (p v).ne' t)
  exact ⟨by norm_num at k ⊢; exact k,e,lt_of_le_of_lt e upper_lt⟩


end
end Theory.KitaevStrict
