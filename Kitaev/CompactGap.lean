import Kitaev.Endpoint

/-!
# Removing a finite size cutoff for existence of the gap

If A is a shifted Hamiltonian, A(A-t) has a larger kernel than A
whenever t is a nonzero eigenvalue. At t = 0 the two kernels agree.
Openness of a rank bound therefore gives a uniform separation on
any compact set where the ground multiplicity is constant.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets UnsolvedTargets.Kitaev Set
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem small_kernel :
    IsOpen {A : Mat ι | Module.finrank ℂ (LinearMap.ker A.toLin') ≤ 2} := by
  let e : Mat ι ≃ₗ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  have he := e.toLinearMap.continuous_of_finiteDimensional
  have ho := (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := ι → ℂ) (F := ι → ℂ)
    (Module.finrank ℂ (ι → ℂ) - 2)).preimage he
  convert ho using 1
  ext A
  change _ ≤ 2 ↔ (↑(Module.finrank ℂ (ι → ℂ) - 2) : Cardinal) ≤ Module.rank ℂ A.toLin'.range
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  have hz := A.toLin'.finrank_range_add_finrank_ker
  omega

private theorem extra_vector {A : Mat ι} {t : ℝ}
    (hv : Module.End.HasEigenvalue A.toLin' (t : ℂ)) (ht : t ≠ 0) :
    LinearMap.ker A.toLin' < LinearMap.ker ((A - (t : ℂ) • 1) * A).toLin' := by
  obtain ⟨v, h⟩ := hv.exists_hasEigenvector
  rw [toLin'_mul]
  refine lt_of_le_not_ge (LinearMap.ker_le_ker_comp ..) ?_
  intro hle
  have hz : v ∈ LinearMap.ker (((A - (t:ℂ) • 1).toLin').comp A.toLin') := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h.apply_eq_smul, map_smul,
      toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, ← toLin'_apply,
      h.apply_eq_smul, sub_self, smul_zero]
  have hw := LinearMap.mem_ker.mp (hle hz)
  rw [h.apply_eq_smul] at hw
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr ht) h.2) hw

private theorem isolated {s : Set ℝ} (hs : IsCompact s) (A : ℝ → Mat ι)
    (hc : Continuous A) (ha : ∀ a ∈ s, (A a).IsHermitian)
    (hk : ∀ a ∈ s, Module.finrank ℂ (LinearMap.ker (A a).toLin') = 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ t : ℝ, 0 < t →
      Module.End.HasEigenvalue (A a).toLin' (t : ℂ) → δ ≤ t := by
  let B (p : ℝ × ℝ) := (A p.1 - (p.2 : ℂ) • 1) * A p.1
  have hb : Continuous B := by unfold B; fun_prop
  have subset : s ×ˢ ({0} : Set ℝ) ⊆
      B ⁻¹' {M | Module.finrank ℂ (LinearMap.ker M.toLin') ≤ 2} := by
    rintro ⟨a,t⟩ ⟨h, rfl : t = 0⟩
    have e : LinearMap.ker (B (a,0)).toLin' = LinearMap.ker (A a).toLin' := by
      ext v
      simp only [LinearMap.mem_ker, B, Complex.ofReal_zero, zero_smul, sub_zero, toLin'_apply]
      simpa only [(ha a h).eq] using conjTranspose_mul_self_mulVec_eq_zero (A a) v
    change Module.finrank ℂ (LinearMap.ker (B (a,0)).toLin') ≤ 2
    rw [e, hk a h]
  obtain ⟨δ,hδ,hh⟩ := (hs.prod isCompact_singleton).exists_thickening_subset_open
    (small_kernel.preimage hb) subset
  refine ⟨δ,hδ,fun a h t ht hv => ?_⟩
  by_contra! hl
  have lo := Submodule.finrank_lt_finrank_of_lt (extra_vector hv ht.ne')
  rw [hk a h] at lo
  apply lo.not_ge
  apply hh (a := (a,t))
  apply Metric.mem_thickening_iff.mpr
  exact ⟨(a,0), ⟨h, rfl⟩, by simp [Prod.dist_eq, abs_of_pos ht, hl, hδ]⟩

theorem doublet_all {N : ℕ} [NeZero N] (hN : 2 < N) {α E : ℝ}
    (hα : α ∈ Ioc (0:ℝ) (1/2)) (hE : sumGround N α E) :
    Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 := by
  rcases hα.2.eq_or_lt with rfl | h
  · have z := ground_unique ((sumGround_iff hN _ _).mp hE) (ground_half (by omega))
    rw [z, Complex.ofReal_zero]
    exact (endpoint_doublet hN).2
  exact (finite_doublet hN ⟨hα.1,h⟩ hE).2

/-- Pointwise eigenvalue separation in the physical units. -/
def Separated (N : ℕ) [NeZero N] (α δ : ℝ) : Prop :=
  ∀ E : ℝ, sumGround N α E → ∀ L : ℝ, L ≠ E →
    Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) → E + δ ≤ L

theorem Separated.weaken {N : ℕ} [NeZero N] {α δ δ' : ℝ}
    (h : Separated N α δ) (e : δ' ≤ δ) : Separated N α δ' :=
  fun E g L ne he => (add_le_add_right e E).trans (h E g L ne he)

private theorem fixed_size {s : Set ℝ} (hs : IsCompact s) (hi : s ⊆ Ioc (0:ℝ) (1/2))
    (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, Separated (n+3) a δ := by
  let A (a : ℝ) := hamiltonian (n+3) a - (ringE a n : ℂ) • 1
  have hc : Continuous A := by
    have h : Continuous (fun a => charge (n+3) a) := by
      unfold charge
      apply continuous_finsetSum
      intro i _
      fun_prop
    have e := ring_continuous n
    unfold A hamiltonian
    fun_prop
  have hk (a : ℝ) (ha : a ∈ s) : Module.finrank ℂ (LinearMap.ker (A a).toLin') = 2 := by
    have eq : LinearMap.ker (A a).toLin' =
        Module.End.eigenspace (spinSum (n+3) a).toLin' (ringE a n : ℂ) := by
      ext v
      rw [LinearMap.mem_ker, toLin'_apply, spinSum_eq (by omega), Module.End.mem_eigenspace_iff,
        toLin'_apply]
      simp only [A, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    rw [eq]
    exact doublet_all (by omega) (hi ha) ((sumGround_iff (by omega) _ _).mpr (ring_ground a n))
  obtain ⟨δ, hδ, sep⟩ := isolated hs A hc (fun a _ => (ring_ground a n).1.isHermitian) hk
  refine ⟨δ,hδ,fun a ha E g L ne he => ?_⟩
  rw [sumGround_iff (by omega)] at g
  rw [spinSum_eq (by omega)] at he
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have h := (eigen_ge g.1 hv.2 hv.apply_eq_smul).lt_of_ne ne.symm
  apply (le_sub_iff_add_le').mp (sep a ha (L-E) (sub_pos.mpr h) ?_)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv.2⟩
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  have e := ground_unique g (ring_ground a n)
  unfold A
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← toLin'_apply, hv.apply_eq_smul,
      ← e, Complex.ofReal_sub, sub_smul]

open Filter Topology in
/-- The large-ring cutoff can be removed for existence of a uniform gap.
The numerical lower bound itself may shrink on the finitely many sizes. -/
theorem remove_cutoff {s : Set ℝ} (hs : IsCompact s) (hi : s ⊆ Ioc (0:ℝ) (1/2))
    {D : ℝ} (hd : 0 < D) {k : ℕ}
    (large : ∀ a ∈ s, ∀ (N : ℕ) [NeZero N], k ≤ N → Separated N a D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ (N : ℕ) [NeZero N], 2 < N → Separated N a δ := by
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n : Fin k, ∀ a ∈ s, Separated (n.val+3) a δ := by
    apply eventually_all.mpr
    intro n
    obtain ⟨r,hr,h⟩ := fixed_size hs hi n.val
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
      with δ hδ a ha using (h a ha).weaken hδ.le
  obtain ⟨δ,hδ,hl,h⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and small)).exists
  refine ⟨δ,hδ,fun a ha N inst hN => ?_⟩
  rcases le_or_gt k N with he | he
  · exact (large a ha N he).weaken hl.le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ N by omega)
  exact h ⟨n,by omega⟩ a ha

end
end Theory.KitaevPauli
