import Kitaev.Limit

/-!
# Reading the excitation gap from an operator inequality

A rank-two orthogonal projection on which the Hamiltonian equals E,
together with a lower bound on its complement, identifies the entire
ground eigenspace and bounds every other eigenvalue. This part uses
only finite-dimensional linear algebra.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict
open Matrix UnsolvedTargets KitaevBound
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Data for a ground doublet separated by at least `δ`. The condition
`0 < δ` is needed to exclude further ground eigenvectors. -/
structure GroundDoublet (H D : Mat ι) (E δ : ℝ) : Prop where
  proj : IsStarProjection D
  trace : D.trace = 2
  energy : H * D = E • D
  gap : δ • (1 - D) ≤ H - E • (1 : Mat ι)

namespace GroundDoublet
variable {H D : Mat ι} {E δ L : ℝ}

theorem nonzero (h : GroundDoublet H D E δ) : D ≠ 0 := by
  intro hz
  have ht := h.trace
  rw [hz, trace_zero] at ht
  norm_num at ht

/-- Shifting just the entire ground space up by δ gives a lower bound on
the whole matrix, while leaving vectors in the complementary space fixed. -/
theorem orthogonal_lower (gap : δ • (1-D) ≤ H - E • (1 : Mat ι))
    {ψ : ι → ℂ} (ne : ψ ≠ 0)
    (eigen : H *ᵥ ψ = (L : ℂ) • ψ) (orth : D *ᵥ ψ = 0) : E + δ ≤ L := by
  apply eigen_ge (H := H + δ • D) _ ne
  · rw [add_mulVec, eigen, smul_mulVec, orth, smul_zero, add_zero]
  · rw [Complex.coe_smul, ← nonneg_iff_posSemidef]
    convert sub_nonneg.mpr gap using 1
    module

theorem selfAdjoint (h : GroundDoublet H D E δ) : IsSelfAdjoint H := by
  have hi : IsSelfAdjoint (1 : Mat ι) := star_one _
  have u := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h.gap)
  have v := h.proj.one_sub.isSelfAdjoint
  simpa using (u.add (IsSelfAdjoint.smul (.all δ) v)).add (IsSelfAdjoint.smul (.all E) hi)

theorem excited (h : GroundDoublet H D E δ) (hne : L ≠ E)
    {ψ : ι → ℂ} (ne : ψ ≠ 0) (eigen : H *ᵥ ψ = (L : ℂ) • ψ) :
    E + δ ≤ L := by
  have hs := h.selfAdjoint
  have right := congrArg star h.energy
  rw [star_mul, star_smul, h.proj.isSelfAdjoint.star_eq, hs.star_eq, star_trivial] at right
  apply orthogonal_lower h.gap ne eigen
  have k := congrArg (fun M : Mat ι => M *ᵥ ψ) right
  rw [← mulVec_mulVec, eigen, mulVec_smul, smul_mulVec, Complex.coe_smul] at k
  exact (smul_eq_zero.mp (show (L - E) • (D *ᵥ ψ) = 0 by rw [sub_smul, k, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

theorem projection_range (p : IsStarProjection D) (energy : H * D = E • D)
    (gap : δ • (1-D) ≤ H - E • (1 : Mat ι)) (hδ : 0 < δ) :
    LinearMap.range D.toLin' = Module.End.eigenspace H.toLin' (E : ℂ) := by
  ext ψ
  rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, toLin'_apply]
  constructor
  · rintro ⟨φ, rfl⟩
    rw [toLin'_apply, mulVec_mulVec, energy, smul_mulVec, Complex.coe_smul]
  · intro hv
    refine ⟨ψ, ?_⟩
    rw [toLin'_apply]
    by_contra ne
    have lo := orthogonal_lower (L := E) gap (sub_ne_zero.mpr ne)
      (by rw [mulVec_sub, mulVec_mulVec, energy, smul_mulVec, hv]
          simp only [Complex.coe_smul, smul_sub])
      (by rw [mulVec_sub, mulVec_mulVec, p.isIdempotentElem.eq, sub_self])
    exact (lt_add_of_pos_right E hδ).not_ge lo

theorem projection_trace (p : IsStarProjection D) (energy : H * D = E • D)
    (gap : δ • (1-D) ≤ H - E • (1 : Mat ι)) (hδ : 0 < δ) :
    D.trace = (Module.finrank ℂ (Module.End.eigenspace H.toLin' (E : ℂ)) : ℂ) := by
  have idem : IsIdempotentElem D.toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, p.isIdempotentElem.eq]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ idem).trace
  rw [trace_toLin'_eq, projection_range p energy gap hδ] at ht
  exact ht

theorem dimension (h : GroundDoublet H D E δ) (hδ : 0 < δ) :
    Module.finrank ℂ (Module.End.eigenspace H.toLin' (E : ℂ)) = 2 := by
  have eq := (projection_trace h.proj h.energy h.gap hδ).symm.trans h.trace
  exact_mod_cast eq

/-- An eigenvalue distinct from the common ground energy exceeds it by at least δ. -/
theorem eigenvalue_gap (h : GroundDoublet H D E δ) (hne : L ≠ E)
    (hL : Module.End.HasEigenvalue H.toLin' (L : ℂ)) : E + δ ≤ L := by
  obtain ⟨ψ, hψ⟩ := hL.exists_hasEigenvector
  exact h.excited hne hψ.2 hψ.apply_eq_smul

/-- Conversely, an eigenvalue separation gives the corresponding
inequality on the orthogonal complement. -/
theorem of_eigenvalues (h : H.IsHermitian) (hδ : 0 < δ)
    (dim : Module.finrank ℂ (Module.End.eigenspace H.toLin' (E : ℂ)) = 2)
    (sep : ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue H.toLin' (L : ℂ) → E + δ ≤ L) :
    ∃ D, GroundDoublet H D E δ := by
  let φ := Unitary.conjStarAlgAut ℂ (Mat ι) h.eigenvectorUnitary
  let a := h.eigenvalues
  let z (i : ι) : ℂ := a i
  let d (i : ι) : ℂ := if a i = E then 1 else 0
  have e : H = φ (diagonal z) := h.spectral_theorem
  have p : IsStarProjection (diagonal d) := by
    constructor
    · rw [IsIdempotentElem, diagonal_mul_diagonal]
      congr 1
      funext i
      simp [d]
    · rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
      congr 1
      funext i
      simp [d]
  have en : H * φ (diagonal d) = E • φ (diagonal d) := by
    rw [e, ← map_mul, diagonal_mul_diagonal, ← Complex.coe_smul, ← map_smul, ← diagonal_smul]
    congr 2
    funext i
    by_cases t : a i = E <;> simp [d, z, t]
  have g : δ • (1 - φ (diagonal d)) ≤ H - E • (1 : Mat ι) := by
    have l : δ • (1 - diagonal d) ≤ diagonal z - E • (1 : Mat ι) := by
      rw [← sub_nonneg, nonneg_iff_posSemidef, ← diagonal_one, diagonal_sub,
          ← diagonal_smul, ← diagonal_smul, diagonal_sub, diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      by_cases t : a i = E
      · simp [z, d, t]
      have v : Module.End.HasEigenvalue H.toLin' (a i : ℂ) := by
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := (h.eigenvectorBasis i).ofLp)
          ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
        · rw [toLin'_apply, Complex.coe_smul]
          exact h.mulVec_eigenvectorBasis i
        exact (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
      have lt := sep _ t v
      simp [z, d, t, Complex.real_smul]
      simp [Complex.le_def]
      linarith
    have m : φ (δ • (1 - diagonal d)) ≤ φ (diagonal z - E • (1 : Mat ι)) :=
      star_right_conjugate_le_conjugate l _
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_sub, map_one, map_sub,
        map_smul, map_one, Complex.coe_smul, Complex.coe_smul, ← e] at m
    exact m
  refine ⟨_, p.map φ, ?_, en, g⟩
  rw [projection_trace (p.map φ) en g hδ, dim]
  norm_num

end GroundDoublet
end Theory.KitaevStrict
