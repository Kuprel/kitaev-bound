import Kitaev.Cone.Wave
import Kitaev.GroundSpace

/-!
# Gaussian averages of the time evolution

An average over a Gaussian time suppresses every transition between
the ground space and the states above the gap. This is a finite
calculation in an eigenbasis of the Hamiltonian.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict
open Matrix MeasureTheory ProbabilityTheory UnsolvedTargets KitaevBound
open scoped NNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

section Linear
variable {A : Type*} [CStarAlgebra A]

def involL : A →L[ℝ] A where
  toFun := star
  map_add' := star_add
  map_smul' _ _ := by simp
  cont := continuous_star

def autoL (φ : A ≃⋆ₐ[ℂ] A) : A →L[ℝ] A where
  toFun := φ
  map_add' := map_add φ
  map_smul' c x := by rw [← Complex.coe_smul,map_smul,Complex.coe_smul];rfl
  cont := (StarAlgEquiv.isometry φ).continuous

end Linear

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H D x : Mat ι} {E δ : ℝ}

/-- The evolved observable, averaged over a centered Gaussian time with variance `v`. -/
def average (H : Mat ι) (v : ℝ≥0) (x : Mat ι) : Mat ι :=
  ∫ t, evolve H t x ∂gaussianReal 0 v

theorem average_int (h : IsSelfAdjoint H) (v : ℝ≥0) (x : Mat ι) :
    Integrable (fun t => evolve H t x) (gaussianReal 0 v) :=
  .of_bound (evolve_cont continuous_const continuous_id x).aestronglyMeasurable ‖x‖
    (ae_of_all _ fun t => (evolve_norm h x t).le)

theorem average_star (h : IsSelfAdjoint H) (hx : IsSelfAdjoint x) (v : ℝ≥0) :
    star (average H v x) = average H v x := by
  have e := (involL (A := Mat ι)).integral_comp_comm (average_int h v x)
  exact e.symm.trans (integral_congr_ae (ae_of_all _ fun t => (evolve_sa hx H t).star_eq))

theorem wave_diagonal (a : ι → ℝ) (t : ℝ) :
    wave (diagonal fun i => (a i : ℂ)) t =
      diagonal fun i => Complex.exp ((t * a i : ℝ) * Complex.I) := by
  rw [wave, ← diagonal_smul, ← diagonal_smul, exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp
  ring

theorem evolve_entry (a : ι → ℝ) (t : ℝ) (x : Mat ι) (i j : ι) :
    evolve (diagonal fun i => (a i : ℂ)) t x i j =
      Complex.exp ((t * (a i - a j) : ℝ) * Complex.I) * x i j := by
  rw [evolve, adj, star_star, wave_diagonal, star_eq_conjTranspose, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  simp
  ring

theorem average_entry (a : ι → ℝ) (v : ℝ≥0) (x : Mat ι) (i j : ι) :
    average (diagonal fun i => (a i : ℂ)) v x i j =
      Real.exp (-(v * (a i - a j)^2 / 2)) * x i j := by
  have h : IsSelfAdjoint (diagonal fun i => (a i : ℂ)) := by
    rw [isSelfAdjoint_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  let L : Mat ι →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have e := L.integral_comp_comm (average_int h v x)
  change ∫ t, evolve _ t x i j ∂_ = average _ v x i j at e
  rw [← e]
  simp_rw [evolve_entry]
  rw [integral_mul_const]
  congr 1
  have c := charFun_gaussianReal (μ := 0) (v := v) (a i - a j)
  rw [charFun_apply_real] at c
  simp only [Complex.ofReal_mul, mul_comm ((_ : ℝ) : ℂ) ((a i - a j : ℝ) : ℂ)] at c ⊢
  rw [c]
  push_cast
  congr 1
  ring

/-! ### In the eigenbasis of the Hamiltonian -/

theorem average_map (φ : Mat ι ≃⋆ₐ[ℂ] Mat ι) (h : IsSelfAdjoint H) (v : ℝ≥0) (x : Mat ι) :
    φ (average H v x) = average (φ H) v (φ x) := by
  have e := (autoL φ).integral_comp_comm (average_int h v x)
  refine e.symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
  exact evolve_map φ H x t

namespace GroundDoublet

/-- Columns made of ground vectors lie in the range of the ground projection. -/
theorem absorb (h : GroundDoublet H D E δ) (hδ : 0 < δ) {M : Mat ι} (hm : H * M = E • M) :
    D * M = M := by
  ext i j
  have r : M.col j ∈ LinearMap.range D.toLin' := by
    rw [projection_range h.proj h.energy h.gap hδ, Module.End.mem_eigenspace_iff, toLin'_apply]
    exact congrArg (fun X : Mat ι => X.col j) hm
  obtain ⟨φ, e⟩ := r
  have g : D *ᵥ M.col j = M.col j := by
    rw [← e, toLin'_apply, mulVec_mulVec, h.proj.isIdempotentElem.eq]
  exact congrFun g i

/-- An eigenbasis in which the ground projection is diagonal, too. -/
theorem basis (h : GroundDoublet H D E δ) (hδ : 0 < δ) :
    ∃ (φ : Mat ι ≃⋆ₐ[ℂ] Mat ι) (a : ι → ℝ), H = φ (diagonal fun i => (a i : ℂ)) ∧
      D = φ (diagonal fun i => if a i = E then 1 else 0) ∧ ∀ i, a i ≠ E → E + δ ≤ a i := by
  have hs := h.selfAdjoint
  have hh : H.IsHermitian := hs
  let φ := Unitary.conjStarAlgAut ℂ (Mat ι) hh.eigenvectorUnitary
  let a := hh.eigenvalues
  let d (i : ι) : ℂ := if a i = E then 1 else 0
  have e : H = φ (diagonal fun i => (a i : ℂ)) := hh.spectral_theorem
  let F := φ.symm D
  have en : diagonal (fun i => (a i : ℂ)) * F = E • F := by
    have t := congrArg φ.symm h.energy
    rw [map_mul, e, StarAlgEquiv.symm_apply_apply, ← Complex.coe_smul, map_smul, Complex.coe_smul] at t
    exact t
  have fs : star F = F := by
    rw [← map_star, h.proj.isSelfAdjoint.star_eq]
  have zero {i j : ι} (n : a i ≠ E) : F i j = 0 := by
    have t := congrFun (congrFun en i) j
    rw [diagonal_mul, Matrix.smul_apply, Complex.real_smul] at t
    exact (mul_eq_mul_right_iff.mp t).resolve_left (by exact_mod_cast n)
  have zero' {i j : ι} (n : a j ≠ E) : F i j = 0 := by
    rw [← fs, star_apply, zero n, star_zero]
  refine ⟨φ, a, e, ?_, fun j t => ?_⟩
  · have t : D * φ (diagonal d) = φ (diagonal d) := by
      apply h.absorb hδ
      rw [e, ← map_mul, diagonal_mul_diagonal, ← Complex.coe_smul, ← map_smul, ← diagonal_smul]
      congr 2
      funext i
      by_cases t : a i = E <;> simp [d, t]
    rw [← t]
    conv_lhs => rw [show D = φ F from (StarAlgEquiv.apply_symm_apply ..).symm]
    rw [show D = φ F from (StarAlgEquiv.apply_symm_apply ..).symm, ← map_mul]
    congr 1
    ext i j
    rw [mul_diagonal]
    by_cases t : a j = E
    · simp [d, t]
    · simp [d, t, zero' t]
  · exact h.excited t ((WithLp.ofLp_eq_zero 2).ne.2 (hh.eigenvectorBasis.orthonormal.ne_zero j))
      (by rw [Complex.coe_smul]; exact hh.mulVec_eigenvectorBasis j)

/-- Every matrix element between the ground space and the rest is damped by the gap,
and nothing happens inside the ground space. -/
theorem average_corners (h : GroundDoublet H D E δ) (hδ : 0 < δ) (v : ℝ≥0) (x : Mat ι) :
    ‖D * average H v x * (1 - D)‖ ≤ ‖x‖ * Real.exp (-(v * δ^2 / 2)) ∧
      D * average H v x * D = D * x * D := by
  obtain ⟨φ, a, e, hD, gap⟩ := h.basis hδ
  let d (i : ι) : ℂ := if a i = E then 1 else 0
  change D = φ (diagonal d) at hD
  let y := φ.symm x
  let g (j : ι) : ℂ := if a j = E then 0 else Real.exp (-(v * (E - a j)^2 / 2))
  have hx : x = φ y := (StarAlgEquiv.apply_symm_apply ..).symm
  have sa : IsSelfAdjoint (diagonal fun i => (a i : ℂ)) := by
    have := congrArg φ.symm e
    rw [StarAlgEquiv.symm_apply_apply] at this
    rw [← this, isSelfAdjoint_iff, ← map_star, h.selfAdjoint.star_eq]
  have av : average H v x = φ (average (diagonal fun i => (a i : ℂ)) v y) := by
    rw [average_map φ sa, ← e, ← hx]
  constructor
  · have main : D * average H v x * (1 - D) = φ (diagonal d * y * diagonal g) := by
      have k : (1 : Mat ι) - φ (diagonal d) = φ (1 - diagonal d) := by rw [map_sub, map_one]
      rw [av, hD, k, ← map_mul, ← map_mul]
      congr 1
      ext i j
      rw [← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul,
        average_entry]
      by_cases s : a i = E <;> by_cases t : a j = E <;> simp [d, g, s, t]
      ring
    have iso (M : Mat ι) : ‖φ M‖ = ‖M‖ :=
      (StarAlgEquiv.isometry φ).norm_map_of_map_zero (map_zero φ) M
    have ny : ‖y‖ = ‖x‖ := by rw [← iso, StarAlgEquiv.apply_symm_apply]
    have nd : ‖diagonal d‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases t : a i = E <;> simp [d, t]
    have ng : ‖diagonal g‖ ≤ Real.exp (-(v * δ^2 / 2)) := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
      intro j
      by_cases t : a j = E
      · simp [g, t, Real.exp_nonneg]
      simp only [g, t, if_false, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left
        (show δ^2 ≤ (E - a j)^2 by nlinarith [gap j t]) v.coe_nonneg
      linarith
    rw [main, iso, ← ny]
    exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) nd)) ng (norm_nonneg _) (norm_nonneg _))
  · rw [av, hD]
    conv_rhs => rw [hx]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    ext i j
    rw [mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul, average_entry]
    by_cases s : a i = E <;> by_cases t : a j = E <;> simp [d, s, t]

/-- If two observables nearly anticommute at all short times, their product has
a small expectation in the ground space. -/
theorem two_point (h : GroundDoublet H D E δ) (hδ : 0 < δ) {x y : Mat ι} {c : ℝ}
    (hx : IsSelfAdjoint x) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1)
    (xy : D * x * D * (D * y * D) = c • D) (yx : D * y * D * (D * x * D) = c • D)
    (v : ℝ≥0) {b : ℝ → ℝ} (hb : Integrable b (gaussianReal 0 v))
    (bound : ∀ t, ‖evolve H t x * y + y * evolve H t x‖ ≤ b t) :
    2 * c ≤ ∫ t, b t ∂gaussianReal 0 v + 2 * Real.exp (-(v * δ^2 / 2)) := by
  let A := average H v x
  let e := Real.exp (-(v * δ^2 / 2))
  obtain ⟨r, k⟩ := h.average_corners hδ v x
  have r1 : ‖D * A * (1 - D)‖ ≤ e := r.trans (mul_le_of_le_one_left (Real.exp_nonneg _) nx)
  have r2 : ‖(1 - D) * A * D‖ ≤ e := by
    have t : star (D * A * (1 - D)) = (1 - D) * A * D := by
      rw [star_mul, star_mul, star_sub, star_one, h.proj.isSelfAdjoint.star_eq,
        show star A = A from average_star h.selfAdjoint hx v, mul_assoc]
    rw [← t, norm_star]
    exact r1
  have dd : D * D = D := h.proj.isIdempotentElem.eq
  have nD : ‖D‖ ≤ 1 := pn h.proj
  have one : 1 ≤ ‖D‖ := by
    have p : 0 < ‖D‖ := norm_pos_iff.mpr h.nonzero
    have q := norm_mul_le D D
    rw [dd] at q
    exact le_of_mul_le_mul_right (by linarith) p
  have small : ‖A * y + y * A‖ ≤ ∫ t, b t ∂gaussianReal 0 v := by
    let L : Mat ι →L[ℝ] Mat ι :=
      (ContinuousLinearMap.mul ℝ (Mat ι)).flip y + ContinuousLinearMap.mul ℝ (Mat ι) y
    have t := L.integral_comp_comm (average_int h.selfAdjoint v x)
    change ∫ t, evolve H t x * y + y * evolve H t x ∂_ = A * y + y * A at t
    rw [← t]
    exact norm_integral_le_of_norm_le hb (ae_of_all _ bound)
  have key : (2 * c) • D = D * (A * y + y * A) * D - D * A * (1 - D) * (y * D) -
      D * y * ((1 - D) * A * D) := by
    have a : D * (A * y + y * A) * D - D * A * (1 - D) * (y * D) - D * y * ((1 - D) * A * D) =
        D * A * D * (y * D) + D * y * (D * A * D) := by noncomm_ring
    have p : D * A * D * (y * D) = D * x * D * (D * y * D) := by
      rw [show D * A * D = D * x * D from k, mul_assoc D y D, ← mul_assoc _ D (y * D),
        mul_assoc (D * x) D D, dd]
    have q : D * y * (D * A * D) = D * y * D * (D * x * D) := by
      rw [show D * A * D = D * x * D from k, mul_assoc D x D, ← mul_assoc _ D (x * D),
        ← mul_assoc _ D (x * D), mul_assoc (D * y) D D, dd]
    rw [a, p, q, xy, yx, two_mul, add_smul]
  have n1 : ‖D * (A * y + y * A) * D‖ ≤ ∫ t, b t ∂gaussianReal 0 v :=
    (mul_pn _ h.proj).trans ((pn_mul h.proj _).trans small)
  have n2 : ‖D * A * (1 - D) * (y * D)‖ ≤ e :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((mul_pn _ h.proj).trans ny)).trans r1)
  have n3 : ‖D * y * ((1 - D) * A * D)‖ ≤ e :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((pn_mul h.proj _).trans ny)).trans r2)
  have f : 2 * c ≤ ‖(2 * c) • D‖ := by
    rw [norm_smul]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) one)
  rw [key] at f
  linarith [norm_sub_le (D * (A * y + y * A) * D - D * A * (1 - D) * (y * D)) (D * y * ((1 - D) * A * D)),
    norm_sub_le (D * (A * y + y * A) * D) (D * A * (1 - D) * (y * D))]

end GroundDoublet

end
end Theory.KitaevStrict
