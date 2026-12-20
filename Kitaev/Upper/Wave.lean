import Kitaev.Upper.Perturb

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Heisenberg evolution and sensitivity to a change in Hamiltonian -/

section Waves
variable {A : Type*} [CStarAlgebra A] {H K u x : A}

def wave (H : A) (t : ℝ) := NormedSpace.exp (t • (Complex.I • H))
def evolve (H : A) (t : ℝ) (x : A) := adj (star (wave H t)) x

@[simp] theorem wave_zero (H : A) : wave H 0 = 1 := by simp [wave,NormedSpace.exp_zero]
@[simp] theorem evolve_zero (H x : A) : evolve H 0 x = x := by simp [evolve]
theorem wave_star (h : IsSelfAdjoint H) (t : ℝ) : star (wave H t) = wave H (-t) := by
  rw [wave,NormedSpace.star_exp,star_smul,star_smul,star_trivial,h.star_eq,wave]
  simp

theorem wave_unit (h : IsSelfAdjoint H) (t : ℝ) : wave H t ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  show star _ = -_
  simp [star_smul,h.star_eq]

theorem wave_path (h : IsSelfAdjoint H) :
    Evolution (fun _ => H) (wave H) where
  init := wave_zero _
  sa _ := h
  unit := wave_unit h
  der t := by
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' _ _

theorem wave_comm (h : Commute x H) (t : ℝ) : Commute x (wave H t) :=
  ((h.smul_right _).smul_right _).exp_right

theorem wave_adjoint_path (h : IsSelfAdjoint H) :
    Evolution (fun _ => -H) (fun t => star (wave H t)) := by
  simp_rw [wave_star h]
  exact (wave_path h).flip

theorem evolve_norm (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖evolve H t x‖ = ‖x‖ := adj_norm (adj_star_mem (wave_unit h t)) _

theorem evolve_sa (hx : IsSelfAdjoint x) (H : A) (t : ℝ) :
    IsSelfAdjoint (evolve H t x) := adj_sa _ hx

theorem evolve_comm (hh : IsSelfAdjoint H) (h : Commute u H) (g : Commute u x)
    (t : ℝ) : Commute u (evolve H t x) := by
  rw [evolve,adj,star_star,wave_star hh]
  exact ((wave_comm h _).mul_right g).mul_right (wave_comm h _)

theorem evolve_deriv (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    HasDerivAt (fun v => evolve H v x) (Complex.I • br H (evolve H t x)) t := by
  have e := (wave_adjoint_path h).deriv_adj x t
  have q : br x (-H) = br H x := by unfold br;noncomm_ring
  rw [q,adj_br (adj_star_mem (wave_unit h _)),adj_fixed (adj_star_mem (wave_unit h _))
    (show Commute H (star (wave H t)) by rw [wave_star h]; exact wave_comm (.refl _) _)] at e
  exact e

theorem evolve_cont {ι : Type*} [TopologicalSpace ι] {f : ι → A} {t : ι → ℝ}
    (hf : Continuous f) (ht : Continuous t) (x : A) :
    Continuous fun i => evolve (f i) (t i) x := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have a : Continuous fun i => wave (f i) (t i) :=
    NormedSpace.exp_continuous.comp (ht.smul (continuous_const.smul hf))
  exact (a.star.star.mul continuous_const).mul a.star

theorem wave_map (φ : A ≃⋆ₐ[ℂ] A) (H : A) (t : ℝ) :
    φ (wave H t) = wave (φ H) t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [wave,wave,NormedSpace.map_exp φ (StarAlgEquiv.isometry φ).continuous,
    ← Complex.coe_smul,map_smul,map_smul,Complex.coe_smul]

theorem evolve_map (φ : A ≃⋆ₐ[ℂ] A) (H x : A) (t : ℝ) :
    φ (evolve H t x) = evolve (φ H) t (φ x) := by
  simp only [evolve,adj,map_mul,map_star,wave_map]

def innerAut (hu : u ∈ unitary A) : A ≃⋆ₐ[ℂ] A :=
  Unitary.conjStarAlgAut ℂ _ (⟨star u,adj_star_mem hu⟩ : unitary A)

theorem innerAut_apply (hu : u ∈ unitary A) (x : A) :
    innerAut hu x = adj u x := by
  rw [innerAut,Unitary.conjStarAlgAut_apply]
  change star u * x * star (star u) = _
  rw [star_star,adj]

theorem adj_evolve (hu : u ∈ unitary A) (H x : A) (t : ℝ) :
    adj u (evolve H t x) = evolve (adj u H) t (adj u x) := by
  simp only [← innerAut_apply hu, evolve_map]

theorem evolve_diff_pos (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve H t x - evolve K t x‖ ≤ 2*‖H-K‖*‖x‖*t := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (_ : u ∈ Icc 0 t) : ‖d u‖ ≤ 2*‖H-K‖*‖x‖ := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul]
    exact (br_norm ..).trans_eq (by rw [evolve_norm h])
  have z := deriv_norm_bound a b ht
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id,sub_zero] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  exact z

theorem evolve_diff (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ 2*‖H-K‖*‖x‖*|t| := by
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a]; exact evolve_diff_pos h k x a
  · have v := evolve_diff_pos h.neg k.neg x (neg_nonneg.mpr a)
    have w (H : A) : evolve (-H) (-t) x = evolve H t x := by simp [evolve,wave]
    rw [w,w,neg_sub_neg,norm_sub_rev K H] at v
    rwa [abs_of_nonpos a]

end Waves

end
end Theory.KitaevStrict
