import Kitaev.Upper.Centered

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band
variable [SpectralWeight]


/-! ### Linearity, positivity and continuity of the frequency filter -/

section FilterMap
variable {A : Type*} [CStarAlgebra A] {H x : A}

def lowL (h : IsSelfAdjoint H) : A →ₗ[ℝ] A where
  toFun := low H
  map_add' x y := by
    rw [← drive_identity h,drive_add h,br_add,smul_add,← drive_identity h,← drive_identity h]
    abel
  map_smul' b x := by
    rw [← drive_identity h,drive_real,br_smul,smul_comm,← drive_identity h]
    simp only [RingHom.id_apply,smul_add]

theorem low_fixed (h : IsSelfAdjoint H) (c : Commute x H) : low H x = x := by
  rw [← drive_identity h,drive_zero_comm h c]
  simp [br]

theorem low_joint {G X : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t))
    (hx : Continuous X) : Continuous (fun t => low (G t) (X t)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have u : Tendsto (fun t => ‖X t - X a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto _)
  have v : Tendsto (fun t => ‖low (G t) (X a) - low (G a) (X a)‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((low_cont hg h (X a)).tendsto _)
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [add_zero] using u.add v :
    Tendsto (fun t => ‖X t-X a‖+‖low (G t) (X a)-low (G a) (X a)‖) (𝓝 a) (𝓝 0))
  intro t
  apply (norm_sub_le_norm_sub_add_norm_sub _ (low (G t) (X a)) _).trans
  apply add_le_add_left
  change ‖lowL (h t) (X t) - lowL (h t) (X a)‖ ≤ _
  rw [← map_sub]
  exact low_norm (h t) _

end FilterMap

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

theorem low_single (hN : 2 < N) (s : ℝ) (x : Register N) (i : ℤ) :
    low (H N s) ((shift N).t i x) = (shift N).t i (low (H N s) x) := by
  symm
  apply low_cov (autoL ((shift N).t i)) (Hself hN s)
  intro t
  change (shift N).t i (evolve (H N s) t x) = _
  rw [evolve_map,H,Shift.t_S]

theorem low_lower (hN : 2 < N) {b : ℝ} {x : Register N} (hx : b • (1:Register N) ≤ x)
    (s : ℝ) : b • (1:Register N) ≤ low (H N s) x := by
  let a := b • (1:Register N)
  have e (t : ℝ) : a ≤ evolve (H N s) t x := by
    have p : adj (star (wave (H N s) t)) a = a := by
      rw [adj_fixed (adj_star_mem (wave_unit (Hself hN s) t)) ((Commute.one_left _).smul_left _)]
    rw [← p]
    exact star_left_conjugate_le_conjugate hx _
  have k := integral_mono (f_int.smul_const a) (low_int (Hself hN s) x)
    (fun t => smul_le_smul_of_nonneg_left (e _) (f_nn t))
  rw [integral_smul_const,f_total,one_smul] at k
  exact k

end JW

end
end Theory.KitaevStrict

