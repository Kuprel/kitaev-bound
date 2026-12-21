import Kitaev.Stages.SideProbe
import Kitaev.Upper.Propagation

/-!
# Differential inequality for each translate

Take the quotient by generators preserving the two algebras at the cut.
The slope depends on the coefficient for this translate.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Side

variable {N : ℕ} [NeZero N] {M m n r : ℕ} {A B q : ℝ} {i j σ : ℤ} {x y : Register N}


variable {G : Register N} {X K U : ℝ → Register N} {t c J : ℝ}

def Rate (q : ℝ) (M : ℕ) (G : Register N) (J : ℝ) : Prop :=
  ∀ {x : Register N} {A B : ℝ}, Has q M x A B →
    ∀ {m : ℕ}, m ≤ M → ∀ {i : ℤ}, i.natAbs ≤ m →
      ‖(freeSpace m ((shift N).t i x)).mkQL
        (br ((shift N).t i x) ((shift N).t i G))‖ ≤ J*slopeBound q M A B m i

theorem Rate.neg (h : Rate q M G J) : Rate q M (-G) J := by
  intro x A B hx m hm i hi
  have e (a b : Register N) : br a (-b) = -br a b := by unfold br;noncomm_ring
  rw [map_neg,e,map_neg,norm_neg]
  exact h hx hm hi

theorem local_slope (h : HasDerivAt X (Complex.I • br G (X t)) t)
    (hcut : ‖(freeSpace m (X t)).mkQL (br (X t) G)‖ ≤ c) (b : ℝ) (hb : c < b) :
    ∃ᶠ u in 𝓝[>] t, _root_.slope (fun v => tail m (X v)) t u < b := by
  let V := freeSpace m (X t)
  let w := br (X t) G
  obtain ⟨z,hz,e⟩ := V.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0,V.zero_mem⟩ w
  obtain ⟨L,R,a,d,hL,hR,rfl⟩ := hz
  have v : ‖Submodule.Quotient.mk (p:=V) w‖ = Metric.infDist w (V : Set (Register N)) :=
    QuotientAddGroup.norm_mk (S:=V.toAddSubgroup) _
  change ‖Submodule.Quotient.mk (p:=V) w‖ ≤ c at hcut
  have err : ‖br (G-(L+R)) (X t)‖ ≤ c := by
    rw [br_rev,norm_neg,br_sub,← dist_eq_norm]
    exact e.ge.trans (v.ge.trans hcut)
  let F := fun u => X u - splitFlow L R (u-t) (X t)
  have df : HasDerivAt F (Complex.I • br (G-(L+R)) (X t)) t := by
    rw [br_sub',smul_sub]
    exact h.sub (split_deriv a d (X t) t)
  have f0 : F t = 0 := by simp [F]
  have y := df.tendsto_slope.norm
  have l : ‖Complex.I • br (G-(L+R)) (X t)‖ < b := by
    rw [norm_smul,Complex.norm_I,one_mul]
    exact err.trans_lt hb
  apply Eventually.frequently
  filter_upwards [(y.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds l),self_mem_nhdsWithin]
    with u hu gu
  have ut : 0 < u-t := sub_pos.mpr gu
  change ‖_root_.slope F t u‖ < b at hu
  change ‖(u-t)⁻¹ • (F u - F t)‖ < b at hu
  rw [f0,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ut),inv_mul_eq_div] at hu
  rw [slope_def_field]
  apply lt_of_le_of_lt _ hu
  apply div_le_div_of_nonneg_right _ ut.le
  exact (sub_le_sub_left (split_tail a d hL hR (X t) (u-t)) _).trans (tail_compare ..)

theorem translate_deriv (h : HasDerivAt X (Complex.I • br G (X t)) t) (i : ℤ) :
    HasDerivAt (fun v => (shift N).t i (X v))
      (Complex.I • br ((shift N).t i G) ((shift N).t i (X t))) t := by
  have u := (autoL ((shift N).t i)).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun v => (shift N).t i (X v))
    ((shift N).t i (Complex.I • br G (X t))) t at u
  rwa [map_smul,br,map_sub,map_mul,map_mul] at u

end Side

end
end Theory.KitaevStrict.JW.Stages
