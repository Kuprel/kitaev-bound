import Kitaev.Upper.Boundary

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Differential inequalities for the distance to a local algebra -/

theorem Evolution.forward_deriv {A : Type*} [CStarAlgebra A] {K U : ℝ → A}
    (e : Evolution K U) (x : A) (t : ℝ) :
    HasDerivAt (fun v => adj (star (U v)) x)
      (Complex.I • br (K t) (adj (star (U t)) x)) t := by
  simp only [adj,star_star]
  convert ((e.der t).mul_const x).mul (e.der t).star using 1
  · rfl
  simp only [br,star_smul,star_mul,(e.sa t).star_eq,Complex.star_def,
    Complex.conj_I,neg_smul,mul_neg,mul_smul_comm,smul_mul_assoc,
    mul_assoc]
  module

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

def splitFlow (G H : Register N) (t : ℝ) (x : Register N) :=
  evolve G t (evolve H t x)

@[simp] theorem split_zero (G H x : Register N) : splitFlow G H 0 x = x := by
  simp [splitFlow]

theorem split_tail {G H : Register N} (a : IsSelfAdjoint G)
    (b : IsSelfAdjoint H) (c : Off 0 m G) (d : Exterior m H) (x : Register N) (t : ℝ) :
    tail m (splitFlow G H t x) ≤ tail m x := by
  obtain ⟨y,hy,he⟩ := closest m x
  have h : Off 0 m (splitFlow G H t y) := by
    unfold splitFlow evolve
    rw [adj_fixed (adj_star_mem (wave_unit b _)) (show Commute y (star (wave H t)) by
      rw [wave_star b];exact wave_comm (d y hy) _)]
    exact fun i g hg hi => evolve_comm a (c i g hg hi) (hy i g hg hi) _
  apply (tail_le h).trans_eq
  rw [splitFlow,splitFlow,evolve,evolve,evolve,evolve,← adj_sub,← adj_sub,
      adj_norm (adj_star_mem (wave_unit a t)),adj_norm (adj_star_mem (wave_unit b t)),he]

theorem split_deriv {G H : Register N} (a : IsSelfAdjoint G)
    (b : IsSelfAdjoint H) (x : Register N) (t : ℝ) :
    HasDerivAt (fun v => splitFlow G H (v-t) x) (Complex.I • br (G+H) x) t := by
  have u := (wave_adjoint_path a).derivative (evolve_deriv b x 0)
  rw [← sub_self t] at u
  have v := u.comp_sub_const t t
  simp only [sub_self,wave_zero,star_one,evolve_zero,adj_id] at v
  rw [show br x (-G) = br G x by unfold br;noncomm_ring] at v
  rw [br_add',smul_add,add_comm]
  exact v

variable {K U X : ℝ → Register N} {W : Weight} {J L : ℝ}

theorem tail_slope {t : ℝ} (h : HasDerivAt X (Complex.I • br (K t) (X t)) t)
    (r : W.Rate (K t) J) (a : W.Has (X t) D) (m : ℕ) (b : ℝ) (hb : J*D < b) :
    ∃ᶠ u in 𝓝[>] t, slope (fun v => tail m (X v)*W.w (m+1)) t u < b := by
  obtain ⟨G,H,g,k,c,d,v⟩ := r _ _ a m
  let w := W.w (m+1)
  have wp : 0 < w := W.pos _
  let F := fun u => w • (X u - splitFlow G H (u-t) (X t))
  have df : HasDerivAt F (w • (Complex.I • br (K t-(G+H)) (X t))) t := by
    rw [br_sub',smul_sub]
    exact (h.sub (split_deriv g k (X t) t)).const_smul w
  have f0 : F t = 0 := by simp [F]
  have q := df.tendsto_slope.norm
  have l : ‖w • (Complex.I • br (K t-(G+H)) (X t))‖ < b := by
    rw [norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_of_pos wp,mul_comm]
    exact lt_of_le_of_lt v hb
  apply Eventually.frequently
  filter_upwards [(q.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds l),self_mem_nhdsWithin]
    with u hu gu
  have ut : 0 < u-t := sub_pos.mpr gu
  change ‖slope F t u‖ < b at hu
  change ‖(u-t)⁻¹ • (F u - F t)‖ < b at hu
  rw [f0,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr ut), inv_mul_eq_div] at hu
  rw [slope_def_field]
  apply lt_of_le_of_lt _ hu
  apply div_le_div_of_nonneg_right _ ut.le
  rw [← sub_mul]
  dsimp only [F]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos wp,mul_comm w]
  apply mul_le_mul_of_nonneg_right _ wp.le
  exact (sub_le_sub_left (split_tail g k c d (X t) (u-t)) _).trans (tail_compare ..)

/-- Improvement of a provisional uniform bound.  On a finite time
interval the excess contracts by a factor strictly smaller than one. -/
theorem propagate_step (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) {b : ℝ} (hb : 0 ≤ b)
    (v : ∀ t ∈ Icc 0 L, W.Has (adj (star (U t)) x) ((D+b)*Real.exp (J*t))) :
    ∀ t ∈ Icc 0 L, W.Has (adj (star (U t)) x)
      ((D+(1-Real.exp (-(J*L)))*b)*Real.exp (J*t)) := by
  intro t ht
  let X := fun u => adj (star (U u)) x
  have dx (u : ℝ) : HasDerivAt X (Complex.I • br (K u) (X u)) u :=
    e.forward_deriv x u
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun u => (dx u).continuousAt
  let B := fun u => D + (D+b)*(Real.exp (J*u)-1)
  have db (u : ℝ) : HasDerivAt B (J*((D+b)*Real.exp (J*u))) u := by
    convert (((((hasDerivAt_id' u).const_mul J).exp.sub_const 1).const_mul (D+b)).const_add D)
      using 1 <;> first | rfl | ring
  have z : B t ≤ (D+(1-Real.exp (-(J*L)))*b)*Real.exp (J*t) := by
    have c : Real.exp (-(J*L))*Real.exp (J*t) ≤ 1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith [mul_le_mul_of_nonneg_left ht.2 hj]
    dsimp [B];linarith [mul_le_mul_of_nonneg_right c hb]
  refine ⟨?_,fun m => ?_⟩
  · rw [adj_norm (adj_star_mem (e.unit t))]
    apply a.1.trans (le_trans _ z)
    have hd := (norm_nonneg _).trans a.1
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hj ht.1))))
  apply le_trans _ z
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun u => tail m (X u)*W.w (m+1)) (B := B)
    (B' := fun u => J*((D+b)*Real.exp (J*u)))
    (((tail_cont _).comp cx).mul continuous_const).continuousOn ?_
    (continuous_iff_continuousAt.mpr fun u => (db u).continuousAt).continuousOn
    (fun u _ => (db u).hasDerivWithinAt)
    (fun u hu => tail_slope (dx u) (r u ⟨hu.1,hu.2.le⟩) (v u ⟨hu.1,hu.2.le⟩) m) ht
  simpa only [X,B,e.init,star_one,adj_id,mul_zero,Real.exp_zero,sub_self,add_zero] using a.2 m

theorem propagate (hj : 0 ≤ J) (e : Evolution K U) (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) (hl : 0 ≤ L) :
    W.Has (adj (star (U L)) x) (D * Real.exp (J*L)) := by
  let b := ‖x‖*W.w N
  let q := 1-Real.exp (-(J*L))
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hj hl)))
  have lt : q < 1 := sub_lt_self _ (Real.exp_pos _)
  have hd := (norm_nonneg _).trans a.1
  have hb : 0 ≤ b := mul_nonneg (by positivity) (W.pos _).le
  have v (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 L) :
      W.Has (adj (star (U t)) x) ((D+q^n*b) * Real.exp (J*t)) := by
    induction n generalizing t with
    | zero =>
      have u := Weight.of_off W (Off.full (j := 0) (x := adj (star (U t)) x) le_rfl)
        (adj_norm (adj_star_mem (e.unit _)) x).le
      apply u.mono
      rw [pow_zero,one_mul]
      exact (show b ≤ D+b by linarith).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
          (by have := ht.1; positivity)))
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact propagate_step hj e r a (by positivity) ih t ht
  refine ⟨by rw [adj_norm (adj_star_mem (e.unit _))]; exact a.1.trans (le_mul_of_one_le_right hd (Real.one_le_exp_iff.mpr (mul_nonneg hj hl))), fun m => ?_⟩
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).mul_const b).const_add D
  have u := z.mul_const (Real.exp (J*L))
  rw [zero_mul,add_zero] at u
  exact ge_of_tendsto u (Filter.Eventually.of_forall fun n => (v n L (right_mem_Icc.mpr hl)).2 m)

theorem propagate_adjoint (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, W.Rate (K t) J)
    (a : W.Has x D) (hl : 0 ≤ L) :
    W.Has (adj (U L) x) (D * Real.exp (J*L)) := by
  have u := propagate hj (e.reverse L) (W := W)
    (fun t ht => (r (L-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).neg) a hl
  simpa only [sub_self,e.init,one_mul,star_star] using u

theorem propagate_both (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t, W.Rate (K t) J) (a : W.Has x D) (t : ℝ) :
    W.Has (adj (star (U t)) x) (D * Real.exp (J*|t|)) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact propagate hj e (fun t _ => r t) a ht
  · rw [abs_of_nonpos ht]
    simpa only [neg_neg] using propagate hj e.flip (fun t _ => (r _).neg) a
      (show 0 ≤ -t by linarith)

end JW

end
end Theory.KitaevStrict
