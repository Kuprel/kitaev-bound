import Kitaev.Upper.Filter
import Kitaev.Upper.Propagation

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Spectral averaging in finite volume -/

section Linear
variable {A : Type*} [CStarAlgebra A]

def bracketL (u : A) : A →L[ℝ] A where
  toFun x := br u x
  map_add' := br_add u
  map_smul' c x := br_smul u x c
  cont := by unfold br;fun_prop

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

def Shift.sumL {N : ℕ} (T : Shift N A) : A →L[ℝ] A where
  toFun := T.S
  map_add' := T.S_add
  map_smul' := T.S_real
  cont := by
    unfold Shift.S
    exact continuous_finsetSum _ fun i _ => (StarAlgEquiv.isometry _).continuous

theorem br_int {y : ℝ → A} (g : A) (h : Integrable y volume) :
    br g (∫ t, y t) = ∫ t, br g (y t) := ((bracketL g).integral_comp_comm h).symm

theorem br_interval {y : ℝ → A} (g : A) {a b : ℝ} (h : IntervalIntegrable y volume a b) :
    br g (∫ t in a..b, y t) = ∫ t in a..b, br g (y t) :=
  ((bracketL g).intervalIntegral_comp_comm h).symm

end Linear

section Spectral
variable [SpectralWeight]
variable {A : Type*} [CStarAlgebra A] {H K x : A}

/-- The low-frequency component. -/
def low (H x : A) := ∫ t, f t • evolve H (timeScale*t) x

def window (H x : A) (t : ℝ) := ∫ u in (0:ℝ)..(timeScale*t), evolve H u x

/-- The generator for a change of Hamiltonian with derivative x. -/
def drive (H x : A) := ∫ t, f t • window H x t

theorem evol_int (H x : A) (a b : ℝ) :
    IntervalIntegrable (fun t => evolve H t x) volume a b :=
  (evolve_cont continuous_const continuous_id x).intervalIntegrable _ _

theorem low_int (h : IsSelfAdjoint H) (x : A) :
    Integrable (fun t => f t • evolve H (timeScale*t) x) volume := by
  apply (f_int.mul_const ‖x‖).mono'
    (f_cont.smul (evolve_cont continuous_const (continuous_const.mul continuous_id) x)).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change ‖f t • evolve H (timeScale*t) x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm h]

theorem window_norm (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖window H x t‖ ≤ ‖x‖ * (timeScale*|t|) := by
  simpa only [sub_zero,abs_mul,abs_of_pos timeScale_pos] using!
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := timeScale*t) (f := fun u => evolve H u x)
      (fun _ _ => (evolve_norm h x _).le))

theorem window_cont {ι : Type*} [TopologicalSpace ι] {g : ι → A} {a : ι → ℝ}
    (hg : Continuous g) (ha : Continuous a) (x : A) :
    Continuous fun i => window (g i) x (a i) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun i u => evolve (g i) u x) _ (continuous_const.mul ha)
  exact evolve_cont (hg.comp continuous_fst) continuous_snd x

theorem drive_bound (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    ‖f t • window H x t‖ ≤ ‖x‖ * timeScale * moment t := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
  apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans
  rw [show f t * (‖x‖ * (timeScale*|t|)) = ‖x‖ * timeScale * (f t * |t|) by ring]
  exact mul_le_mul_of_nonneg_left (moment_one _) (mul_nonneg (norm_nonneg _) timeScale_pos.le)

theorem drive_int (h : IsSelfAdjoint H) (x : A) :
    Integrable (fun t => f t • window H x t) volume :=
  (moment_int.const_mul (‖x‖ * timeScale)).mono'
    (f_cont.smul (window_cont continuous_const continuous_id x)).aestronglyMeasurable
    (ae_of_all _ (drive_bound h x))

theorem drive_cont {G : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t)) (x : A) :
    Continuous fun s => drive (G s) x := by
  refine continuous_of_dominated (F := fun s t => f t • window (G s) x t)
    (fun s => (drive_int (h s) x).aestronglyMeasurable)
    (fun s => ae_of_all _ (drive_bound (h s) x))
    (moment_int.const_mul (‖x‖*timeScale)) (ae_of_all _ ?_)
  intro t
  exact continuous_const.smul (window_cont hg continuous_const _)

theorem drive_norm (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * 64 := by
  apply (norm_integral_le_of_norm_le (moment_int.const_mul _)
    (ae_of_all _ (drive_bound h x))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left moment_bound (mul_nonneg (norm_nonneg _) timeScale_pos.le)

theorem low_diff (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A) :
    ‖low H x - low K x‖ ≤ (2 * ‖x‖ * timeScale * 64) * ‖H-K‖ := by
  rw [low,low,← integral_sub (low_int h _) (low_int k _)]
  have a (t : ℝ) :
      ‖f t • evolve H (timeScale*t) x - f t • evolve K (timeScale*t) x‖ ≤
        (2*‖H-K‖*‖x‖*timeScale) * moment t := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (evolve_diff h k x _) (f_nn _)).trans
    rw [abs_mul,abs_of_pos timeScale_pos]
    have := timeScale_pos
    exact (show f t * (2*‖H-K‖*‖x‖*(timeScale*|t|)) =
      (2*‖H-K‖*‖x‖*timeScale) * (f t * |t|) by ring).le.trans
        (mul_le_mul_of_nonneg_left (moment_one _) (by positivity))
  apply (norm_integral_le_of_norm_le (moment_int.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  have := timeScale_pos
  exact (mul_le_mul_of_nonneg_left moment_bound (by positivity)).trans_eq (by ring)

theorem window_map (L : A →L[ℝ] A) (H x : A) (t : ℝ) :
    L (window H x t) = ∫ u in 0..timeScale*t, L (evolve H u x) :=
  (L.intervalIntegral_comp_comm (evol_int H x _ _)).symm

theorem drive_map (L : A →L[ℝ] A) (h : IsSelfAdjoint H) (x : A) :
    L (drive H x) = ∫ t, f t • L (window H x t) := by
  rw [drive,← L.integral_comp_comm (drive_int h _)]
  simp only [map_smul]

theorem drive_cov (L : A →L[ℝ] A) (h : IsSelfAdjoint H) {y : A}
    (q : ∀ t, L (evolve H t x) = evolve K t y) : L (drive H x) = drive K y := by
  rw [drive_map L h]
  simp only [window_map,q]
  rfl

theorem low_cov (L : A →L[ℝ] A) (h : IsSelfAdjoint H) {y : A}
    (q : ∀ t, L (evolve H t x) = evolve K t y) : L (low H x) = low K y := by
  rw [low,← L.integral_comp_comm (low_int h _)]
  simp only [map_smul,q,low]

theorem drive_sa (h : IsSelfAdjoint H) (v : IsSelfAdjoint x) : IsSelfAdjoint (drive H x) :=
  (drive_cov involL h (fun t => (evolve_sa v H t).star_eq) : _ = drive H x)

theorem drive_comm (h : IsSelfAdjoint H) {u : A} (hu : Commute u H) (hv : Commute u x) :
    Commute u (drive H x) := by
  have e : (bracketL u) (drive H x) = drive H 0 := drive_cov _ h fun t => by
    change br u (evolve H t x) = _
    rw [br_eq (evolve_comm h hu hv _),evolve,adj_zero]
  apply sub_eq_zero.mp
  change br u _ = _
  exact e.trans (by simp [drive,window,evolve])

theorem low_adj (h : IsSelfAdjoint H) {u : A} (hu : u ∈ unitary A) (x : A) :
    adj u (low H x) = low (adj u H) (adj u x) :=
  (innerAut_apply hu _).symm.trans (low_cov (autoL (innerAut hu)) (x := x) h fun t =>
    (innerAut_apply hu _).trans (adj_evolve hu H x t))

theorem window_identity (h : IsSelfAdjoint H) (x : A) (t : ℝ) :
    Complex.I • br H (window H x t) = evolve H (timeScale*t) x - x := by
  rw [window,br_interval _ (evol_int ..),← intervalIntegral.integral_smul]
  have a : Continuous (fun v => Complex.I • br H (evolve H v x)) :=
    continuous_const.smul ((bracketL H).continuous.comp
      (evolve_cont continuous_const continuous_id x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => evolve_deriv h x u)
    (a.intervalIntegrable _ _),evolve_zero]

/-- Exact intertwining identity for the spectral flow. -/
theorem drive_identity (h : IsSelfAdjoint H) (x : A) :
    x + Complex.I • br H (drive H x) = low H x := by
  rw [drive,br_int _ (drive_int h x),← integral_smul]
  have a (t : ℝ) : Complex.I • br H (f t • window H x t) =
      f t • evolve H (timeScale*t) x - f t • x := by
    rw [br_smul,smul_comm,window_identity h,smul_sub]
  simp_rw [a]
  rw [integral_sub (low_int h x) (f_int.smul_const _),integral_smul_const,f_total,
    one_smul,add_sub_cancel,low]

theorem drive_translate {N : ℕ} (T : Shift N A) (h : IsSelfAdjoint H)
    (ht : ∀ i, T.t i H = H) (x : A) :
    T.S (drive H x) = drive H (T.S x) := by
  apply drive_cov T.sumL h
  intro t
  change T.S (evolve H t x) = _
  have a (i : ℤ) : T.t i (wave H t) = wave H t := by rw [wave_map,ht]
  rw [evolve,adj,T.S_mul _ _ (by intro i; rw [map_star,a]),
    T.mul_S _ _ (by intro i; rw [star_star,a])]
  rfl

theorem low_translate {N : ℕ} (T : Shift N A) (h : IsSelfAdjoint H)
    (ht : ∀ i, T.t i H = H) (x : A) :
    T.S (low H x) = low H (T.S x) := by
  apply low_cov T.sumL h
  intro t
  change T.S (evolve H t x) = _
  have a (i : ℤ) : T.t i (wave H t) = wave H t := by rw [wave_map,ht]
  rw [evolve,adj,T.S_mul _ _ (by intro i; rw [map_star,a]),
    T.mul_S _ _ (by intro i; rw [star_star,a])]
  rfl

theorem low_sa (h : IsSelfAdjoint H) (v : IsSelfAdjoint x) : IsSelfAdjoint (low H x) :=
  (low_cov involL h (fun t => (evolve_sa v H t).star_eq) : _ = low H x)

theorem low_norm (h : IsSelfAdjoint H) (x : A) : ‖low H x‖ ≤ ‖x‖ := by
  have a (t : ℝ) : ‖f t • evolve H (timeScale*t) x‖ ≤ f t*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm h]
  apply (norm_integral_le_of_norm_le (f_int.mul_const _) (ae_of_all _ a)).trans
  rw [integral_mul_const,f_total,one_mul]

theorem low_cont {G : ℝ → A} (hg : Continuous G) (h : ∀ t, IsSelfAdjoint (G t)) (x : A) :
    Continuous fun s => low (G s) x := by
  refine continuous_of_dominated (F := fun s t => f t • evolve (G s) (timeScale*t) x)
    (fun s => (low_int (h s) x).aestronglyMeasurable)
    (fun s => ae_of_all _ ?_)
    (f_int.mul_const ‖x‖) (ae_of_all _ ?_)
  · intro t;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm (h _)]
  · intro t;exact continuous_const.smul (evolve_cont hg continuous_const _)

theorem drive_tight (h : IsSelfAdjoint H) (x : A) :
    ‖drive H x‖ ≤ ‖x‖ * timeScale * 3 := by
  have a (t : ℝ) : ‖f t • window H x t‖ ≤
      ‖x‖ * timeScale * (2*f t + (1/64)*moment t) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm h x t) (f_nn _)).trans
    rw [show f t * (‖x‖ * (timeScale*|t|)) = ‖x‖ * timeScale * (f t * |t|) by ring]
    exact mul_le_mul_of_nonneg_left (first_dom _) (mul_nonneg (norm_nonneg _) timeScale_pos.le)
  have t := f_int.const_mul 2
  have k := moment_int.const_mul (1/64)
  apply (norm_integral_le_of_norm_le ((t.add k).const_mul _) (ae_of_all _ a)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add t k,integral_const_mul,integral_const_mul,f_total]
  exact mul_le_mul_of_nonneg_left (by linarith [moment_bound])
    (mul_nonneg (norm_nonneg _) timeScale_pos.le)

end Spectral

end
end Theory.KitaevStrict
