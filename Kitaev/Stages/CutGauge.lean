import Kitaev.Stages.Drive
import Kitaev.Stages.Gauge

/-!
# A time cutoff for the additional generator
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

def slice (N : ℕ) [NeZero N] (a s : ℝ) (B : Set ℝ) :=
  ∫ t in B, f t • evolve (scaled N a s) (timeScale*t) (piece N)

def cut (N : ℕ) [NeZero N] (a q s : ℝ) :=
  (9/10:ℝ) • Q N a q s + (shift N).S (Feed.bare N + slice N a s (box q))

theorem slice_cont (hn : 2 < N) (a : ℝ) (B : Set ℝ) :
    Continuous fun s => slice N a s B := by
  refine continuous_of_dominated (F := fun s t => f t • evolve (scaled N a s) (timeScale*t) (piece N))
    (fun s => (low_int (scaled_sa hn a s) _).integrableOn.aestronglyMeasurable)
    (fun s => ae_of_all _ ?_)
    (f_int.mul_const ‖piece N‖).integrableOn (ae_of_all _ ?_)
  · intro t;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm (scaled_sa hn _ _)]
  intro t
  exact (continuous_const (y:=f t)).smul (evolve_cont (scaled_cont a) continuous_const (piece N))

theorem cut_cont (hn : 2 < N) (a q : ℝ) : Continuous (cut N a q) :=
  ((continuous_const (y:=(9/10:ℝ))).smul (Q_cont hn a q)).add
    ((shift N).sumL.continuous.comp ((continuous_const (y:=Feed.bare N)).add (slice_cont hn a _)))

theorem slice_norm (hn : 2 < N) (a s : ℝ) (B : Set ℝ) :
    ‖slice N a s B‖ ≤ ‖piece N‖ := by
  have b (t : ℝ) : ‖f t • evolve (scaled N a s) (timeScale*t) (piece N)‖ ≤ f t*‖piece N‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),evolve_norm (scaled_sa hn _ _)]
  apply (norm_integral_le_of_norm_le (f_int.mul_const _).integrableOn (ae_of_all _ b)).trans
  rw [integral_mul_const]
  have v : (∫ t in B, f t) ≤ 1 :=
    (setIntegral_le_integral f_int (ae_of_all _ f_nn)).trans_eq f_total
  exact mul_le_of_le_one_left (norm_nonneg _) v

theorem cut_norm (hn : 2 < N) (a q s : ℝ) :
    ‖cut N a q s‖ ≤ N*(‖a‖*(203/800*timeScale*64)) + N*(7/20+‖piece N‖) := by
  unfold cut
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (9/10:ℝ) ≤ 1)).trans (Q_norm hn _ _ _)
  · apply ((shift N).S_norm _).trans
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
      (add_le_add Feed.bare_bound (slice_norm hn _ _ _))) (by positivity)

theorem slice_sa (hn : 2 < N) (a s : ℝ) (B : Set ℝ) :
    IsSelfAdjoint (slice N a s B) := by
  have e := involL.integral_comp_comm
    ((low_int (scaled_sa hn a s) (piece N)).integrableOn (s:=B))
  change involL _ = _
  apply e.symm.trans
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change involL (f t • evolve _ _ (piece N)) = _
  rw [map_smul]
  exact congrArg (fun z => f t • z) (evolve_sa (piece_sa hn) (scaled N a s) _).star_eq

theorem cut_sa (hn : 2 < N) (a q s : ℝ) : IsSelfAdjoint (cut N a q s) := by
  refine ((IsSelfAdjoint.all _).smul (Q_sa hn _ _ _)).add ?_
  rw [isSelfAdjoint_iff,Shift.S_star,(Feed.bare_sa.add (slice_sa hn _ _ _)).star_eq]

theorem gauged_sub (hn : 9 ≤ N) (a q : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (1/620)) :
    gauged N a s - cut N a q s =
      (9/10:ℝ) • (carrier N a s - Q N a q s) + (shift N).S (slice N a s (box q)ᶜ) := by
  have k := gauge_sum hn a s
  have d : low (scaled N a s) (piece N) = slice N a s (box q) + slice N a s (box q)ᶜ := by
    rw [low,← integral_add_compl (s:=box q) measurableSet_Ioc
      (low_int (scaled_sa (show 2 < N by omega) a s) (piece N))]
    rfl
  rw [d,Shift.S_add] at k
  rw [gauged,cut,Shift.S_add,Feed.bare_sum hn,smul_sub,carrier_eq hn hs,
    sub_eq_iff_eq_add.mp k.symm]
  abel

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Register N →L[ℝ] E)

theorem slice_int (hn : 2 < N) (a s : ℝ) :
    Integrable (fun t => f t • L (evolve (scaled N a s) (timeScale*t) (piece N))) volume := by
  simpa only [map_smul] using L.integrable_comp (low_int (scaled_sa hn a s) (piece N))

theorem slice_test [CompleteSpace E] (hn : 2 < N) (a s : ℝ) (B : Set ℝ) :
    L (slice N a s B) = ∫ t in B, f t • L (evolve (scaled N a s) (timeScale*t) (piece N)) := by
  rw [slice,← L.integral_comp_comm (low_int (scaled_sa hn a s) _).integrableOn]
  simp only [map_smul]

end
end Rotor

end
end Theory.KitaevStrict.JW.Stages
