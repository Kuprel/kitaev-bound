import Kitaev.Stages.AngleRates

/-!
# Two bounds for the retained part of the rotation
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
variable {q l a d s t A : ℝ} {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E}

variable [CompleteSpace E]

theorem brief_average (cert : Burst.Bounds) (w : Window a 1 l)
    (p : Probe L A (crossCost (Burst.narrow l))) (hn : 7 < N) (hs : s ∈ Icc 0 (1/640)) :
    ‖L (slice N a s (box (2/3)))‖ ≤ (585*a+1470*a^2/l)*A := by
  have b (t : ℝ) (_ht : t ∈ Ioc (-6:ℝ) 6) :
      ‖f t • L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤
        425*(a*A)*(f t * quickRise (a/l) |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (brief w p hn hs t) (f_nn _)
  have e : Continuous (quickRise (a/l)) := by unfold quickRise slope;fun_prop
  have c : Continuous (fun t => 425*(a*A)*(f t * quickRise (a/l) |t|)) :=
    continuous_const.mul (f_cont.mul (e.comp continuous_id.abs))
  rw [slice_test L (by omega),Burst.short_box,
    ← intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6)]
  apply (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-6:ℝ) ≤ 6)
    (ae_of_all _ b) (c.intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul]
  have h := p.pos
  have ha := w.pos
  have hl := ha.trans_le w.lower
  apply (mul_le_mul_of_nonneg_left (short_slope cert w.ratio) (by positivity)).trans
  field_simp
  linarith [show 0 ≤ A*l by positivity,show 0 ≤ a*A by positivity]

theorem primary_average (w : Window a q l)
    (p : Probe L A (crossCost (width l q))) (hn : 7 < N) (hs : s ∈ Icc 0 (1/640)) :
    ‖L (slice N a s (box q))‖ ≤ (600*a+630*a^2/l)*A := by
  let Z := (box q).indicator fun t => f t • L (evolve (scaled N a s) (timeScale*t) (piece N))
  have hz : Integrable Z volume := (slice_int _ (show 2 < N by omega) a s).indicator measurableSet_Ioc
  have h := p.pos
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have hq := w.unit
  have y : ‖∫ t in Ioc (-9:ℝ) 9, Z t‖ ≤ 566*(a*A)*(103/100+111/100*(a/l)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-9:ℝ) ≤ 9)]
    have b (t : ℝ) (ht : t ∈ Ioc (-9:ℝ) 9) :
        ‖Z t‖ ≤ 566*(a*A)*(f t * rise (a/l) |t|) := by
      have v : t ∈ box q := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [show Z t = _ from indicator_of_mem v _,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (f_nn _),mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (f_nn _)
      simpa only [mul_one,div_one] using primary w p hn hs le_rfl w.unit t
    have c : Continuous (fun t => 566*(a*A)*(f t * rise (a/l) |t|)) :=
      continuous_const.mul (f_cont.mul ((rise_cont _).comp continuous_id.abs))
    apply (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-9:ℝ) ≤ 9)
      (ae_of_all _ b) (c.intervalIntegrable _ _)).trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (long_slope w.ratio) (by positivity)
  have j : ‖∫ t in (Ioc (-9:ℝ) 9)ᶜ, Z t‖ ≤
      2*(25*(4*10^16*(a*A))) / ((17:ℕ)*(9:ℝ)^17) := by
    apply outer (by norm_num) (by decide) hz
    intro t ht
    by_cases g : t ∈ box q
    · rw [show Z t = _ from indicator_of_mem g _]
      exact sharp_window (by linarith) (further w p hn hs ht (abs_le.mpr ⟨g.1.le,g.2⟩))
    rw [show Z t = _ from indicator_of_notMem g _,norm_zero,zero_mul]
    positivity
  rw [slice_test L (by omega),← integral_indicator (show MeasurableSet (box q) from measurableSet_Ioc),
    ← integral_add_compl (s:=Ioc (-9:ℝ) 9) measurableSet_Ioc hz]
  apply (norm_add_le ..).trans ((add_le_add y j).trans _)
  push_cast
  field_simp
  linarith [show 0 ≤ A*l by positivity,show 0 ≤ a*A by positivity]

end Rotor

end
end Theory.KitaevStrict.JW.Stages
