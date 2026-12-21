import Kitaev.Stages.GaugeMean

/-!
# Propagation of the additional term at a fixed time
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

theorem slope_nn {r y : ℝ} (hr : r ∈ Icc 0 1) (hy : 0 ≤ y) :
    0 ≤ slope r y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hy)
    (mul_nonneg hr.1 (sub_nonneg.mpr (one_le_exp_iff.mpr hy)))

theorem quick (w : Window a 1 l) (u : ℝ) :
    crossCost (Burst.narrow l) (reach (a*u)) ≤ (588*a)*quickRise (a/l) (|u|/400) := by
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have e : 1300 * Burst.narrow l = 585*l := by unfold Burst.narrow;ring
  have h : 2*(reach (a*u):ℝ)/(585*l) ≤ (a/l)*(2/15+16/3*(|u|/400)) := by
    field_simp
    linarith [w.bound u,mul_nonneg ha.le (abs_nonneg u)]
  have z := slope_chord h (by positivity) w.ratio.1 le_rfl w.ratio.2
  have v : 585*l+1 ≤ 588*l := by linarith [w.lower,w.lo]
  unfold crossCost quickRise
  rw [e]
  have b : 0 ≤ exp (2*(reach (a*u):ℝ)/(585*l))-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul v z b (by positivity)).trans_eq
  field_simp

theorem brief (w : Window a 1 l) (p : Probe L A (crossCost (Burst.narrow l)))
    (hn : 7 < N) (hs : s ∈ Icc 0 (1/640)) (t : ℝ) :
    ‖L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤
      425*(a*A)*quickRise (a/l) |t| := by
  have h := p.pos
  have ha := w.pos
  rw [scaled,evolve_scaled]
  apply (piece_test p hn hs _).trans
  apply (mul_le_mul_of_nonneg_left (quick w (timeScale*t)) (by positivity)).trans
  rw [abs_mul,abs_of_pos timeScale_pos,timeScale,show (400:ℝ)* |t|/400 = |t| by ring,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (slope_nn w.ratio (by positivity))
  linarith [mul_le_mul_of_nonneg_right w.lo (by positivity : 0 ≤ a*A),mul_nonneg ha.le h]

theorem primary (w : Window a q l) (p : Probe L A (crossCost (width l q)))
    (hn : 7 < N) (hs : s ∈ Icc 0 (1/640)) (hd : 1 ≤ d) (hq : d ≤ q) (t : ℝ) :
    ‖L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤
      566*(a*A)*d*rise (a/l) (|t|/d) := by
  have h := p.pos
  have ha := w.pos
  have hp := one_pos.trans_le hd
  rw [scaled,evolve_scaled]
  apply (piece_test p hn hs _).trans
  apply (mul_le_mul_of_nonneg_left (w.main hd hq (timeScale*t)) (by positivity)).trans
  rw [abs_mul,abs_of_pos timeScale_pos,timeScale,
    show (400:ℝ)* |t|/(400*d) = |t|/d by field_simp,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (slope_nn w.ratio (by positivity))
  linarith [mul_le_mul_of_nonneg_right w.lo (by positivity : 0 ≤ a*A*d),
    show 0 ≤ a*A*d by positivity]

theorem rise_cap {r : ℝ} (hr : r ∈ Icc 0 1) : rise r 9 ≤ 5000000000000000 := by
  have a := Pulse.area_cap
  unfold Pulse.area at a
  have b : exp (1/10+4*9)-1 ≤ 5000000000000000 := by linarith [Pulse.exp_small]
  unfold rise slope
  linarith [mul_le_mul_of_nonneg_left b hr.1,hr.2]

theorem further (w : Window a q l) (p : Probe L A (crossCost (width l q)))
    (hn : 7 < N) (hs : s ∈ Icc 0 (1/640)) (ht : 9 ≤ |t|) (g : |t| ≤ 9*q) :
    ‖L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤
      4*10^16*(a*A)*t^2 := by
  have h := p.pos
  have ha := w.pos
  have v : 0 < |t| := by linarith
  apply (primary w p hn hs (by linarith : 1 ≤ |t|/9) (by linarith) t).trans
  rw [show |t|/(|t|/9) = 9 by field_simp]
  apply (mul_le_mul_of_nonneg_left (rise_cap w.ratio) (by positivity)).trans
  rw [← sq_abs t]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht v.le)
    (by positivity : 0 ≤ a*A),show 0 ≤ a*A*|t| by positivity]

end Rotor

end
end Theory.KitaevStrict.JW.Stages
