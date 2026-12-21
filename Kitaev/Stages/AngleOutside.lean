import Kitaev.Stages.AngleAverage

/-!
# Bounding the discarded part of the rotation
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

theorem brief_outside (w : Window a 1 l)
    (p : Probe L A (fullCost (Burst.narrow l) m))
    (hn : 7 < N) (hs : s ∈ Icc 0 (1/620)) (hm : (m:ℝ) ≤ 1800000) :
    ‖L (slice N a s (box (2/3))ᶜ)‖ ≤ 1/10^7*A*a := by
  have h := p.pos
  have ha := w.pos
  have b (t : ℝ) (ht : 6 ≤ |t|) :
      ‖L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤ 100000*(A*a)*t^2 := by
    rw [scaled,evolve_scaled]
    have v : |timeScale*t| ≤ 400*|t| := by rw [abs_mul,abs_of_pos timeScale_pos,timeScale]
    apply (piece_test p hn hs _).trans
    apply (mul_le_mul_of_nonneg_left (Burst.late w hm ht v) (by positivity)).trans
    have g := mul_le_mul w.lo ht (by norm_num) ha.le
    rw [← sq_abs t]
    linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ A*|t|),
      show 0 ≤ A*|t| by positivity]
  rw [slice_test L (by omega),Burst.short_box]
  apply (outer (show 0 < (6:ℝ) by norm_num) (by decide : 0 < 17)
    (slice_int L (show 2 < N by omega) a s)
      (fun t ht => sharp_window (by linarith) (b t ht))).trans
  push_cast
  linarith [mul_nonneg h ha.le]

theorem primary_outside (w : Window a q l)
    (p : Probe L A (fullCost (width l q) m))
    (hn : 7 < N) (hs : s ∈ Icc 0 (1/620)) (hm : (m:ℝ) ≤ 1800000*q^2) :
    ‖L (slice N a s (box q)ᶜ)‖ ≤ 1/10^9*A*a/q^16 := by
  have h := p.pos
  have ha := w.pos
  have hq := one_pos.trans_le w.unit
  have b (t : ℝ) (ht : 9*q ≤ |t|) :
      ‖L (evolve (scaled N a s) (timeScale*t) (piece N))‖ ≤ 50000*q*(A*a)*t^2 := by
    rw [scaled,evolve_scaled]
    have v : |timeScale*t| ≤ 400*|t| := by rw [abs_mul,abs_of_pos timeScale_pos,timeScale]
    apply (piece_test p hn hs _).trans
    apply (mul_le_mul_of_nonneg_left (w.late hm ht v) (by positivity)).trans
    have g := mul_le_mul w.lo (show 9 ≤ |t| by linarith [w.unit]) (by norm_num) ha.le
    rw [← sq_abs t]
    linarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ q*A*|t|),
      show 0 ≤ q*A*|t| by positivity]
  rw [slice_test L (by omega)]
  apply (outer (show 0 < 9*q by positivity) (by decide : 0 < 17)
    (slice_int L (show 2 < N by omega) a s)
      (fun t ht => sharp_window (by linarith) (b t ht))).trans
  push_cast
  field_simp
  linarith [mul_nonneg h ha.le]

end Rotor

end
end Theory.KitaevStrict.JW.Stages
