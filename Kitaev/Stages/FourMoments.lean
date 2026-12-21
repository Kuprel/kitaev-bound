import Kitaev.Stages.FloorMoments
import Kitaev.Stages.MomentRows
import Kitaev.Stages.Rebate

/-!
# Applying the lower moment estimates to the change in radius
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse


theorem floor1 {T : ℝ} (h : 5/4 ≤ T) :
    1814/10000 ≤ ∫ t in -T..T, f t * |t|^1 := by
  apply moment_floor (by norm_num) h
  have b : (1814:ℝ)*603*(512*precision*512^1) ≤ 20000000*(tally (momentRow 1) 640:ℝ) :=
    by exact_mod_cast floor_sum1
  linarith only [b]


theorem floor2 {T : ℝ} (h : 5/4 ≤ T) :
    509/10000 ≤ ∫ t in -T..T, f t * |t|^2 := by
  apply moment_floor (by norm_num) h
  have b : (509:ℝ)*603*(512*precision*512^2) ≤ 20000000*(tally (momentRow 2) 640:ℝ) :=
    by exact_mod_cast floor_sum2
  linarith only [b]


theorem floor3 {T : ℝ} (h : 5/4 ≤ T) :
    176/10000 ≤ ∫ t in -T..T, f t * |t|^3 := by
  apply moment_floor (by norm_num) h
  have b : (176:ℝ)*603*(512*precision*512^3) ≤ 20000000*(tally (momentRow 3) 640:ℝ) :=
    by exact_mod_cast floor_sum3
  linarith only [b]


theorem floor4 {T : ℝ} (h : 5/4 ≤ T) :
    70/10000 ≤ ∫ t in -T..T, f t * |t|^4 := by
  apply moment_floor (by norm_num) h
  have b : (70:ℝ)*603*(512*precision*512^4) ≤ 20000000*(tally (momentRow 4) 640:ℝ) :=
    by exact_mod_cast floor_sum4
  linarith only [b]

end Pulse

namespace Rebate

def income (r b v : ℝ) := 1814/10000 + r*v/2*(509/10000) +
    b*v^2/6*(176/10000) + b*v^3/24*(70/10000)

theorem income_le {T r b v : ℝ} (h : 5/4 ≤ T) (hr : 0 ≤ r) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    income r b v ≤ ∫ t in -T..T, f t * area r b v |t| := by
  let g (w : ℝ) (k : ℕ) := fun t : ℝ => w * (f t * |t|^k)
  have c (w : ℝ) (k : ℕ) : Continuous (g w k) :=
    continuous_const.mul (f_cont.mul (continuous_id.abs.pow k))
  have z (t : ℝ) : f t * area r b v |t| =
      g 1 1 t + g (r*v/2) 2 t + g (b*v^2/6) 3 t + g (b*v^3/24) 4 t := by
    unfold area g;ring
  simp_rw [z]
  have u : Continuous (fun t => g 1 1 t + g (r*v/2) 2 t) := (c _ _).add (c _ _)
  have w : Continuous (fun t => g 1 1 t + g (r*v/2) 2 t + g (b*v^2/6) 3 t) :=
    u.add (c _ _)
  rw [intervalIntegral.integral_add (w.intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _),
    intervalIntegral.integral_add (u.intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((c _ _).intervalIntegrable _ _) ((c _ _).intervalIntegrable _ _)]
  unfold g income
  simp only [intervalIntegral.integral_const_mul,one_mul]
  have a := Pulse.floor1 h
  simp only [pow_one] at a
  simp only [pow_one]
  exact add_le_add (add_le_add (add_le_add a
    (mul_le_mul_of_nonneg_left (Pulse.floor2 h) (by positivity)))
    (mul_le_mul_of_nonneg_left (Pulse.floor3 h) (by positivity)))
    (mul_le_mul_of_nonneg_left (Pulse.floor4 h) (by positivity))

end Rebate
end
end Theory.KitaevStrict.JW.Stages
