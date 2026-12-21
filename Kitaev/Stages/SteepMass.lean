import Kitaev.Stages.FineMesh

/-!
# Checking the exponential moment on the shorter interval
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Faster
open Pulse

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sum_area : 2*tally (Faster.row areaNum) 3072*1000*2500 ≤
    643*1491*512*(precision*(16*512*Pulse.unit)) := by decide +kernel

theorem integral_area : (∫ t in (-6:ℝ)..6, weight t * area |t|) ≤ 643/1000 := by
  apply quadrature area_cont area_mono (fun _ => area_nn)
    (by have := Pulse.unit_pos;positivity) (by norm_num) area_at
  have h : 2*(tally (Faster.row areaNum) 3072:ℝ)*1000*2500 ≤
      643*1491*512*((precision:ℝ)*(16*512*(Pulse.unit:ℝ))) := by exact_mod_cast sum_area
  linarith

end Faster

end
end Theory.KitaevStrict.JW.Stages
