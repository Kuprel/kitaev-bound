import Kitaev.Stages.Panels

/-!
Kernel evaluation of the moment of the positive polynomial.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Burst
open Pulse

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sum_lowPoly : 2*tally (Pulse.row lowPolyN) 3072*500*2500 ≤
    166*1491*512*(precision*lowPolyD) := by decide +kernel

theorem integral_lowPoly : (∫ t in (-6:ℝ)..6, weight t * lowPoly |t|) ≤ 166/500 := by
  apply quadrature lowPoly_cont lowPoly_mono (fun _ => lowPoly_nn)
    (by norm_num [lowPolyD]) (by norm_num) lowPoly_at
  have h : 2*(tally (Pulse.row lowPolyN) 3072:ℝ)*500*2500 ≤
      166*1491*512*((precision:ℝ)*(lowPolyD:ℝ)) := by exact_mod_cast sum_lowPoly
  linarith

end Burst

end
end Theory.KitaevStrict.JW.Stages
