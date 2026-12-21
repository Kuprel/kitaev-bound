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
theorem sum_highPoly : 2*tally (Pulse.row highPolyN) 3072*500*2500 ≤
    271*1491*512*(precision*highPolyD) := by decide +kernel

theorem integral_highPoly : (∫ t in (-6:ℝ)..6, weight t * highPoly |t|) ≤ 271/500 := by
  apply quadrature highPoly_cont highPoly_mono (fun _ => highPoly_nn)
    (by norm_num [highPolyD]) (by norm_num) highPoly_at
  have h : 2*(tally (Pulse.row highPolyN) 3072:ℝ)*500*2500 ≤
      271*1491*512*((precision:ℝ)*(highPolyD:ℝ)) := by exact_mod_cast sum_highPoly
  linarith

end Burst

end
end Theory.KitaevStrict.JW.Stages
