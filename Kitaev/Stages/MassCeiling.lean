import Kitaev.Stages.Profile

/-!
# A bound on the central upper rectangles
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mass_ceiling : 2*tally upper 1536*10000 ≤ 6025*512*precision := by decide +kernel

end Pulse
end
end Theory.KitaevStrict.JW.Stages
