import Kitaev.Stages.Interpolate
import Kitaev.Stages.Steep

/-!
The positive primitive majorizing the integrated commutator bound.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Burst

def rise (r u : ℝ) := slope r (2/15+16/3*u)
def primitive (r t : ℝ) :=
  linear r*(4/3*Pulse.simple t) + quadratic r*lowPoly t + lighter r*highPoly t + r^15*Faster.area t

theorem primitive_zero (r : ℝ) : primitive r 0 = 0 := by
  norm_num [primitive,Pulse.simple,Faster.area,lowPoly,highPoly]

set_option maxHeartbeats 1400000 in
theorem lowPoly_deriv (t : ℝ) : HasDerivAt lowPoly (pLow (2/15+16/3*t)) t := by
  have a := hasDerivAt_id' t
  unfold lowPoly pLow
  convert ((((((a.pow 1).const_mul (1442:ℝ)).add
    ((a.pow 2).const_mul (30720:ℝ))).add
    ((a.pow 3).const_mul (51200:ℝ))).add
    ((a.pow 4).const_mul (32000:ℝ))).div_const (10125:ℝ)) using 1 <;> first | rfl | ring

set_option maxHeartbeats 1400000 in
theorem highPoly_deriv (t : ℝ) : HasDerivAt highPoly (pHigh (2/15+16/3*t)) t := by
  have a := hasDerivAt_id' t
  unfold highPoly pHigh
  convert ((((((((((((((((((a.pow 1).const_mul (119639078759222374785757654:ℝ)).add
    ((a.pow 2).const_mul (2555842116895739122155958200:ℝ))).add
    ((a.pow 3).const_mul (4543583920991387426088704000:ℝ))).add
    ((a.pow 4).const_mul (6054003911288951571218720000:ℝ))).add
    ((a.pow 5).const_mul (6390383078524442901496320000:ℝ))).add
    ((a.pow 6).const_mul (5201660133830133298124800000:ℝ))).add
    ((a.pow 7).const_mul (3598460764507670364160000000:ℝ))).add
    ((a.pow 8).const_mul (2155834602160000819200000000:ℝ))).add
    ((a.pow 9).const_mul (1133449103001419776000000000:ℝ))).add
    ((a.pow 10).const_mul (527662181284446208000000000:ℝ))).add
    ((a.pow 11).const_mul (218578508757073920000000000:ℝ))).add
    ((a.pow 12).const_mul (80587026071552000000000000:ℝ))).add
    ((a.pow 13).const_mul (26267919319040000000000000:ℝ))).add
    ((a.pow 14).const_mul (7418884915200000000000000:ℝ))).add
    ((a.pow 15).const_mul (1717986918400000000000000:ℝ))).add
    ((a.pow 16).const_mul (268435456000000000000000:ℝ))).div_const (838802660676052093505859375:ℝ)) using 1 <;> first | rfl | ring

theorem primitive_deriv (r t : ℝ) : HasDerivAt (primitive r) (rise r t) t := by
  have a := hasDerivAt_id' t
  unfold primitive rise slope Pulse.simple
  convert ((((((a.div_const 10).add ((a.pow 2).const_mul 2)).const_mul (4/3:ℝ)).const_mul
    (linear r)).add ((lowPoly_deriv t).const_mul (quadratic r))).add
    ((highPoly_deriv t).const_mul (lighter r))).add
    ((Faster.area_deriv t).const_mul (r^15)) using 1 <;> first | rfl | ring

theorem rise_cont (r : ℝ) : Continuous (rise r) := by unfold rise slope pLow pHigh;fun_prop

theorem primitive_nn {r t : ℝ} (h : r ∈ Icc 0 1) (ht : 0 ≤ t) :
    0 ≤ primitive r t := by
  obtain ⟨a,b,c,d⟩ := coeffs h
  have p := highPoly_nn ht
  have u := Faster.area_nn ht
  have v := lowPoly_nn ht
  have w := Pulse.simple_nn ht
  unfold primitive
  positivity

end Burst

end
end Theory.KitaevStrict.JW.Stages
