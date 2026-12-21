import Kitaev.Stages.ShortMesh

/-!
Positive polynomials for integrating the interpolation of the exponential.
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

def lowPoly (t : ℝ) := (1442*t^1 +
    30720*t^2 +
    51200*t^3 +
    32000*t^4)/10125

def lowPolyD : ℕ := 695784701952000
def lowPolyN (j : ℕ) := 193541963776*j^1 +
    8053063680*j^2 +
    26214400*j^3 +
    32000*j^4

theorem lowPoly_cont : Continuous lowPoly := by unfold lowPoly;fun_prop
theorem lowPoly_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lowPoly t := by unfold lowPoly;positivity
theorem lowPoly_mono : MonotoneOn lowPoly (Ici 0) := by
  intro t (h : 0 ≤ t) y _ p
  unfold lowPoly;gcongr

set_option maxHeartbeats 700000 in
theorem lowPoly_at (j : ℕ) : lowPoly (mesh j) ≤ (lowPolyN j:ℝ)/lowPolyD := by
  unfold lowPoly mesh lowPolyN lowPolyD
  push_cast
  exact le_of_eq (by ring)

def highPoly (t : ℝ) := (119639078759222374785757654*t^1 +
    2555842116895739122155958200*t^2 +
    4543583920991387426088704000*t^3 +
    6054003911288951571218720000*t^4 +
    6390383078524442901496320000*t^5 +
    5201660133830133298124800000*t^6 +
    3598460764507670364160000000*t^7 +
    2155834602160000819200000000*t^8 +
    1133449103001419776000000000*t^9 +
    527662181284446208000000000*t^10 +
    218578508757073920000000000*t^11 +
    80587026071552000000000000*t^12 +
    26267919319040000000000000*t^13 +
    7418884915200000000000000*t^14 +
    1717986918400000000000000*t^15 +
    268435456000000000000000*t^16)/838802660676052093505859375

def highPolyD : ℕ := 18705924407586180260785086299700460389078043283423232000000000000000000
def highPolyN (j : ℕ) := 5211016818742881711990818517720068961704438853902780345528637980672*j^1 +
    217427001253375998948733283318630286569944720808468243676974284800*j^2 +
    754932368622493932513094487859374739031854358633601132658688000*j^3 +
    1964636593133948908021383895640402099902845381318614712320000*j^4 +
    4050386472589915232046922135871424307421115985334108160000*j^5 +
    6439343350422871633380072280284333859688221455155200000*j^6 +
    8700544258167040993352121656929817261842104320000000*j^7 +
    10180641067851003912971287109996719059763200000000*j^8 +
    10454222761821423703100697750177579008000000000*j^9 +
    9505516812040540203070106393116672000000000*j^10 +
    7690547582730912522686630461440000000000*j^11 +
    5537898263347443135414272000000000000*j^12 +
    3525620450288855941120000000000000*j^13 +
    1944816167210188800000000000000*j^14 +
    879609302220800000000000000*j^15 +
    268435456000000000000000*j^16

theorem highPoly_cont : Continuous highPoly := by unfold highPoly;fun_prop
theorem highPoly_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ highPoly t := by unfold highPoly;positivity
theorem highPoly_mono : MonotoneOn highPoly (Ici 0) := by
  intro t (h : 0 ≤ t) y _ p
  unfold highPoly;gcongr

set_option maxHeartbeats 700000 in
theorem highPoly_at (j : ℕ) : highPoly (mesh j) ≤ (highPolyN j:ℝ)/highPolyD := by
  unfold highPoly mesh highPolyN highPolyD
  push_cast
  exact le_of_eq (by ring)

end Burst

end
end Theory.KitaevStrict.JW.Stages
