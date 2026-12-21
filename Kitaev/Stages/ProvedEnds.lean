import Kitaev.Stages.RotorBase
import Kitaev.Stages.RotorShifted
import Kitaev.Stages.FormulaParity

/-!
Two nine-site certificates for the correction
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

open Formula

def ends (N : ℕ) [NeZero N] : Ends N :=
  ⟨localCorrection N 0 adjustBase,localCorrection N 8 adjustShifted⟩

theorem ends_ok (hn : 9 ≤ N) : (ends N).Valid := by
  constructor
  · simpa only [ends,Nat.cast_zero,zero_div] using
      certificate (x:=adjustBase) (e:=0) hn widthBase (normBase hn) evenBase (positiveBase hn)
  · exact certificate (x:=adjustShifted) (e:=8) hn widthShifted (normShifted hn) evenShifted
      (positiveShifted hn)

theorem ends_even (N : ℕ) [NeZero N] (s : ℝ) : EvenOp ((ends N).mix s) :=
  ((correction_even 0 adjustBase evenBase).smul_right _).add_right
    ((correction_even 8 adjustShifted evenShifted).smul_right _)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
