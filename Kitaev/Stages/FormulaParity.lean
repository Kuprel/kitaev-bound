import Kitaev.Stages.Interpolation

/-!
# Parity of the correction polynomials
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

namespace Formula

theorem correction_even (e : ℕ) (x : Formula)
    (p : (panel e 15728640 x).homogeneous = true ∧ (panel e 15728640 x).degree = 1) :
    EvenOp (localCorrection N e x) := by
  have h := (panel e 15728640 x).parity (N:=N) 0 p.1
  rw [p.2,one_smul] at h
  exact (show EvenOp ((panel e 15728640 x).op N 0) from h).smul_right _

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
