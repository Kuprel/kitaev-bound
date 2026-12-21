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

theorem parity (x : Formula) (a : ℕ) (p : x.homogeneous = true) :
    parityOp N*x.op N a = x.degree • (x.op N a*parityOp N) := by
  induction x generalizing a with
  | one => simp [degree,op]
  | z j => rw [degree,one_smul,op];exact (PiZ _).eq
  | b j => rw [degree,neg_smul,one_smul,op,PiB,neg_neg]
  | add x y u v =>
    simp only [homogeneous,Bool.and_eq_true,beq_iff_eq] at p
    rw [op,mul_add,u _ p.1.1,v _ p.1.2,add_mul,degree,smul_add,p.2]
  | mul x y u v =>
    simp only [homogeneous,Bool.and_eq_true] at p
    rw [op,← mul_assoc,u _ p.1,smul_mul_assoc,mul_assoc,v _ p.2,mul_smul_comm,
      smul_smul,degree,mul_comm y.degree,mul_assoc]
  | scale k x u => rw [op,mul_smul_comm,u _ p,smul_mul_assoc,degree,smul_comm k]
  | move l x u => exact u _ p

theorem correction_even (e : ℕ) (x : Formula)
    (p : (panel e 9344000 x).homogeneous = true ∧ (panel e 9344000 x).degree = 1) :
    EvenOp (localCorrection N e x) := by
  have h := (panel e 9344000 x).parity (N:=N) 0 p.1
  rw [p.2,one_smul] at h
  exact (show EvenOp ((panel e 9344000 x).op N 0) from h).smul_right _

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
