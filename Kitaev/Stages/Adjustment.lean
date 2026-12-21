import Kitaev.Stages.StencilSum
import Kitaev.Stages.RotTaylor

/-!
# The correction to the scalar part of the energy

The combination on nine sites equals a quadratic commutator
correction plus a translated difference. Its coefficient of the
reference Hamiltonian is 160.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

theorem D_sub (x y : Register N) : D (x-y) = D x - D y := by
  simp only [D,sub_mul,mul_sub]; abel

theorem S_one : (shift N).S (1:Register N) = (N:ℝ) • (1:Register N) :=
  (shift N).S_fixed fun _ => map_one _

def target (N : ℕ) [NeZero N] (s : ℝ) :=
   (160:ℝ) • H N 0 - D (totalV N) - (1/2:ℝ) • (D (D (H N 0)) + s • D (D (totalV N))) -
     (3/25:ℝ) • ((N:ℝ) • (1:Register N))

namespace Formula

def localCorrection (N : ℕ) [NeZero N] (e : ℕ) (x : Formula) :=
  (1/131072000:ℝ) • (panel e 15728640 x).op N 0

theorem total_balance (x : Formula) : (shift N).S ((balance x).op N 0) = 0 := by
  rw [balance,op_diff,Shift.S_sub,op,zero_add,translate x 1,Shift.S_t,sub_self]

theorem scalar (c : ℤ) (x : Formula) : (shift N).S ((scale c x).op N 0) =
    (c:ℝ) • (shift N).S (x.op N 0) := by
  rw [op,← Int.cast_smul_eq_zsmul ℝ,Shift.S_real]

theorem total_fixed : (shift N).S (fixed.op N 0) = (4:ℝ) • H N 0 - (N:ℝ) • (1:Register N) := by
  rw [fixed_eq,Shift.S_sub,Shift.S_real,S_one,H]

theorem linear_once (hN : 9 ≤ N) :
    (shift N).S ((stencil 3 linear).op N 0) = (256:ℝ) • D (totalV N) := by
  rw [op_stencil _ _ (by decide) (by omega) (by decide) (by decide) (by decide),linear_eq,Shift.S_sub,
    Shift.S_real,S_one,D_sub,D_scale,D_scale,D_one,smul_zero,sub_zero,smul_smul,totalV]
  norm_num

theorem linear_twice (hN : 9 ≤ N) :
    (shift N).S ((stencil 6 (stencil 3 linear)).op N 0) = (32768:ℝ) • D (D (totalV N)) := by
  rw [op_stencil _ _ (by decide) hN (by decide) (by decide) (by decide),linear_once hN,D_scale,smul_smul]
  norm_num

theorem fixed_twice (hN : 9 ≤ N) :
    (shift N).S ((stencil 6 (stencil 3 fixed)).op N 0) = (65536:ℝ) • D (D (H N 0)) := by
  rw [op_stencil _ _ (by decide) hN (by decide) (by decide) (by decide),
    op_stencil _ _ (by decide) (by omega) (by decide) (by decide) (by decide),total_fixed,
    D_sub,D_scale,D_scale,D_scale,D_one,smul_zero,sub_zero,D_scale,smul_smul,smul_smul]
  norm_num

set_option maxHeartbeats 500000 in
theorem edge_total (hN : 9 ≤ N) (e : ℕ) :
    (shift N).S ((edge e).op N 0) =
    (20971520000:ℝ) • H N 0 - (131072000:ℝ) • D (totalV N) -
      (65536000:ℝ) • (D (D (H N 0)) + ((e:ℝ)/1000) • D (D (totalV N))) := by
  rw [edge,op,Shift.S_add,scalar,op,Shift.S_add,show one.op N 0 = 1 from rfl,total_fixed,S_one,
    op,Shift.S_add,scalar,linear_once hN,op,Shift.S_add,scalar,fixed_twice hN,scalar,linear_twice hN]
  push_cast
  module

theorem correction_total (hN : 9 ≤ N) (e : ℕ) (x : Formula) :
    (shift N).S (localCorrection N e x) = target N (e/1000) := by
  rw [localCorrection,Shift.S_real,panel,op,Shift.S_add,total_balance,add_zero,op,Shift.S_add,
    edge_total hN,scalar,op,S_one,target]
  push_cast
  module

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
