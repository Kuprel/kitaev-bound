import Kitaev.Stages.CommuteSum
import Kitaev.Upper.Spectral

/-!
# Interpreting the stencil on the full ring

Shifting a summand leaves its total unchanged. This identifies the
polynomial stencil with the commutator by the full skew generator.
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

variable {j : ℤ}

theorem bb_eq (j : ℤ) : Z N j * X N j = -(B N j * B N (j+1)) := by
  rw [Z,X,test,test,add_zero,smul_mul_smul_comm,mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,← mul_assoc,mul_assoc _ (C N j),CB,mul_neg,neg_mul,mul_assoc,
    mul_assoc,Csq,mul_one]

theorem xb_eq (j : ℤ) : -(Z N j * (B N j * B N (j+1))) = X N j := by
  rw [← mul_neg,← bb_eq,← mul_assoc,Zsq,one_mul]

namespace Formula

theorem op_diff (x y : Formula) (a : ℕ) : (diff x y).op N a = x.op N a - y.op N a := by
  simp [diff,op,sub_eq_add_neg]

theorem identified (hN : 4 ≤ N) : generator.op N 0 = part N 0 := by
  rw [part,Shift.t0,if_pos hN]

theorem xbond_eq : xbond.op N 0 = X N 1 := by
  norm_num [xbond,op];exact xb_eq 1

theorem linear_eq : linear.op N 0 = (2:ℝ) • V N - (1:Register N) := by
  rw [linear,op,op,xbond_eq,op,V,show (p N).e 0=(1/2:ℝ) • (1+Z N 0) from rfl,
    show (q N).e 1=(1/2:ℝ) • (1+X N 1) from rfl]
  norm_num
  module

theorem fixed_eq : fixed.op N 0 = (4:ℝ) • h N 0 - (1:Register N) := by
  rw [fixed,op,op,op,xbond_eq,linear_eq,V,h,show (p N).e 0=(1/2:ℝ) • (1+Z N 0) from rfl,
    show (q N).e 1=(1/2:ℝ) • (1+X N 1) from rfl]
  norm_num
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one]
  module

theorem op_total (f : ℕ → Formula) (n : ℕ) :
    (total f n).op N 0 = ∑ i ∈ range n, (f i).op N 0 := by
  induction n <;> simp [total,op,sum_range_succ, *]

theorem translate (x : Formula) (i : ℕ) : x.op N i = (shift N).t i (x.op N 0) := by
  rw [x.moved,add_zero]

theorem op_bracket (hN : 4 ≤ N) (x : Formula) (i : ℕ) :
    (shift N).S ((bracket (move (3-i) x) (move (i-3) generator)).op N 0) =
      (shift N).S (jump (x.op N 0) (0-3+i)) := by
  have v : (↑(3-i:ℕ):ℤ)+(0-3+i) = ↑(i-3:ℕ) := by omega
  rw [← (shift N).S_t ↑(3-i:ℕ) (jump _ _),jump,map_sub,map_mul,map_mul,
    part_shift,v,bracket,op_diff]
  simp only [op,zero_add,← translate (N:=N) x (3-i)]
  rw [translate generator (i-3),identified hN,part_shift,add_zero]

theorem op_stencil (x : Formula) (n : ℕ) (hn : 1 ≤ n) (hN : n+3 ≤ N)
    (hx : x.width ≤ n) (hp : x.homogeneous = true) (he : x.degree = 1) :
    (shift N).S ((stencil n x).op N 0) = (128:ℝ) • D ((shift N).S (x.op N 0)) := by
  have v : Within 0 (0+↑n) (x.op N 0) := by rw [zero_add];exact x.here (by omega) hp he
  rw [← D_sum,local_terms v hN,Shift.S_real,smul_smul,show (128:ℝ)*(1/128)=1 by norm_num,
    one_smul,stencil,op_total]
  change (shift N).sumL _ = (shift N).sumL _
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => op_bracket (by omega) _ i

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
