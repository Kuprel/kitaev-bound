import Kitaev.Stages.Adjustment
import Kitaev.Stages.Resolve
import Kitaev.Stages.Current

/-!
# A commutator in the transport generator

Let Q be a sum of translates of an auxiliary four-site skew operator.
The local terms below represent the commutators with the constant and
linear coefficients of H. Equal coefficients may be collected locally
before summing the translates.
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

namespace Feed
open Formula

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
variable {x : Register N}

def part (N : ℕ) [NeZero N] (i : ℤ) :=
  (shift N).t i (if 4 ≤ N then Formula.auxCell.op N 0 else 0)

def W (N : ℕ) [NeZero N] := (1/256:ℝ) • (shift N).S (part N 0)
def D (x : Register N) := x*W N-W N*x

theorem part_shift (k j : ℤ) : (shift N).t k (part N j) = part N (k+j) := by
  rw [part,part,Shift.add]

theorem part_even (i : ℤ) : EvenOp (part N i) := by
  apply EvenOp.shift
  split
  · obtain ⟨_,h,e⟩ := Formula.auxCell_prop
    have a := Formula.auxCell.parity (N:=N) 0 h
    rw [e,one_smul] at a
    exact a
  · exact Commute.zero_right _

theorem part_here (i : ℤ) : Within i (i+4) (part N i) := by
  have a : Within 0 4 (if 4 ≤ N then Formula.auxCell.op N 0 else 0) := by
    split
    · obtain ⟨w,h,e⟩ := Formula.auxCell_prop
      exact Formula.auxCell.here (n:=4) (by omega) h e
    · exact fun _ _ _ _ => Commute.zero_right _
  intro j g hg hh
  have b := a (-i+j) _ (hg.shift (-i)) (by
    intro k l u h
    apply hh (i+k) (by omega) (by omega)
    simpa only [add_neg_cancel_left] using h.add_left i)
  change g*_ = _*g
  simpa only [part,map_mul, Shift.add,add_neg_cancel,Shift.t0] using congrArg ((shift N).t i) b.eq

theorem W_fixed (i : ℤ) : (shift N).t i (W N) = W N := by
  rw [W,Shift.t_real,Shift.t_S]

theorem D_shift (i : ℤ) (x : Register N) : (shift N).t i (D x) = D ((shift N).t i x) := by
  rw [D,map_sub,map_mul,map_mul,W_fixed,D]

theorem D_sum (x : Register N) : (shift N).S (D x) = D ((shift N).S x) := by
  rw [D,Shift.S_sub,Shift.S_mul _ _ _ W_fixed,Shift.mul_S _ _ _ W_fixed,D]

theorem D_scale (r : ℝ) (x : Register N) : D (r • x) = r • D x := by
  rw [D,smul_mul_assoc,mul_smul_comm,← smul_sub,D]

theorem D_add (x y : Register N) : D (x+y) = D x + D y := by
  simp only [D,add_mul,mul_add]
  abel

theorem D_one : D (1:Register N) = 0 := by simp [D]

theorem D_sub (x y : Register N) : D (x-y) = D x - D y := by
  simp only [D,sub_mul,mul_sub]; abel

variable {a : ℤ} {n : ℕ}

def jump (x : Register N) (j : ℤ) := x * part N j - part N j * x

theorem local_terms (hx : Within a (a+n) x) (hN : n+3 ≤ N) :
    D x = (1/256:ℝ) • ∑ i ∈ range (n+3), jump x (a-3+i) := by
  have f : piece (part N) (a-3) (a-3+N) =
      piece (part N) (a-3) (a+n) + piece (part N) (a+n) (a-3+N) :=
    piece_split _ (by omega) (by omega)
  have c : Commute (piece (part N) (a+n) (a-3+N)) x :=
    (piece_within part_here le_rfl (d:=a+N) (by omega)).right
      (piece_even part_even ..) hx le_rfl le_rfl
  rw [D,W,piece_total part_shift _ (a-3),f,mul_smul_comm,smul_mul_assoc,← smul_sub,
    mul_add,add_mul,c.eq,add_sub_add_right_eq_sub]
  rw [piece,show (a+(n:ℤ)-(a-3)).toNat=n+3 by omega,mul_sum,sum_mul,← sum_sub_distrib]
  rfl

theorem identified (hN : 4 ≤ N) : auxCell.op N 0 = part N 0 := by
  rw [part,Shift.t0,if_pos hN]

theorem op_bracket (hN : 4 ≤ N) (x : Formula) (i : ℕ) :
    (shift N).S ((bracket (move (3-i) x) (move (i-3) auxCell)).op N 0) =
      (shift N).S (jump (x.op N 0) (0-3+i)) := by
  have v : (↑(3-i:ℕ):ℤ)+(0-3+i) = ↑(i-3:ℕ) := by omega
  rw [← (shift N).S_t ↑(3-i:ℕ) (jump _ _),jump,map_sub,map_mul,map_mul,
    part_shift,v,bracket,op_diff]
  simp only [op,zero_add,← translate (N:=N) x (3-i)]
  rw [translate auxCell (i-3),identified hN,part_shift,add_zero]

theorem op_stencil (x : Formula) (hN : 6 ≤ N)
    (hx : x.width ≤ 3) (hp : x.homogeneous = true) (he : x.degree = 1) :
    (shift N).S ((auxStencil x).op N 0) = (256:ℝ) • D ((shift N).S (x.op N 0)) := by
  have v : Within 0 (0+↑(3:ℕ)) (x.op N 0) := by rw [zero_add];exact x.here (by omega) hp he
  rw [← D_sum,local_terms (n:=3) v hN,Shift.S_real,smul_smul,show (256:ℝ)*(1/256)=1 by norm_num,
    one_smul,auxStencil,op_total]
  change (shift N).sumL _ = (shift N).sumL _
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => op_bracket (by omega) _ i

theorem mixed_fixed (hN : 9 ≤ N) :
    (shift N).S (shortFixed.op N 0) = (1024:ℝ) • D (H N 0) := by
  have f : shortFixed.op N 0 = (auxStencil fixed).op N 0 :=
    equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [f,op_stencil _ (by omega) (by decide) (by decide) (by decide),total_fixed,
    D_sub,D_scale,D_scale,D_one,smul_zero,sub_zero,smul_smul]
  norm_num

theorem mixed_linear (hN : 9 ≤ N) :
    (shift N).S (shortLinear.op N 0) = (512:ℝ) • D (totalV N) := by
  have f : shortLinear.op N 0 = (auxStencil linear).op N 0 :=
    equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [f,op_stencil _ (by omega) (by decide) (by decide) (by decide),linear_eq,
    Shift.S_sub,Shift.S_real,S_one,D_sub,D_scale,D_scale,D_one,smul_zero,sub_zero,smul_smul,totalV]
  norm_num

theorem fixed_sa (hN : 9 ≤ N) : IsSelfAdjoint (shortFixed.op N 0) := by
  rw [isSelfAdjoint_iff,← reverse_op]
  exact equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem linear_sa (hN : 9 ≤ N) : IsSelfAdjoint (shortLinear.op N 0) := by
  rw [isSelfAdjoint_iff,← reverse_op]
  exact equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem skew (hN : 9 ≤ N) : star (auxCell.op N 0) = -auxCell.op N 0 := by
  have f : (reverseOp auxCell).op N 0 = (scale (-1) auxCell).op N 0 :=
    equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [reverse_op,op,neg_smul,one_smul] using f

end Feed
end Rotor
end
end Theory.KitaevStrict.JW.Stages
