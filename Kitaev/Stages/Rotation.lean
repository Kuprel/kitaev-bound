import Kitaev.Stages.Skew
import Kitaev.Upper.Weight

/-!
# A translation invariant change of frame

The numerator of each translate has a four-site Gram certificate.
Use the zero generator on rings smaller than the local polynomial.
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

variable {i : ℤ} {x y : Register N}

def part (N : ℕ) [NeZero N] (i : ℤ) :=
  (shift N).t i (if 4 ≤ N then Formula.generator.op N 0 else 0)

def W (N : ℕ) [NeZero N] := (1/128:ℝ) • (shift N).S (part N 0)
def D (x : Register N) := x*W N-W N*x

theorem part_shift (k j : ℤ) : (shift N).t k (part N j) = part N (k+j) := by
  rw [part,part,Shift.add]

theorem part_even (i : ℤ) : EvenOp (part N i) := by
  apply EvenOp.shift
  split
  · obtain ⟨_,h,e⟩ := Formula.generator_properties
    have a := Formula.generator.parity (N:=N) 0 h
    rw [e,one_smul] at a
    exact a
  · exact Commute.zero_right _

theorem part_here (i : ℤ) : Within i (i+4) (part N i) := by
  have a : Within 0 4 (if 4 ≤ N then Formula.generator.op N 0 else 0) := by
    split
    · obtain ⟨w,h,e⟩ := Formula.generator_properties
      exact Formula.generator.here (n:=4) (by omega) h e
    · exact fun _ _ _ _ => Commute.zero_right _
  intro j g hg hh
  have b := a (-i+j) _ (hg.shift (-i)) (by
    intro k l u h
    apply hh (i+k) (by omega) (by omega)
    simpa only [add_neg_cancel_left] using h.add_left i)
  change g*_ = _*g
  simpa only [part,map_mul, Shift.add,add_neg_cancel,Shift.t0] using congrArg ((shift N).t i) b.eq

theorem part_skew (_hN : 2 < N) (i : ℤ) : star (part N i) = -part N i := by
  rw [part,← map_star]
  split
  · rename_i h
    rw [Formula.generator_skew h,map_neg]
  · simp

theorem part_size (_hN : 1 < N) (i : ℤ) : ‖part N i‖ ≤ 2832/125 := by
  rw [part,Shift.norm_t]
  split
  · rename_i h
    exact (Formula.generator_norm h).trans (by norm_num)
  · norm_num

theorem W_fixed (i : ℤ) : (shift N).t i (W N) = W N := by
  rw [W,Shift.t_real,Shift.t_S]

theorem W_skew (hN : 2 < N) : star (W N) = - W N := by
  rw [W,star_smul,star_trivial,Shift.S_star,part_skew hN]
  simp only [Shift.S,map_neg,sum_neg_distrib,smul_neg]

theorem D_sa (hN : 2 < N) (a : IsSelfAdjoint x) : IsSelfAdjoint (D x) := by
  simp only [isSelfAdjoint_iff,D,star_sub,star_mul,W_skew hN,a.star_eq,neg_mul,mul_neg]
  abel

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

end Rotor

end
end Theory.KitaevStrict.JW.Stages
