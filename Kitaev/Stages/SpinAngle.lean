import Kitaev.Stages.CurrentPath
import Kitaev.Stages.AngleIdentity
import Kitaev.Stages.AnglePositive

/-!
# The difference of the two angles

A translated difference gives the six-site representative the same
periodic sum. A bound on its square controls its operator norm.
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

open Formula

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

theorem angle_size (hN : 9 ≤ N) : ‖shortAngle.op N 0‖ ≤ 724 := by
  let y := shortAngle.op N 0
  have h : 0 ≤ (524176:ℝ) • (1:Register N) + y*y := by
    have t := angle_positive (show 6 ≤ N by omega)
    rw [← square_angle_eq hN] at t
    norm_num only [squareExpr,op,← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat] at t
    exact t
  have f : star y * y ≤ ((724:ℝ)^2) • (1:Register N) := by
    rw [show star y = -y from shortAngle_skew hN,neg_mul,show (724:ℝ)^2 = 524176 by norm_num]
    exact neg_le_iff_add_nonneg.mpr h
  have b := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg (724:ℝ))
      (star_mul_self_nonneg y)).mpr (by rw [Algebra.algebraMap_eq_smul_one];exact f)
  rw [CStarRing.norm_star_mul_self] at b
  change ‖y‖ ≤ 724
  nlinarith

def piece (N : ℕ) [NeZero N] : Register N :=
  if 9 ≤ N then (-Complex.I) • ((1/4096:ℝ) • (shift N).t (-3) (shortAngle.op N 0)) else 0

theorem piece_sa (_hn : 2 < N) : IsSelfAdjoint (piece N) := by
  unfold piece
  split
  · rename_i hn
    rw [isSelfAdjoint_iff,star_smul,star_smul,← map_star,shortAngle_skew hn,map_neg]
    simp
  · exact IsSelfAdjoint.zero _

theorem piece_even : EvenOp (piece N) := by
  unfold piece
  split
  · obtain ⟨_,h,e⟩ := shortAngle_prop
    exact (((Feed.even h e).shift _).smul_right _).smul_right _
  · exact Commute.zero_right _

theorem piece_off : Off 0 4 (piece N) := by
  unfold piece
  split
  · obtain ⟨w,h,e⟩ := shortAngle_prop
    have t := Feed.translated (shortAngle.here (N:=N) (a:=0) (n:=6) (by omega) h e) (-3)
    intro i g hg hi
    exact (((t.off (by omega) (by omega) i g hg hi).smul_right _).smul_right _)
  · exact fun _ _ _ _ => Commute.zero_right _

theorem piece_bound (_hn : 1 < N) : ‖piece N‖ ≤ 177/1000 := by
  unfold piece
  split
  · rename_i hn
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num),Shift.norm_t]
    linarith [angle_size hn]
  · norm_num

theorem piece_sum (hn : 9 ≤ N) : (shift N).S (piece N) = angle N - Feed.angle N := by
  have c (x : Register N) : (shift N).S ((-Complex.I) • x) = (-Complex.I) • (shift N).S x := by
    simp [Shift.S,Finset.smul_sum]
  rw [piece,if_pos hn,c,Shift.S_real,Shift.S_t,← plain_angle_eq hn,plainAngle,op,
    Shift.S_add,total_balance,add_zero,op_diff,Shift.S_sub,Formula.scalar,
    Formula.scalar,Formula.identified (by omega),Feed.identified (by omega),
    angle,W,Feed.angle,Feed.W,← smul_sub]
  congr 1
  push_cast
  module

theorem angle_even : EvenOp (angle N) := by
  rw [angle,W,Shift.S]
  apply Commute.smul_right
  apply Commute.smul_right
  apply Commute.sum_right
  exact fun i _ => EvenOp.shift (part_even _) i

end Rotor
end
end Theory.KitaevStrict.JW.Stages
