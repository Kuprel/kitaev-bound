import Kitaev.Stages.PacketNorm
import Kitaev.Stages.RotorHiFeed
import Kitaev.Stages.RotorLoFeed

/-! The two signed nine-site certificates control the local transport term. -/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

namespace Feed
open Formula

theorem current_bound (hn : 9 ≤ N) :
    IsSelfAdjoint (current.op N 0) ∧ ‖current.op N 0‖ ≤ 27156480 := by
  apply symmetric_bound (by norm_num)
  · have a := positiveLoFeed hn
    simpa only [testLoFeed,op,one_smul,← Int.cast_smul_eq_zsmul ℝ,Int.cast_one,Int.cast_ofNat] using a
  · have a := positiveHiFeed hn
    simpa only [testHiFeed,op,neg_smul,one_smul,← Int.cast_smul_eq_zsmul ℝ,
      Int.cast_neg,Int.cast_one,Int.cast_ofNat,sub_eq_add_neg] using a

theorem packet_sa (s : ℝ) : IsSelfAdjoint (packet N s) := by
  by_cases h : 9 ≤ N
  · exact packet_sa_of h (current_bound h).1 s
  · rw [packet,if_neg h]
    exact IsSelfAdjoint.zero _

theorem packet_norm (s : ℝ) : ‖packet N s‖ ≤ 203/800 := by
  by_cases h : 9 ≤ N
  · exact packet_norm_of h (current_bound h).2 s
  · rw [packet,if_neg h,norm_zero]
    norm_num

end Feed
end Rotor
end
end Theory.KitaevStrict.JW.Stages
