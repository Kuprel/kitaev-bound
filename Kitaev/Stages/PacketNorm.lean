import Kitaev.Stages.CurrentPath

/-!
# Converting a pair of positive local matrices to a bound on the drive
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

namespace Feed
open Formula

omit [NeZero N] in
theorem symmetric_bound {x : Register N} {a : ℝ} (ha : 0 ≤ a)
    (l : 0 ≤ a • (1:Register N) + x) (r : 0 ≤ a • (1:Register N) - x) :
    IsSelfAdjoint x ∧ ‖x‖ ≤ a := by
  have h : IsSelfAdjoint x := by
    have e := (IsSelfAdjoint.of_nonneg l).sub ((IsSelfAdjoint.all a).smul (IsSelfAdjoint.one _))
    rwa [add_sub_cancel_left] at e
  refine ⟨h,?_⟩
  have d : Commute (a • (1:Register N) - x) (a • (1:Register N) + x) :=
    ((Commute.one_left _).smul_left _).sub_left
      (((Commute.one_right x).smul_right _).add_right (Commute.refl x))
  have t := d.mul_nonneg r l
  rw [sub_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,
    mul_smul_comm,mul_one,smul_smul,add_comm (a • x),add_sub_add_right_eq_sub] at t
  have g : star x*x ≤ a^2 • (1:Register N) := by
    rw [h.star_eq,pow_two]
    exact sub_nonneg.mp t
  have b := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg a)
      (star_mul_self_nonneg x)).mpr (by rw [Algebra.algebraMap_eq_smul_one];exact g)
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

theorem packet_sa_of (hn : 9 ≤ N) (h : IsSelfAdjoint (current.op N 0)) (s : ℝ) :
    IsSelfAdjoint (packet N s) := by
  rw [packet,if_pos hn]
  apply (IsSelfAdjoint.all _).smul
  apply IsSelfAdjoint.map
  exact (((IsSelfAdjoint.all _).smul h).add
    ((IsSelfAdjoint.all _).smul (fixed_sa hn))).add ((IsSelfAdjoint.all _).smul (linear_sa hn))

theorem packet_norm_of (hn : 9 ≤ N) (h : ‖current.op N 0‖ ≤ 27156480) (s : ℝ) :
    ‖packet N s‖ ≤ 203/800 := by
  have f : ‖shortFixed.op N 0‖ ≤ 1364 :=
    (shortFixed.size _).trans (by exact_mod_cast shortFixed_prop.2.2.2)
  have v : ‖shortLinear.op N 0‖ ≤ 776 :=
    (shortLinear.size _).trans (by exact_mod_cast shortLinear_prop.2.2.2)
  have a : 0 ≤ clip s := le_min (by norm_num) (abs_nonneg _)
  have b : clip s ≤ 1/620 := min_le_left _ _
  have c : clip s*(1+5/3*clip s) ≤ 1/620*(1+5/3*(1/620)) :=
    mul_le_mul b (by linarith) (by positivity) (by norm_num)
  rw [packet,if_pos hn,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),Shift.norm_t,raw]
  have h1 : ‖(1/122880000:ℝ) • current.op N 0‖ ≤ 221/1000 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  have h2 : ‖(5/3*clip s/1024) • shortFixed.op N 0‖ ≤ (5/3*(1/620)/1024)*1364 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) f (norm_nonneg _) (by norm_num)
  have h3 : ‖(clip s*(1+5/3*clip s)/512) • shortLinear.op N 0‖ ≤
      (1/620*(1+5/3*(1/620))/512)*776 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) v (norm_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) (by norm_num : (0:ℝ) ≤ 10/9)).trans
  norm_num

end Feed
end Rotor
end
end Theory.KitaevStrict.JW.Stages
