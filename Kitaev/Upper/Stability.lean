import Kitaev.Upper.Stretch
import Kitaev.Upper.Pointwise
import Kitaev.Upper.LongArc

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band
namespace JW
open Taper
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Small changes of parameter and the relative estimate on the transported Hamiltonian -/

def cost : ℝ := 725/10^10

theorem cost_pos : 0 < cost := by unfold cost;positivity

theorem norm_proj {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p)
    (hn : p ≠ 0) : ‖p‖ = 1 := by
  have e := norm_mul_le p p
  rw [pm hp] at e
  exact (pn hp).antisymm (by nlinarith [norm_pos_iff.mpr hn])

theorem P_ne : P N ≠ 0 := by
  intro h
  have e := congrArg (· * (p N).vac) h
  rw [P,add_mul,tqp,zero_add,pm (p N).vP_all,zero_mul] at e
  exact pne e

theorem size_ok (hN : 1073741824 ≤ N) : extent < N := by unfold extent;omega

theorem increment_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) {m : ℕ} (hm : radius ≤ m) :
    tail (m-1) (increment N s) ≤ cost*(radius:ℝ)^8/512/(m:ℝ)^8 := by
  obtain ⟨q,hq,eq⟩ := radius_scale hm
  have hp : 0 < q := one_pos.trans_le hq
  have e (t : ℝ) (ht : t ∈ Ι 0 s) :
      tail (m-1) (portion N t) ≤ gain*(2*(1/10^10/q^16)) := by
    rw [uIoc_of_le hs.1] at ht
    have a : t ∈ Icc 0 stepSize := ⟨ht.1.le,ht.2.trans hs.2⟩
    rw [portion,tail_smul gain_pos.le]
    exact mul_le_mul_of_nonneg_left (moved_square hN a hq eq (sample_mem a)) gain_pos.le
  have w := tail_interval (m-1) ((portion_cont hN).intervalIntegrable 0 s) e
  rw [sub_zero,abs_of_nonneg hs.1] at w
  have := gain_pos
  apply w.trans
  apply (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans
  rw [div_right_comm (cost*(radius:ℝ)^8), ← path_power eq]
  unfold gain stepSize cost
  field_simp
  norm_num

theorem stretch_pos (hs : 0 ≤ s) : 0 < stretch s := by
  have := gain_pos
  unfold stretch;positivity

theorem stretch_le (hs : s ∈ Icc 0 stepSize) : stretch s ≤ stretch stepSize :=
  add_le_add_right (mul_le_mul_of_nonneg_left hs.2 gain_pos.le) _

theorem offset_le (hs : s ∈ Icc 0 stepSize) : offset s ≤ offset stepSize := by
  have a := hs.1
  have b := gain_pos
  unfold offset
  gcongr <;> exact hs.2

theorem errorSite_le (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) {c : ℝ}
    (a : |c| ≤ gap/20) : errorSite N s c ≤ cost • (1:Register N) := by
  have nc : (1073741824:ℝ) ≤ N := by exact_mod_cast hN
  have v := increment_lower (size_ok hN) hs
  rw [errorSite]
  apply (sub_le_sub le_rfl v).trans
  rw [← sub_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have k : stretch s*c/N ≤ stretch stepSize*(gap/20)/1073741824 := by
    have := gap_pos
    have u := (stretch_pos hs.1).le
    have z := (stretch_pos step_pos.le).le
    have y := (mul_le_mul_of_nonneg_left ((le_abs_self c).trans a) u).trans
      (mul_le_mul_of_nonneg_right (stretch_le hs) (by positivity))
    apply (div_le_div_of_nonneg_right y (by positivity : 0 ≤ (N:ℝ))).trans
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) nc
  have p : 0 ≤ gain*5/(((extent:ℝ)+1)^2-4) := by norm_num [gain,extent]
  rw [neg_mul,sub_neg_eq_add]
  apply (add_le_add (add_le_add k (offset_le hs)) (mul_le_mul_of_nonneg_left hs.2 p)).trans
  norm_num [gap,stepSize,stretch,offset,extent,gain,cost]

theorem errorSite_trunc (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (c : ℝ) :
    (system (show 1 < N by omega)).Trunc (errorSite N s c) radius
      (cost*(radius:ℝ)^8/512) := by
  intro m hm
  have rn := radius_big
  obtain ⟨y,hy,sy,dy⟩ := self_closest (increment_sa (size_ok hN) s) (m-1)
  refine ⟨(stretch s*c/N+offset s) • (1:Register N) - y,
    ((IsSelfAdjoint.all _).smul (star_one _)).sub sy,?_,?_⟩
  · exact (System.Near.one.real _).sub (hy.near _ (by omega))
  · rw [errorSite,sub_sub_sub_cancel_left,norm_sub_rev]
    exact dy.trans (increment_tail (by omega) hs hm)

/-- A pointwise vacuum cancellation bounds the transported Hamiltonian
relative to the unperturbed one, leaving a uniform gap above the doublet. -/
theorem upgraded (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) {c : ℝ}
    (z : errorSite N s c * P N = 0) (a : |c| ≤ gap/20) :
    (41/4*gap) • (1-P N) ≤ moved N s - c • (1:Register N) := by
  have h : 2 < N := by omega
  let S := system (show 1 < N by omega)
  let fee := 37*(radius:ℝ)*cost
  have k : H N 0 - stretch s • (moved N s - c • (1:Register N)) ≤ fee • H N 0 := by
    have ref : (shift N).S (S.h0 0) * S.groundP = 0 := by
      rw [show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm]
      exact annihilate h
    have v := S.pointwise hN ref cost_pos.le radius_big (errorSite_sa (size_ok hN) s c) z
      (errorSite_le hN hs a) (errorSite_trunc hN hs c)
    rw [sum_errorSite h,show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm] at v
    exact v
  apply le_of_smul_le_smul_left _ (stretch_pos hs.1)
  rw [smul_smul]
  apply le_trans _ (sub_le_comm.mp k)
  have v := smul_le_smul_of_nonneg_left (reference_long hN)
    (show 0 ≤ 1-fee by norm_num [fee,radius,cost])
  rw [smul_smul,sub_smul,one_smul] at v
  have g : stretch s*(41/4*gap) ≤ (1-fee)*(119/1000) := by
    have := gap_pos
    apply (mul_le_mul_of_nonneg_right (stretch_le hs) (by positivity : 0 ≤ 41/4*gap)).trans
    norm_num [stretch,stepSize,gain,gap,fee,radius,cost]
  exact (smul_le_smul_of_nonneg_right g
    (proj (show 1 < N by omega)).one_sub.nonneg).trans v

end JW


end
end Theory.KitaevStrict
