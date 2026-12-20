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

/-- Extend the path past the parameter for ε = 10⁻⁶ to prove a strict inequality. -/
def stepSize : ℝ := 2/(10^6 - 3)
def cost : ℝ := 23/10^12
def radius : ℕ := 80000000

theorem radius_big : 65536 ≤ radius := by decide
theorem step_pos : 0 < stepSize := by norm_num [stepSize]
theorem step_le : stepSize ≤ 1 := by norm_num [stepSize]
theorem cost_pos : 0 < cost := by unfold cost;positivity

theorem short (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 1 := ⟨hs.1,hs.2.trans step_le⟩

theorem narrow (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 (1/96) :=
  ⟨hs.1,hs.2.trans (by norm_num [stepSize])⟩

theorem short_speed (hs : s ∈ Icc 0 stepSize) : speed*s ≤ 25 := by
  apply (mul_le_mul_of_nonneg_left hs.2 speed_pos.le).trans
  norm_num [speed,timeScale,stepSize]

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

theorem short_sample (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 (1/10000) :=
  ⟨hs.1,hs.2.trans (by norm_num [stepSize])⟩

theorem size_ok (hN : 1073741824 ≤ N) : extent < N := by unfold extent;omega

def flowBudget : ℝ := gain * (48 * weight.w extent * expansion)

theorem flow_pos : 0 < flowBudget := by
  have := gain_pos
  have := weight.pos extent
  unfold flowBudget expansion
  positivity

theorem increment_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (m : ℕ) :
    tail m (increment N s) ≤ flowBudget/weight.w (m+1)*s := by
  have e (t : ℝ) (ht : t ∈ Ι 0 s) : tail m (portion N t) ≤ flowBudget/weight.w (m+1) := by
    rw [uIoc_of_le hs.1] at ht
    rw [le_div_iff₀ (weight.pos _)]
    have a : t ∈ Icc 0 stepSize := ⟨ht.1.le,ht.2.trans hs.2⟩
    have b := weight_local hN (narrow a) extent_big (sample_mem (short_sample a))
    have z := propagate_adjoint speed_pos.le (path hN)
      (fun _ hy => generator_rate hN ⟨hy.1,hy.2.trans (narrow a).2⟩) b a.1
    have d := z.mono (mul_le_mul_of_nonneg_left (exp_budget (short_speed a))
      (mul_nonneg (by norm_num) (weight.pos _).le))
    exact (d.scale_by gain_pos.le).2 _
  simpa only [increment,sub_zero,abs_of_nonneg hs.1] using
    tail_interval m ((portion_cont hN).intervalIntegrable 0 s) e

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
    (a : |c| ≤ gap/2) : errorSite N s c ≤ cost • (1:Register N) := by
  have nc : (1073741824:ℝ) ≤ N := by exact_mod_cast hN
  have v := increment_lower (size_ok hN) (short_sample hs)
  rw [errorSite]
  apply (sub_le_sub le_rfl v).trans
  rw [← sub_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have k : stretch s*c/N ≤ stretch stepSize*(gap/2)/1073741824 := by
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

theorem reciprocal_weight {m : ℕ} (hm : 1 ≤ m) :
    (4*expansion)/weight.w (m-1+1) ≤ (4*expansion)*scale^14/(m:ℝ)^14 := by
  have := scale_pos
  have hh : 0 ≤ expansion := by unfold expansion;positivity
  rw [Nat.sub_add_cancel hm]
  change ((4*expansion):ℝ)/(1+(m:ℝ)/scale)^14 ≤ _
  calc
    _ ≤ (4*expansion)/((m:ℝ)/scale)^14 := by gcongr;linarith
    _ = _ := by rw [div_pow,div_div_eq_mul_div]

theorem eighth_moment {m : ℕ} (hm : radius ≤ m) :
    ((m:ℝ)/radius)^8 * weight.w radius ≤ weight.w m := by
  let u := (m:ℝ)/radius-1
  have r : (0:ℝ) < radius := by norm_num [radius]
  have hu : 0 ≤ u := sub_nonneg.mpr ((one_le_div r).mpr (by exact_mod_cast hm))
  have q : (1+u)^4 ≤ (1+4/7*u)^7 := by
    rw [← sub_nonneg]
    ring_nf
    positivity
  have b : (1+u)^8 ≤ (1+4/7*u)^14 := by
    rw [show (8:ℕ)=4*2 by decide,show (14:ℕ)=7*2 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) q _
  have t : 1+u=(m:ℝ)/radius := by unfold u;ring
  rw [t] at b
  apply (mul_le_mul_of_nonneg_right b (weight.pos radius).le).trans
  change _ * (1+(radius:ℝ)/scale)^14 ≤ (1+(m:ℝ)/scale)^14
  rw [← mul_pow]
  have := scale_pos
  apply pow_le_pow_left₀ (by positivity)
  have a : (radius:ℝ) ≤ m := by exact_mod_cast hm
  norm_num [u,scale,reach,radius] at a ⊢
  linarith [show (80000000:ℝ) ≤ m by exact_mod_cast a]

theorem tail_budget {m : ℕ} (hm : radius ≤ m) (hs : s ∈ Icc 0 stepSize) :
    flowBudget/weight.w (m-1+1)*s ≤ cost*(radius:ℝ)^8/512/(m:ℝ)^8 := by
  have rn := radius_big
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have r : (0:ℝ) < radius := by norm_num [radius]
  have k := weight.pos radius
  have h := (weight.pos m)
  have d : (flowBudget:ℝ) * stepSize ≤ cost/512 * weight.w radius := by
    norm_num [stepSize,cost,weight,scale,reach,radius,flowBudget,expansion,gain,extent]
  rw [Nat.sub_add_cancel (by omega),div_mul_eq_mul_div,div_le_iff₀ h]
  apply (mul_le_mul_of_nonneg_left hs.2 flow_pos.le).trans
  apply d.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (eighth_moment hm) (by have := cost_pos; positivity))
  field_simp
  exact le_rfl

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
    exact dy.trans ((increment_tail (by omega) hs (m-1)).trans (tail_budget hm hs))

/-- A pointwise vacuum cancellation bounds the transported Hamiltonian
relative to the unperturbed one, leaving a uniform gap above the doublet. -/
theorem upgraded (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) {c : ℝ}
    (z : errorSite N s c * P N = 0) (a : |c| ≤ gap/2) :
    (23/2*gap) • (1-P N) ≤ moved N s - c • (1:Register N) := by
  have h : 2 < N := by omega
  let S := system (show 1 < N by omega)
  let fee := 128*(radius:ℝ)*cost
  have k : H N 0 - stretch s • (moved N s - c • (1:Register N)) ≤ fee • H N 0 := by
    have ref : (shift N).S (S.h0 0) * S.groundP = 0 := by
      rw [show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm]
      exact annihilate h
    have v := S.pointwise (by omega) ref cost_pos.le radius_big (errorSite_sa (size_ok hN) s c) z
      (errorSite_le hN hs a) (errorSite_trunc hN hs c)
    rw [sum_errorSite h,show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm] at v
    exact v
  apply le_of_smul_le_smul_left _ (stretch_pos hs.1)
  rw [smul_smul]
  apply le_trans _ (sub_le_comm.mp k)
  have v := smul_le_smul_of_nonneg_left (reference_long (N:=N) (by omega))
    (show 0 ≤ 1-fee by norm_num [fee,radius,cost])
  rw [smul_smul,sub_smul,one_smul] at v
  have g : stretch s*(23/2*gap) ≤ (1-fee)*(1/30) := by
    have := gap_pos
    apply (mul_le_mul_of_nonneg_right (stretch_le hs) (by positivity : 0 ≤ 23/2*gap)).trans
    norm_num [stretch,stepSize,gain,gap,fee,radius,cost]
  exact (smul_le_smul_of_nonneg_right g
    (proj (show 1 < N by omega)).one_sub.nonneg).trans v

end JW




end
end Theory.KitaevStrict
