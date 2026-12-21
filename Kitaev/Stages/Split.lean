import Kitaev.Stages.Blocks

/-!
# A relative estimate at four radii

Most of the upper bound is supported on the excited sector of the
smaller interval. The final leakage is charged on a larger interval.
The residual is estimated using the pointwise summation theorem.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {N : ℕ} [NeZero N] {T : Shift N A}

theorem affine_block (S : System T) (large : 512 < N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {r : ℕ} (hr : 2500 ≤ r) (hn : 2*r+256 < N) :
    T.S (S.D (-(r:ℤ)) (2*r)) ≤ (323/10*(r:ℝ)+2051) • T.S (S.h0 0) := by
  have h := S.block_cost (2*r) (by omega) hn
  have m := S.near_defect (w:=2*r)
  have f := S.relative large ann (D:=(1/2)^25) (by positivity) (r:=4*r) (by omega)
    (S.defect_self _) (S.defect_sum _) (S.defect_norm _ hn)
    (fun n h => ⟨_,S.defect_self _,m.mono (by omega) (by omega),
      by rw [sub_self,norm_zero]; positivity⟩)
  rw [S.d_sum]
  apply (h.trans (add_le_add f le_rfl)).trans
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ (T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _)))
  have a : (2500:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

set_option maxHeartbeats 550000 in
theorem split_bound (S : System T) (large : 1073741824 ≤ N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {D a : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a)
    {r s t z : ℕ} (hr : 2500 ≤ r) (hs : r ≤ s) (ht : s ≤ t) (hz : t ≤ z)
    (hu : z ≤ 2700000) (eq : z = 3*r+4096)
    (ms : (s:ℝ) ≤ r+1170*a+1) (mt : (t:ℝ) ≤ r+2925*a+1)
    {y : A} (hy : IsSelfAdjoint y) (kill : y*S.groundP = 0)
    (ny : y ≤ (742694/10^6*D) • S.D (-(r:ℤ)) (2*r) +
        (244509/10^6*D) • S.D (-(s:ℤ)) (2*s) +
        (32165/10^6*D) • S.D (-(t:ℤ)) (2*t) + (3675/10^6*D) • (1:A))
    (tr : S.Trunc y z (D*(z:ℝ)^8/10200)) :
    T.S y ≤ ((33370/1000*(r:ℝ)+2714+12280*a) * D) • T.S (S.h0 0) := by
  have pos : 0 ≤ T.S (S.h0 0) := T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _))
  obtain ⟨x,hx,hnear,he⟩ := tr z le_rfl
  have hr' : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have err : ‖x-y‖ ≤ D/10200 := he.trans (by field_simp; exact le_rfl)
  let F := S.D (-(r:ℤ)) (2*r)
  let G := S.D (-(s:ℤ)) (2*s)
  let H := S.D (-(t:ℤ)) (2*t)
  have hf : IsStarProjection F := S.dP _ (by omega)
  have hg : IsStarProjection G := S.dP _ (by omega)
  have hh : IsStarProjection H := S.dP _ (by omega)
  have nx : x ≤ (742694/10^6*D) • F + (244509/10^6*D) • G +
      (32165/10^6*D) • H + (3675/10^6*D+D/10200) • (1:A) := by
    have b := add_le_add ny (leR (hx.sub hy) err)
    rw [add_sub_cancel,add_assoc,← add_smul] at b
    exact b
  let E := S.D (-(z:ℕ):ℤ) (2*(z))
  let v := E*x*E
  have hp : IsStarProjection E := S.dP _ (by omega)
  have vs : IsSelfAdjoint v := by
    rw [isSelfAdjoint_iff,show v = E*x*E from rfl,star_mul,star_mul,ps hp,hx.star_eq,mul_assoc]
  have vz : v*S.groundP = 0 := by
    unfold v E
    rw [mul_assoc,S.kill _ (by omega),mul_zero]
  have vk : S.Near (-(2*z:ℕ):ℤ) (2*(2*z)) v := by
    have e : S.Near (-(2*z:ℕ):ℤ) (2*(2*z)) E := S.near_D (by omega) (by omega)
    exact (e.mul (hnear.mono (by omega) (by omega))).mul e
  have a : S.Trunc (y-v) (2*z) (4*D/10200 * (↑(2*z):ℝ)^8/512) := by
    intro m hm
    obtain ⟨w,sz,kz,bz⟩ := tr m (by omega)
    refine ⟨w-v,sz.sub vs,kz.sub (vk.mono (by omega) (by omega)),?_⟩
    rw [sub_sub_sub_cancel_right]
    apply bz.trans (div_le_div_of_nonneg_right _ (by positivity))
    push_cast
    linarith [show 0 ≤ D*(z:ℝ)^8 by positivity]
  have vb : ‖y-v‖ ≤ 4*D/10200 :=
    (S.pin_error (by omega) hx hnear kill err).trans (by linarith)
  have hrec := S.pointwise_sharp large ann (D:=4*D/10200) (by positivity) (r:=2*z) (by omega)
    (hy.sub vs) (by rw [sub_mul,kill,vz,sub_self]) (leR (hy.sub vs) vb) a
  have inc : F ≤ E := S.d_le (by omega) (by omega) (by omega)
  have ing : G ≤ E := S.d_le (by omega) (by omega) (by omega)
  have inh : H ≤ E := S.d_le (by omega) (by omega) (by omega)
  have xl := star_left_conjugate_le_conjugate nx E
  simp only [ps hp,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,
    pmR hf hp inc,pmL hf hp inc,pmR hg hp ing,pmL hg hp ing,pmR hh hp inh,pmL hh hp inh,pm hp] at xl
  have cl := T.S_mono xl
  simp only [T.S_add,T.S_real] at cl
  have l := smul_le_smul_of_nonneg_left (affine_block S (by omega) ann hr (by omega))
    (by positivity : 0 ≤ 742694/10^6*D)
  have m := smul_le_smul_of_nonneg_left (affine_block S (r:=s) (by omega) ann (by omega) (by omega))
    (by positivity : 0 ≤ 244509/10^6*D)
  have n := smul_le_smul_of_nonneg_left (affine_block S (r:=t) (by omega) ann (by omega) (by omega))
    (by positivity : 0 ≤ 32165/10^6*D)
  have far := smul_le_smul_of_nonneg_left (affine_block S (r:=z) (by omega) ann
    (by omega) (by omega)) (by positivity : 0 ≤ 3675/10^6*D + D/10200)
  have step := cl.trans (add_le_add (add_le_add (add_le_add l m) n) far)
  rw [T.S_sub] at hrec
  apply (sub_le_iff_le_add.mp hrec).trans
  apply (add_le_add le_rfl step).trans
  simp only [smul_smul,← add_smul]
  apply smul_le_smul_of_nonneg_right _ pos
  rw [eq]
  push_cast
  linarith only [show 0 ≤ (r:ℝ)*D by positivity,hd,mul_nonneg ha hd,
    mul_le_mul_of_nonneg_right ms hd,mul_le_mul_of_nonneg_right mt hd]

end
end Theory.KitaevStrict.JW.Stages
