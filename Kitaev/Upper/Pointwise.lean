import Kitaev.Upper.RelativeBound
import Kitaev.Upper.LongArc

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section


/-! ### Relative estimates for a density annihilating the ground space pointwise -/


variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

variable [NeZero N]
namespace System

variable (S : System T)

theorem short_block (large : 512 < N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {r : ℕ} (hr : 8000 ≤ r) (hn : 2*r+256 < N) :
    T.S (S.D (-(r:ℤ)) (2*r)) ≤ (3281/100*(r:ℝ)) • T.S (S.h0 0) := by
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
  have a : (8000:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

/-- Orthogonality after removing the second vacuum improves the
triangle inequality on a long block. -/
theorem almost_orthogonal {p q x : A} {c d : ℝ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hc : 0 ≤ c)
    (e : p*q*p = c • p) (hu : c ≤ 1/1024)
    (a : ‖x*p‖ ≤ d) (b : ‖x*q‖ ≤ d) :
    ‖x * unionP p q c‖ ≤ 3/2*d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans b
  have hqp : ‖q*p‖ ≤ 1/32 := by
    rw [← norm_star,star_mul,ps hp,ps hq]
    exact pqp_norm hp hq e hc (by linarith) (by norm_num)
  let y := x*(1-q)*p
  have hy : ‖y‖ ≤ 33/32*d := by
    have z := (norm_mul_le (x*q) (q*p)).trans (mul_le_mul b hqp (norm_nonneg _) hd)
    rw [← mul_assoc,mul_assoc x q q,pm hq] at z
    unfold y
    rw [mul_sub,mul_one,sub_mul]
    exact (norm_sub_le ..).trans ((add_le_add a z).trans (by linarith))
  have inv : ‖(1-c)⁻¹‖ ≤ 33/32 := by
    have h : 0 < 1-c := by linarith
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_le_iff_one_le_mul₀ h]
    linarith
  have proj := u_proj hp hq e (by linarith)
  have id : x*unionP p q c * star (x*unionP p q c) =
      x*q*star (x*q) + (1-c)⁻¹ • (y*star y) := by
    rw [star_mul,ps proj,← mul_assoc,mul_assoc x,pm proj,unionP,mul_add,
      mul_smul_comm,add_mul,smul_mul_assoc,star_mul,ps hq,← mul_assoc (x*q),mul_assoc x q q,pm hq]
    unfold y
    simp only [star_mul,ps hp,ps hq.one_sub,← mul_assoc]
    rw [mul_assoc _ p p,pm hp]
  have k : ‖x*unionP p q c‖ * ‖x*unionP p q c‖ ≤
      d*d + 33/32*((33/32*d)*(33/32*d)) := by
    rw [← CStarRing.norm_self_mul_star,id]
    apply (norm_add_le ..).trans
    rw [norm_smul,CStarRing.norm_self_mul_star,CStarRing.norm_self_mul_star]
    gcongr
  nlinarith [norm_nonneg (x*unionP p q c)]

theorem pin_error {r : ℕ} (hr : 5 ≤ r) {x y : A}
    (hs : IsSelfAdjoint x) (hl : S.Near (-r:ℤ) (2*r) x)
    (hy : y*S.groundP = 0) {d : ℝ} (h : ‖x-y‖ ≤ d) :
    ‖y - S.D (-r:ℤ) (2*r) * x * S.D (-r:ℤ) (2*r)‖ ≤ 4*d := by
  have b (p : A) (hp : IsStarProjection p) (k : p ≤ S.groundP) : ‖x*p‖ ≤ d := by
    have z : y*p=0 := by
      rw [← pmR hp S.gp k,← mul_assoc,hy,zero_mul]
    simpa only [sub_mul,z,sub_zero] using (mul_pn (x-y) hp).trans h
  have zq : S.q.vac * S.p.vac = 0 := by
    simpa only [star_mul, ps S.p.vP_all, ps S.q.vP_all, star_zero] using congrArg star S.twist
  have z : ‖x*S.p.V (-r:ℤ) (2*r+1)‖ ≤ d := by
    have k : S.Near (-r:ℤ) (2*r+1) x := hl.mono le_rfl (by omega)
    exact (S.fz.to_vac k.z).trans (b _ S.p.vP_all
      (same_le S.p.vP_all S.gp (by rw [Pair.groundP,mul_add,S.twist,pm S.p.vP_all,zero_add])))
  have q : ‖x*S.q.V (-r:ℤ) (2*r)‖ ≤ d :=
    (S.fx.to_vac hl.X).trans (b _ S.q.vP_all
      (same_le S.q.vP_all S.gp (by rw [Pair.groundP,mul_add,zq,pm S.q.vP_all,add_zero])))
  let W := S.W (-r:ℤ) (2*r)
  have a : ‖x*W‖ ≤ 3/2*d :=
    almost_orthogonal (S.p.vP ..) (S.q.vP ..) (Pair.ov0 _ _) (S.pinch_all ..)
      ((Pair.overlap_le (by omega : 10 ≤ 2*r)).trans (by norm_num)) z q
  have hW : star W = W := ps (S.wP _ (by omega))
  have e : ‖W*x‖ = ‖x*W‖ := by simpa only [star_mul,hW,hs.star_eq] using norm_star (x*W)
  apply (norm_sub_le_norm_sub_add_norm_sub y x _).trans
  rw [norm_sub_rev y x]
  have id : x-S.D (-r:ℤ) (2*r)*x*S.D (-r:ℤ) (2*r) =
      W*x+(1-W)*(x*W) := by
    change x-(1-W)*x*(1-W) = _
    noncomm_ring
  rw [id]
  have hw : IsStarProjection W := S.wP _ (by omega)
  exact (add_le_add h ((norm_add_le ..).trans (add_le_add
    (e.le.trans a) ((pn_mul hw.one_sub _).trans a)))).trans (by linarith)


/-- Given a one-sided bound and cancellation on both vacua, projection
at successive radii gives a relative bound with no loss of a power of the radius. -/
theorem pointwise_sharp (large : 1073741824 ≤ N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 8000 ≤ r) {y : A}
    (hs : IsSelfAdjoint y) (hy : y*S.groundP = 0) (ny : y ≤ D • (1:A))
    (ha : S.Trunc y r (D*(r:ℝ)^8/512)) :
    T.S y ≤ ((167/5:ℝ) * (r:ℝ) * D) • T.S (S.h0 0) := by
  have pos : 0 ≤ T.S (S.h0 0) := T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _))
  by_cases hN : N ≤ 2*r+256
  · have hz : T.S y * S.groundP = 0 := by
      rw [Shift.S, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [← S.g_shift i, ← map_mul, hy, map_zero]
    have p : T.S y * (1-S.groundP) = T.S y := by rw [mul_sub,mul_one,hz,sub_zero]
    have k : IsSelfAdjoint (T.S y) := by
      rw [isSelfAdjoint_iff,Shift.S,star_sum]
      exact Finset.sum_congr rfl fun j _ => (hs.map _).star_eq
    have kk := T.S_mono ny
    rw [T.S_real,T.S_one,smul_smul,mul_comm D] at kk
    have u : (1-S.groundP) * T.S y = T.S y := by
      simpa only [star_mul,ps S.gp.one_sub,k.star_eq] using congrArg star p
    have b := star_left_conjugate_le_conjugate kk (1-S.groundP)
    rw [ps S.gp.one_sub,u,p,mul_smul_comm,mul_one,smul_mul_assoc,pm S.gp.one_sub] at b
    have q := smul_le_smul_of_nonneg_left (S.ring_gap_long large ann)
      (show 0 ≤ 1000000/123874*(N:ℝ)*D by positivity)
    rw [smul_smul,show 1000000/123874*(N:ℝ)*D*(123874/1000000)=N*D by ring] at q
    apply (b.trans q).trans
    have c : 10*(N:ℝ) ≤ 21*r := by exact_mod_cast (by omega : 10*N ≤ 21*r)
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α:=ℝ) r]) hd) pos
  obtain ⟨x,hx,hnear,he⟩ := ha r le_rfl
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have err : ‖x-y‖ ≤ D/512 := he.trans (by field_simp; exact le_rfl)
  have nx : x ≤ (513/512 * D) • (1:A) := by
    have z := add_le_add (leR (hx.sub hs) err) ny
    rw [sub_add_cancel,← add_smul] at z
    exact z.trans (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
  let E := S.D (-r:ℤ) (2*r)
  let v := E*x*E
  have hp : IsStarProjection E := S.dP _ (by omega)
  have vs : IsSelfAdjoint v := by
    rw [isSelfAdjoint_iff,show v = E*x*E from rfl,star_mul,star_mul,ps hp,hx.star_eq,mul_assoc]
  have vz : v*S.groundP = 0 := by
    unfold v E
    rw [mul_assoc,S.kill _ (by omega),mul_zero]
  have vk : S.Near (-(2*r:ℕ):ℤ) (2*(2*r)) v := by
    have e : S.Near (-(2*r:ℕ):ℤ) (2*(2*r)) E := S.near_D (by omega) (by omega)
    exact (e.mul (hnear.mono (by omega) (by omega))).mul e
  have a : S.Trunc (y-v) (2*r) (4*D/512 * (↑(2*r):ℝ)^8/512) := by
    intro m hm
    obtain ⟨z,sz,kz,bz⟩ := ha m (by omega)
    refine ⟨z-v,sz.sub vs,kz.sub (vk.mono (by omega) (by omega)),?_⟩
    rw [sub_sub_sub_cancel_right]
    apply bz.trans (div_le_div_of_nonneg_right _ (by positivity))
    push_cast
    linarith [show 0 ≤ D*(r:ℝ)^8 by positivity]
  have vb : ‖y-v‖ ≤ 4*D/512 :=
    (S.pin_error (by omega) hx hnear hy err).trans (by linarith)
  have hrec := pointwise_sharp large ann (D:=4*D/512) (by positivity) (r:=2*r) (by omega)
    (hs.sub vs) (by rw [sub_mul,hy,vz,sub_self]) (leR (hs.sub vs) vb) a
  have xl := star_left_conjugate_le_conjugate nx E
  rw [ps hp,mul_smul_comm,mul_one,smul_mul_assoc,pm hp] at xl
  have cl := T.S_mono xl
  rw [T.S_real] at cl
  have step := cl.trans (smul_le_smul_of_nonneg_left (S.short_block (by omega) ann hr (by omega))
    (by positivity : 0 ≤ 513/512*D))
  rw [T.S_sub] at hrec
  apply (sub_le_iff_le_add.mp hrec).trans
  apply (add_le_add le_rfl step).trans
  rw [smul_smul,← add_smul]
  apply smul_le_smul_of_nonneg_right _ pos
  push_cast
  linarith [show 0 ≤ (r:ℝ)*D by positivity]
termination_by N-r
decreasing_by omega

theorem pointwise (large : 1073741824 ≤ N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 65536 ≤ r) {y : A}
    (hs : IsSelfAdjoint y) (hy : y*S.groundP = 0) (ny : y ≤ D • (1:A))
    (ha : S.Trunc y r (D*(r:ℝ)^8/512)) :
    T.S y ≤ (37 * (r:ℝ) * D) • T.S (S.h0 0) := by
  apply (S.pointwise_sharp large ann hd (by omega : 8000 ≤ r) hs hy ny ha).trans
  exact smul_le_smul_of_nonneg_right (by gcongr; norm_num)
    (T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _)))

end System


end
end Theory.KitaevStrict
