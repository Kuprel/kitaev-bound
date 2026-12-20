import Kitaev.Upper.RelativeBound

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
    {r : ℕ} (hr : 65536 ≤ r) (hn : 2*r+256 < N) :
    T.S (S.D (-(r:ℤ)) (2*r)) ≤ (118*(r:ℝ)) • T.S (S.h0 0) := by
  have h := S.block_cost (2*r) (by omega) hn
  have m := S.near_defect (w:=2*r)
  have f := S.relative large ann (D:=(1/2)^54) (by positivity) (r:=4*r) (by omega)
    (S.defect_self _) (S.defect_sum _) (S.defect_norm _ hn)
    (fun n h => ⟨_,S.defect_self _,m.mono (by omega) (by omega),
      by rw [sub_self,norm_zero]; positivity⟩)
  rw [S.d_sum]
  apply (h.trans (add_le_add f le_rfl)).trans
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ (T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _)))
  have a : (65536:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

theorem pin_error {r : ℕ} (hr : 1 ≤ r) {x y : A}
    (hs : IsSelfAdjoint x) (hl : S.Near (-r:ℤ) (2*r) x)
    (hy : y*S.groundP = 0) {d : ℝ} (h : ‖x-y‖ ≤ d) :
    ‖y - S.D (-r:ℤ) (2*r) * x * S.D (-r:ℤ) (2*r)‖ ≤ 11*d := by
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
  have a : ‖x*W‖ ≤ 5*d := u_small (S.q.vP ..) (Pair.ov0 _ _)
    (Pair.ov1 _ (by omega)) z q (S.p.vP ..)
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
theorem pointwise (large : 512 < N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 65536 ≤ r) {y : A}
    (hs : IsSelfAdjoint y) (hy : y*S.groundP = 0) (ny : y ≤ D • (1:A))
    (ha : S.Trunc y r (D*(r:ℝ)^8/512)) :
    T.S y ≤ (128 * (r:ℝ) * D) • T.S (S.h0 0) := by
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
    have q := smul_le_smul_of_nonneg_left (S.ring_gap large ann)
      (show 0 ≤ 60*(N:ℝ)*D by positivity)
    rw [smul_smul,show 60*(N:ℝ)*D*(1/60)=N*D by ring] at q
    apply (b.trans q).trans
    have c : 10*(N:ℝ) ≤ 21*r := by exact_mod_cast (by omega : 10*N ≤ 21*r)
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α:=ℝ) r]) hd) pos
  obtain ⟨x,hx,hnear,he⟩ := ha r le_rfl
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have err : ‖x-y‖ ≤ D/512 := he.trans (by field_simp; exact le_rfl)
  have nx : x ≤ (101/100 * D) • (1:A) := by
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
  have a : S.Trunc (y-v) (2*r) (D/32 * (↑(2*r):ℝ)^8/512) := by
    intro m hm
    obtain ⟨z,sz,kz,bz⟩ := ha m (by omega)
    refine ⟨z-v,sz.sub vs,kz.sub (vk.mono (by omega) (by omega)),?_⟩
    rw [sub_sub_sub_cancel_right]
    apply bz.trans (div_le_div_of_nonneg_right _ (by positivity))
    push_cast
    linarith [show 0 ≤ D*(r:ℝ)^8 by positivity]
  have vb : ‖y-v‖ ≤ D / 32 :=
    (S.pin_error (by omega) hx hnear hy err).trans (by linarith)
  have hrec := pointwise large ann (D:=D/32) (by positivity) (r:=2*r) (by omega)
    (hs.sub vs) (by rw [sub_mul,hy,vz,sub_self]) (leR (hs.sub vs) vb) a
  have xl := star_left_conjugate_le_conjugate nx E
  rw [ps hp,mul_smul_comm,mul_one,smul_mul_assoc,pm hp] at xl
  have cl := T.S_mono xl
  rw [T.S_real] at cl
  have step := cl.trans (smul_le_smul_of_nonneg_left (S.short_block large ann hr (by omega))
    (by positivity : 0 ≤ 101/100*D))
  rw [T.S_sub] at hrec
  apply (sub_le_iff_le_add.mp hrec).trans
  apply (add_le_add le_rfl step).trans
  rw [smul_smul,← add_smul]
  apply smul_le_smul_of_nonneg_right _ pos
  push_cast
  linarith [show 0 ≤ (r:ℝ)*D by positivity]
termination_by N-r
decreasing_by omega

end System


end
end Theory.KitaevStrict

