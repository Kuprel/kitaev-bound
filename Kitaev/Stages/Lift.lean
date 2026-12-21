import Kitaev.Upper.Pointwise
import Kitaev.Stages.Sandwich

/-!
# Lifting an order inequality to both local vacuum sectors

Successively flip unused cells and add the compressions. A measurement
in the exterior collar distinguishes the two sectors up to a small
overlap, while commuting with the operator being estimated.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Vacuum

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {N : ℕ} {T : Shift N A} {C : Cells T} {u : ℤ → A} {z p q f : A} {c : ℝ}

theorem flip_lower (hp : IsStarProjection p) (sf : star f = f) (ff : f*f = 1)
    (sw : f*p*f = 1-p) (pc : Commute p z) (fc : Commute f z)
    (pq : Commute q p) (fq : Commute f q) (h : c • (q*p) ≤ z) : c • q ≤ z := by
  have k := star_right_conjugate_le_conjugate h f
  rw [sf,mul_smul_comm,smul_mul_assoc,← mul_assoc,fq.eq,mul_assoc q,
    mul_assoc q,sw,fc.eq,mul_assoc,ff,mul_one] at k
  have first := star_left_conjugate_le_conjugate h p
  have second := star_left_conjugate_le_conjugate k (1-p)
  rw [sand hp pc,ps hp,mul_smul_comm,smul_mul_assoc,← mul_assoc,pq.symm.eq,
    mul_assoc q,pm hp,mul_assoc q,pm hp] at first
  rw [sand hp.one_sub (negL pc),ps hp.one_sub,mul_smul_comm,smul_mul_assoc,
    ← mul_assoc,(negR pq).symm.eq,mul_assoc q,pm hp.one_sub,mul_assoc q,pm hp.one_sub] at second
  simpa only [← smul_add,← mul_add,← add_mul,add_sub_cancel,mul_one,one_mul]
    using add_le_add first second

theorem extend [NeZero N] (F : Theory.KitaevStrict.Frame C u) {a : ℤ} {m : ℕ}
    (loc : ∀ i, ¬ inside N a m i → Commute (C.e i) z ∧ Commute (u i) z)
    (h : c • C.vac ≤ z) (hm : m ≤ N) : c • C.V a m ≤ z := by
  have step (n : ℕ) (hn : m ≤ n) (hn' : n < N) :
      c • C.V a (n+1) ≤ z → c • C.V a n ≤ z := by
    obtain ⟨l,k⟩ := loc (a+n) (out_after (by omega) (by omega))
    have b : Commute (u (a+n)) (C.V a n) :=
      (C.Vcom fun j hj hk => (F.other _ _ (fun w => mod_ne hk (by omega) w.symm)).symm).symm
    rw [Cells.VS]
    exact flip_lower (C.proj _) (F.sa _) (F.sq _) (F.flip _) l k (C.comV ..) b
  have grow (n : ℕ) (hn : m ≤ n) (hh : n ≤ N) :
      c • C.V a n ≤ z → c • C.V a m ≤ z := by
    induction n, hn using Nat.le_induction with
    | base => exact id
    | succ n hn ih => exact fun w => ih (by omega) (step n hn hh w)
  apply grow N hm le_rfl
  rwa [C.v_full _ le_rfl]


omit [PartialOrder A] [StarOrderedRing A] in
theorem discard (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p*q‖ ≤ 1/10^7) : ‖q - (1-p)*q*(1-p)‖ ≤ 2/10^7 := by
  have k : ‖q*p‖ = ‖p*q‖ := by
    simpa only [star_mul,ps hp,ps hq] using norm_star (p*q)
  rw [show q - (1-p)*q*(1-p) = p*q + (1-p)*(q*p) by noncomm_ring]
  apply (norm_add_le ..).trans
  linarith [pn_mul hp.one_sub (q*p)]

omit [PartialOrder A] [StarOrderedRing A] in
theorem bound_union {w : A} {d : ℝ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hw : IsStarProjection w) (h : ‖q*p‖ ≤ 1/10^7) (hd : 0 ≤ d) (hd' : d ≤ 1/10^7)
    (e : w = unionP p q d) : ‖w-(p+q)‖ ≤ 4/10^7 := by
  have k : (1-d) • (w-q) = (1-q)*p*(1-q) := by
    rw [e,unionP,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ (by linarith : 1-d ≠ 0),one_smul]
  have l : w-(p+q) = d • (w-q) - (p - (1-q)*p*(1-q)) := by
    rw [← k,sub_smul,one_smul]
    abel
  rw [l]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
  have h' : ‖w-q‖ ≤ 2 := by linarith [norm_sub_le w q,pn hw,pn hq]
  linarith [discard hq hp h,mul_le_mul_of_nonneg_left h' hd]

theorem joined {w : A} {d : ℝ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hw : IsStarProjection w) (hd : 0 ≤ d) (hd' : d ≤ 1/10^7) (e : w = unionP p q d)
    (hf : IsStarProjection f) (comm : Commute f z) (incl : p ≤ f)
    (small : ‖f*q‖ ≤ 1/10^7) (hc : 0 ≤ c)
    (yp : c • p ≤ z) (yq : c • q ≤ z) : c • w ≤ z + (c/10000) • (1:A) := by
  have k := star_left_conjugate_le_conjugate yp f
  have l := star_left_conjugate_le_conjugate yq (1-f)
  rw [sand hf comm,ps hf,mul_smul_comm,smul_mul_assoc,pmR hp hf incl,pmL hp hf incl] at k
  rw [sand hf.one_sub (negL comm),ps hf.one_sub,mul_smul_comm,smul_mul_assoc] at l
  have m := add_le_add k l
  rw [← add_mul,add_sub_cancel,one_mul,← smul_add] at m
  have b : ‖q*p‖ ≤ 1/10^7 := by
    rw [show ‖q*p‖ = ‖p*q‖ by simpa only [star_mul,ps hp,ps hq] using norm_star (p*q),
      ← pmL hp hf incl,mul_assoc]
    exact (pn_mul hp _).trans small
  have j := bound_union hp hq hw b hd hd' e
  let y := p + (1-f)*q*(1-f)
  have sy : IsSelfAdjoint y := by
    show star (p + (1-f)*q*(1-f)) = _
    rw [star_add,star_mul,star_mul,ps hf.one_sub,ps hq,ps hp,← mul_assoc]
  have ny : ‖w-y‖ ≤ 1/10000 := by
    have eq : w-y = (w-(p+q)) + (q-(1-f)*q*(1-f)) := by unfold y; abel
    rw [eq]
    apply (norm_add_le ..).trans
    linarith [discard hf hq small]
  have g := smul_le_smul_of_nonneg_left (leR (hw.isSelfAdjoint.sub sy) ny) hc
  rw [smul_sub,smul_smul,show c*(1/10000)=c/10000 by ring,
    sub_le_iff_le_add'] at g
  exact g.trans (add_le_add m le_rfl)

theorem both [NeZero N] (S : System T) {r : ℕ} (hr : 64 ≤ r) (hn : 2*r < N)
    (loc : S.Near (-((r-64 : ℕ):ℤ)) (2*(r-64)) z)
    (hc : 0 ≤ c) (h : c • S.groundP ≤ z) :
    c • S.W (-(r:ℤ)) (2*r) ≤ z + (c/10000) • (1:A) := by
  let a := -(r:ℤ)
  let tag := S.p.V a 64
  have pc : Commute tag z := by
    apply S.p.Vcom
    intro i hi hj
    apply (loc.z i _).1
    rintro ⟨j,hj₁,hj₂,e⟩
    dsimp [a] at *
    exact mod_ne (by omega) (by omega) e
  have yp : c • S.p.vac ≤ z := by
    apply le_trans _ h
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_left S.q.vP_all.nonneg) hc
  have yq : c • S.q.vac ≤ z := by
    apply le_trans _ h
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_right S.p.vP_all.nonneg) hc
  have l : S.Near a (2*r) z := loc.mono (by unfold a; omega) (by unfold a; omega)
  have k : S.Near a (2*r+1) z := l.mono le_rfl (by omega)
  apply joined (S.p.vP a (2*r+1)) (S.q.vP a (2*r)) (S.wP _ (by omega))
    (Pair.ov0 N (2*r)) _ rfl (S.p.vP a 64) pc _ _ hc
    (extend S.fz k.z yp (by omega)) (extend S.fx l.X yq (by omega))
  · apply (Pair.overlap_le (show 64 ≤ 2*r by omega)).trans
    norm_num
  · exact S.p.v_le le_rfl (by omega)
  · apply (S.p_q (k:=30) (i:=a) le_rfl (by omega) le_rfl (by omega) (by omega)).trans
    norm_num

end Vacuum
end
end Theory.KitaevStrict.JW.Stages
