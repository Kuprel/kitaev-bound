import Kitaev.Stages.Parameters
import Kitaev.Stages.LowerPanel
import Kitaev.Stages.UpperPanel
import Kitaev.Stages.SteepMass

/-!
# Passing a relative lower bound to the next frame

Translate the pointwise deviation and use its cancellation on both
vacua. The resulting loss is charged against the previous coefficient
of the reference Hamiltonian.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u : Register N} {c₀ c d t h : ℝ} {R m : ℕ} {B : TaperBlock} {X Y : Node}

theorem numerical : Burst.Bounds := ⟨Burst.integral_lowPoly,Burst.integral_highPoly,Faster.integral_area⟩

namespace Step

variable (e : Step X Y d h R B) (p : Ready u X c₀) (hn : 1073741824 ≤ N)
include e p hn

theorem tail_increment (ht : t ∈ Icc 0 h) (hm : 3*R+4096 ≤ m) :
    tail (m-1) (changeAt B u Y.a X.s d t) ≤ charge B d h*(↑(3*R+4096:ℕ):ℝ)^8/10200/(m:ℝ)^8 := by
  have hd := e.d_pos
  have b (z : ℝ) (hz : z ∈ Ι 0 t) :
      tail (m-1) (termAt B u Y.a X.s d z) ≤ d*(88/10^14*(↑(3*R+4096:ℕ):ℝ)^8/(m:ℝ)^8) := by
    rw [uIoc_of_le ht.1] at hz
    have a : z ∈ Icc 0 h := ⟨hz.1.le,hz.2.trans ht.2⟩
    rw [termAt,tail_smul hd.le]
    exact mul_le_mul_of_nonneg_left
      ((e.reach p.toTravel hn a).patch_tail (Rotor.ends_ok (by omega)) (size_ok B hn) hm (e.sample p.start a)) hd.le
  have w := tail_interval (m-1) ((termAt_cont (B:=B) (by omega : 2 < N) u Y.a X.s d).intervalIntegrable 0 t) b
  rw [sub_zero,abs_of_nonneg ht.1] at w
  apply w.trans
  apply (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans
  have k := mul_le_mul_of_nonneg_right (charge_tail (B:=B) hd e.hi e.dt)
    (by positivity : 0 ≤ (↑(3*R+4096:ℕ):ℝ)^8/(m:ℝ)^8)
  convert k using 1 <;> ring

theorem dev_trunc (ht : t ∈ Icc 0 h) (c : ℝ) :
    (system (show 1 < N by omega)).Trunc (deviation B u Y.a X.s d t c₀ c) (3*R+4096)
      (charge B d h*(↑(3*R+4096:ℕ):ℝ)^8/10200) := by
  intro m hm
  have rn := e.small
  obtain ⟨y,hy,sy,dy⟩ := self_closest (change_sa (size_ok B hn) u Y.a X.s d t) (m-1)
  refine ⟨((factor d t*c-c₀)/N+drift d t) • (1:Register N) - y,
    ((IsSelfAdjoint.all _).smul (star_one _)).sub sy,?_,?_⟩
  · exact (System.Near.one.real _).sub (hy.near _ (by omega))
  · rw [deviation,sub_sub_sub_cancel_left,norm_sub_rev]
    exact dy.trans (e.tail_increment p hn ht hm)

theorem scalar_upper (ht : t ∈ Icc 0 h) (hc : 0 ≤ c) (tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49) :
    ((factor d t*c-c₀)/N+drift d t) + d*penalty B*t ≤ charge B d h := by
  have nc : (1073741824:ℝ) ≤ N := by exact_mod_cast hn
  have hd := e.d_pos
  have y := mul_le_mul (e.short_factor p.start ht) (tiny_le hn hc tiny) hc (by norm_num)
  have k : (factor d t*c-c₀)/N ≤ 1/10^14 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [p.nonneg]
  have vp : 0 ≤ d*penalty B := by unfold penalty; positivity
  unfold charge
  linarith [drift_le hd ht,mul_le_mul_of_nonneg_left ht.2 vp]

theorem dev_upper (ht : t ∈ Icc 0 h) (hc : 0 ≤ c) (tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49) :
    deviation B u Y.a X.s d t c₀ c ≤ charge B d h • (1:Register N) := by
  have cv := change_below p.toFrame (size_ok B hn) p.start ht.1 (e.stop_at ht) e.lo (ht.2.trans e.duration) Y.a
  rw [deviation]
  apply (sub_le_sub le_rfl cv).trans
  rw [← sub_smul,neg_mul,sub_neg_eq_add]
  exact smul_le_smul_of_nonneg_right (e.scalar_upper p hn ht hc tiny) zero_le_one

theorem dev_local (L : Tier) (r : ℕ)
    (choose : ∀ {w : Register N} {z : ℝ}, Inside w Y.a z Y.J Y.K Y.U Y.V d R (B.half+6) →
      Focus L w Y.a z Y.J Y.K Y.U Y.V d r (B.half+6))
    (ht : t ∈ Icc 0 h) (hc : 0 ≤ c) (tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49) :
    Approx L (r-65) (charge B d h • (1:Register N) - deviation B u Y.a X.s d t c₀ c)
      (L.χ*charge B d h) := by
  have phase := part_local (u:=u) (a:=Y.a) (J:=Y.J) (K:=Y.K) (U:=Y.U) (V:=Y.V) (R:=r) (B:=B) numerical hn e.lo
    p.start ht.1 (ht.2.trans e.duration) (fun _ hz => choose (e.reach p.toTravel hn ⟨hz.1,hz.2.trans ht.2⟩))
  have v := phase.add (approx_scalar (sub_nonneg.mpr (e.scalar_upper p hn ht hc tiny)))
  have eq : charge B d h • (1:Register N) - deviation B u Y.a X.s d t c₀ c =
      positivePart B u Y.a X.s d t +
      (charge B d h - (((factor d t*c-c₀)/N+drift d t) + d*penalty B*t)) • (1:Register N) := by
    simp only [deviation,positivePart,sub_smul,add_smul]
    abel
  rw [eq]
  apply v.mono
  have hd := e.d_pos
  have hh := e.dt
  have mp := L.nonneg
  have al : L.χ*(1521/4000)/d^2*d = L.χ * (1521/4000/d) := by field_simp
  rw [add_zero,al,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans (charge_low B hd hh)) mp

theorem relative (ht : t ∈ Icc 0 h) (hc : 0 ≤ c) (tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49)
    (ann : deviation B u Y.a X.s d t c₀ c * P N = 0) :
    Y.k • H N 0 ≤ F (along u Y.a X.s t) (X.s+t) - c • (1:Register N) := by
  have hn' : 2 < N := by omega
  let S := system (show 1 < N by omega)
  have ref : (shift N).S (S.h0 0) * S.groundP = 0 := by
    rw [show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm]
    exact annihilate hn'
  have sy := deviation_sa (size_ok B hn) u Y.a X.s d t c₀ c
  have hd := charge_nn (B:=B) e.d_pos e.dt
  have hr := e.large
  have sc := e.scaled_ok p.toTravel
  obtain ⟨ms,mt,up,cs,ct⟩ := radii sc.lo sc.hi R
  have ny := three_blocks (by omega : 1 < N) e.small ms mt (by omega) hd sy
    (e.dev_upper p hn ht hc tiny) ann
    (e.dev_local p hn coreTier _ (fun f => f.core) ht hc tiny)
    (e.dev_local p hn midTier _ (fun f => f.middle) ht hc tiny)
    (e.dev_local p hn rimTier _ (fun f => f.edge) ht hc tiny)
  have hz : rim R Y.a ≤ 3*R+4096 := by
    have pl := (e.reach p.toTravel hn ht).plenty
    rw [rim,show 3*R+4096 = R+(2*R+4096) by omega]
    apply Nat.add_le_add_left
    rw [Nat.ceil_le]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have v := split_bound S hn ref hd sc.pos.le e.small (s:=mid R Y.a) (by omega) (by omega)
    hz (by omega) rfl cs ct sy ann ny (e.dev_trunc p hn ht c)
  rw [deviation_sum p.toFrame (by omega) e.d_pos,
    show (shift N).S (S.h0 0)=H N 0 from (H_0 (show 1 < N by omega)).symm] at v
  apply le_of_smul_le_smul_left _ (factor_pos e.d_pos ht.1)
  rw [smul_smul]
  apply le_trans _ (sub_le_comm.mp v)
  rw [le_sub_iff_add_le,← add_smul]
  have pos : 0 ≤ H N 0 := by simpa [F] using (Frame.initial (N:=N)).F_pos hn' 0
  exact (smul_le_smul_of_nonneg_right
    ((add_le_add (mul_le_mul_of_nonneg_right (e.factor_le ht) e.pos) le_rfl).trans e.pays)
    pos).trans p.lower

end Step

end
end Theory.KitaevStrict.JW.Stages
