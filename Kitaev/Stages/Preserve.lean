import Kitaev.Stages.Sectors
import Kitaev.Upper.Continuation

/-!
# Invariance and pointwise cancellation inside one step

Invariance is stated for F, and separation for a • F. The tangent
including the rotation is continuous, so a single coefficient works
in the Grönwall estimate on each compact interval.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u w : Register N} {a b d t t₀ h c₀ c : ℝ}
  {X Y : Node} {R : ℕ} {B : TaperBlock}

def safeAt (u : Register N) (a b t : ℝ) := Safe (along u a b t) a (b+t)

def Past (u : Register N) (a b t : ℝ) := ∀ x : ℝ, safeAt u a b (max 0 (min x t))

theorem past_iff (ht : 0 ≤ t) :
    Past u a b t ↔ ∀ x ∈ Icc 0 t, safeAt u a b x := by
  constructor
  · intro g x hx
    simpa only [min_eq_left hx.2, max_eq_right hx.1] using g x
  · intro g x
    exact g _ ⟨le_max_left ..,max_le ht (min_le_right ..)⟩

theorem safe_closed (hN : 2 < N) : IsClosed {t : ℝ | safeAt u a b t} := by
  have h := along_F_cont hN u a b
  have k (p : Register N) :
      Continuous (fun t => p*(a • F (along u a b t) (b+t))*p) :=
    (continuous_const.mul ((continuous_const (y:=a)).smul h)).mul continuous_const
  have v := (isClosed_eq ((continuous_const (y := P N)).mul h)
    (h.mul (continuous_const (y := P N)))).inter
    ((isClosed_le (k (P N)) (continuous_const (y := (gap/10000) • P N))).inter
    (isClosed_le (continuous_const (y := (100001/10000*gap) • (1-P N))) (k (1-P N))))
  convert v using 1
  ext x
  exact ⟨fun z => ⟨z.1,z.2.small,z.2.large⟩,
    fun z => ⟨z.1,⟨z.2.1,z.2.2⟩⟩⟩

theorem past_closed (hN : 2 < N) : IsClosed {t : ℝ | Past u a b t} := by
  have eq : {t : ℝ | Past u a b t} =
      ⋂ x : ℝ, (fun t => max 0 (min x t)) ⁻¹' {z | safeAt u a b z} := by
    ext s
    simp only [Past,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [eq]
  apply isClosed_iInter
  intro x
  exact (safe_closed hN).preimage (continuous_const.max (continuous_const.min continuous_id))

theorem preserve (hN : 2 < N) (f : Frame u) (ht : t₀ ≤ t)
    (ha : Commute (P N) (F (along u a b t₀) (b+t₀)))
    (h : ∀ z ∈ Icc t₀ t, Separated (P N) (a • F (along u a b z) (b+z))) :
    Commute (P N) (F (along u a b t) (b+t)) := by
  let Y (z : ℝ) := br (P N) (F (along u a b z) (b+z))
  let W (z : ℝ) := totalV N + Rotor.D (H N (b+z))
  have cw : Continuous W := by
    have e : Continuous (fun z : ℝ => H N (b+z)) := continuous_H.comp (continuous_const.add continuous_id)
    exact continuous_const.add ((e.mul continuous_const).sub (continuous_const.mul e))
  obtain ⟨M,bound⟩ := (isCompact_Icc (a:=t₀) (b:=t)).exists_bound_of_continuousOn cw.continuousOn
  let D (z : ℝ) := br (P N) (low (a • F (along u a b z) (b+z)) (adj (along u a b z) (W z)))
  let C := 8 * M * timeScale * 64 * ‖a‖
  have hd (z : ℝ) : HasDerivAt Y (D z) z := by
    have v := f.derivative hN a b z
    have k := (v.const_mul (P N)).sub (v.mul_const (P N))
    have c : br (P N) (low (a • F (along u a b z) (b+z)) (adj (along u a b z) (W z)) +
        ((b+z)*N) • (1:Register N)) = D z := by
      rw [br_add,br_eq ((Commute.one_right (P N)).smul_right ((b+z)*N)),add_zero]
    rw [← c]
    exact k
  have v (z : ℝ) (hz : z ∈ Ico t₀ t) : ‖D z‖ ≤ C * ‖Y z‖ + 0 := by
    have sa : IsSelfAdjoint (W z) := vself.add (Rotor.D_sa hN (Hself hN _))
    have k := commutator_control (proj (show 1 < N by omega)) (scaled_F_sa hN _ a _)
      (h z ⟨hz.1,hz.2.le⟩) (adj_sa (along u a b z) sa)
    rw [adj_norm (f.along_frame hN a b z).unit,br_smul,norm_smul,← mul_assoc] at k
    rw [add_zero]
    apply k.trans
    unfold C Y
    have ht' := timeScale_pos
    gcongr
    exact bound z ⟨hz.1,hz.2.le⟩
  have y : ‖Y t₀‖ ≤ 0 := by simp [Y,br_eq ha]
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := Y) (f' := D) (K := C)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).hasDerivWithinAt) y v t (right_mem_Icc.mpr ht)
  have k : gronwallBound 0 C 0 (t-t₀) = 0 := by simp [gronwallBound]
  rw [k] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

theorem Midpoint.even (v : ℝ) (L : ℕ) : EvenOp (Midpoint.density N v L) := by
  have p : EvenOp (Midpoint.single N (Midpoint.tilt L v)) :=
    ((Commute.one_right _).smul_right _).sub_right (((PiZ 0).add_right (x_even 0)).smul_right _)
  have q : EvenOp (Midpoint.link N (Midpoint.tilt L v)) :=
    ((((PiZ 0).mul_right (x_even 1)).smul_right _).sub_right
      (((PiZ 0).add_right (x_even 1)).smul_right _)).add_right ((Commute.one_right _).smul_right _)
  exact (((Taper.blend_even p _ _).add_right (Taper.blend_even q _ _)).smul_right _).sub_right
    ((Commute.one_right _).smul_right _)

theorem Rotor.D_even {x : Register N} (e : EvenOp x) : EvenOp (Rotor.D x) := by
  have k : EvenOp (Rotor.W N) := by
    apply Commute.smul_right
    unfold Shift.S
    apply Commute.sum_right
    exact fun i _ => EvenOp.shift (Rotor.part_even _) i
  exact (e.mul_right k).sub_right (k.mul_right e)

theorem Rotor.patch_even (s r k : ℝ) :
    EvenOp (Rotor.patch (Rotor.ends N) B s r k) := by
  have a : EvenOp (source N B (Rotor.tilt s r)) := (Midpoint.even _ _).shift _
  have e := Rotor.D_even a
  have u := Rotor.D_even e
  have v := Rotor.ends_even N (Rotor.tilt s r)
  have w := Rotor.D_even (PiV (N:=N))
  unfold Rotor.patch Rotor.poly Rotor.tailPiece
  exact (((a.add_right (e.smul_right _)).add_right (u.smul_right _)).smul_right _).add_right
    (((((v.smul_right _).add_right ((Ph _).smul_right _)).sub_right (w.smul_right _)).add_right
      ((Commute.one_right _).smul_right _)).smul_right _)

theorem term_blocks (hn : 1073741824 ≤ N) (f : Frame u) (k : safeAt u a b t) (d : ℝ) :
    Commute (P N) (termAt B u a b d t) ∧ Commute (parityOp N) (termAt B u a b d t) := by
  have hN : 2 < N := by omega
  have h := f.along_frame hN a b t
  have sa := Rotor.patch_sa (Rotor.ends_ok (by omega)) (size_ok B hn)
    (b+t) (t+d⁻¹) (curvature d)
  constructor
  · rw [termAt,low_adj (scaled_sa hN _ _) h.unit,scaled,adj_smul]
    apply Commute.smul_right
    exact low_split (proj (by omega)) (scaled_F_sa hN _ _ _) k.2 (k.1.smul_right a) (adj_sa _ sa)
  · have ev := Rotor.patch_even (N:=N) (B:=B) (b+t) (t+d⁻¹) (curvature d)
    have e := adj_comm h.unit (low_comm (scaled_sa hN a (b+t)) ((PiH hN _).smul_right _) ev)
    rw [adj_fixed h.unit h.even] at e
    rw [termAt]
    exact e.smul_right d

theorem deviation_comm (hn : 2 < N) (ht : 0 ≤ t)
    (v : ∀ z ∈ Icc 0 t, Commute w (termAt B u a b d z)) (c₀ c : ℝ) :
    Commute w (deviation B u a b d t c₀ c) := by
  have e : Commute w (changeAt B u a b d t) := by
    apply sub_eq_zero.mp
    change (bracketL w) (changeAt B u a b d t) = 0
    rw [changeAt,← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((termAt_cont (B:=B) hn u a b d).intervalIntegrable _ _)]
    apply Eq.trans _ (intervalIntegral.integral_zero (a:=0) (b:=t) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le ht] at hz
    exact br_eq (v z hz)
  exact ((Commute.one_right w).smul_right _).sub_right e

theorem cancel (hn : 1073741824 ≤ N) (p : Ready u X c₀) (hd : 0 < d)
    (ht : 0 ≤ t) (g : Past u a X.s t) :
    deviation B u a X.s d t c₀ (energy (along u a X.s t) (X.s+t)) * P N = 0 := by
  have hN : 2 < N := by omega
  have k := (past_iff ht).mp g
  have e := (p.along_frame hN a X.s t).diagonal hN (k t (right_mem_Icc.mpr ht))
  apply common_cancellation (by omega)
    (deviation_comm hN ht (fun z hz => (term_blocks (B:=B) hn p.toFrame (k z hz) d).1) _ _)
    (deviation_comm hN ht (fun z hz => (term_blocks (B:=B) hn p.toFrame (k z hz) d).2) _ _)
  rw [deviation_sum p.toFrame (by omega) hd,sub_mul,sub_mul,p.eigen,smul_mul_assoc,one_mul,
    sub_self,smul_mul_assoc,sub_mul,e,smul_mul_assoc,one_mul,sub_self,smul_zero,sub_zero]

end
end Theory.KitaevStrict.JW.Stages
