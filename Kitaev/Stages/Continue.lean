import Kitaev.Stages.Preserve

/-!
# Continuation within a step

Each step starts with the previous transported energy and lower bound.
The separation margin keeps the whole history closed and extendible
to the right. The step may stop at any intermediate time.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u : Register N} {a b d h t c₀ c k : ℝ}
  {X Y : Node} {R : ℕ} {B : TaperBlock}

theorem reference_pos (hn : 2 < N) : 0 ≤ H N 0 := by
  simpa [F] using (Frame.initial (N:=N)).F_pos hn 0

theorem near_separation {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p E M : A} (hp : IsStarProjection p) (sa : IsSelfAdjoint E) (sb : IsSelfAdjoint M)
    (small : p*E*p ≤ (gap/20000) • p) (large : target • (1-p) ≤ E)
    (v : ‖M-E‖ ≤ gap/20000) : Separated p M := by
  have a := star_right_conjugate_le_conjugate (leR (sb.sub sa) v) p
  rw [ps hp,sandwich_smul hp,mul_sub,sub_mul] at a
  have b := star_right_conjugate_le_conjugate (leR (sa.sub sb)
    (by rw [norm_sub_rev];exact v : ‖E-M‖ ≤ gap/20000)) (1-p)
  rw [ps hp.one_sub,sandwich_smul hp.one_sub,mul_sub (1-p) E M,sub_mul] at b
  have w := star_right_conjugate_le_conjugate large (1-p)
  rw [ps hp.one_sub,mul_smul_comm,pm hp.one_sub,smul_mul_assoc,pm hp.one_sub] at w
  constructor
  · apply (sub_le_iff_le_add.mp a).trans
    apply (add_le_add le_rfl small).trans
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith [gap_pos]) hp.nonneg
  · apply le_trans _ (sub_le_comm.mp b)
    rw [le_sub_iff_add_le,← add_smul]
    exact (smul_le_smul_of_nonneg_right (by unfold target;linarith [gap_pos]) hp.one_sub.nonneg).trans w

theorem scale_blocks (hn : 1073741824 ≤ N) (ha : Scale a) (hk : 0 ≤ k)
    (enough : target ≤ a*k*(123874/1000000)) (hc : 0 ≤ c) (tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49)
    (act : F u b * P N = c • P N)
    (lower : k • H N 0 ≤ F u b - c • (1:Register N)) :
    P N * (a • F u b) * P N ≤ (gap/20000) • P N ∧
    target • (1-P N) ≤ a • F u b := by
  have hp := proj (show 1 < N by omega)
  have h := ha.pos
  constructor
  · rw [mul_smul_comm,smul_mul_assoc,mul_assoc,act,mul_smul_comm,pm hp,smul_smul]
    exact smul_le_smul_of_nonneg_right ((mul_le_mul ha.hi (tiny_le hn hc tiny) hc
      (by norm_num)).trans (by norm_num [gap])) hp.nonneg
  have v := smul_le_smul_of_nonneg_left (reference_improved hn) hk
  have w := smul_le_smul_of_nonneg_left
    (v.trans (lower.trans (sub_le_self _ (smul_nonneg hc zero_le_one)))) h.le
  rw [smul_smul,smul_smul] at w
  exact (smul_le_smul_of_nonneg_right enough hp.one_sub.nonneg).trans w

namespace Step
variable (e : Step X Y d h R B) (p : Ready u X c₀) (hn : 1073741824 ≤ N)
include e p hn

theorem base : safeAt u Y.a X.s 0 := by
  have hN : 2 < N := by omega
  have hp := proj (show 1 < N by omega)
  have hs := F_sa hN u X.s
  have left : P N * F u X.s = c₀ • P N := by
    simpa only [star_mul,ps hp,hs.star_eq,star_smul,star_trivial] using congrArg star p.eigen
  have g := (smul_le_smul_of_nonneg_right e.mono (reference_pos hN)).trans p.lower
  have v := scale_blocks hn (e.scaled_ok p.toTravel) e.pos e.enough p.nonneg p.tiny p.eigen g
  rw [safeAt,along_zero hN,add_zero]
  exact ⟨left.trans p.eigen.symm,near_separation hp (scaled_F_sa hN _ _ _)
    (scaled_F_sa hN _ _ _) v.1 v.2 (by rw [sub_self,norm_zero];have := gap_pos;positivity)⟩

theorem at_time (ht : t ∈ Icc 0 h) (g : Past u Y.a X.s t) :
    Ready (along u Y.a X.s t) {Y with s:=X.s+t} (energy (along u Y.a X.s t) (X.s+t)) := by
  have v := e.reach p.toTravel hn ht
  have k := (past_iff ht.1).mp g t (right_mem_Icc.mpr ht.1)
  have q := v.tiny hn
  exact ⟨v.toTravel,energy_nn,q,v.diagonal (by omega) k,
    e.relative p hn ht energy_nn q (cancel hn p e.d_pos ht.1 g)⟩

theorem extend (ht : t ∈ Icc 0 h) (g : Past u Y.a X.s t) :
    ∀ᶠ z in 𝓝 t, Separated (P N) (Y.a • F (along u Y.a X.s z) (X.s+z)) := by
  have hN : 2 < N := by omega
  have hs := e.at_time p hn ht g
  have k := scale_blocks hn (e.scaled_ok p.toTravel) e.pos e.enough hs.nonneg hs.tiny
    hs.eigen hs.lower
  have cont : Continuous (fun z => Y.a • F (along u Y.a X.s z) (X.s+z)) :=
    (continuous_const (y:=Y.a)).smul (along_F_cont hN _ _ _)
  have near := Metric.tendsto_nhds.mp (cont.tendsto t)
    (gap/20000) (by have := gap_pos;positivity)
  filter_upwards [near] with z hz
  rw [dist_eq_norm] at hz
  exact near_separation (proj (by omega)) (scaled_F_sa hN _ _ _)
    (scaled_F_sa hN _ _ _) k.1 k.2 hz.le

theorem all_times (ht : t ∈ Icc 0 h) : Past u Y.a X.s t := by
  have hN : 2 < N := by omega
  have init : Past u Y.a X.s 0 := by
    intro x
    rw [max_eq_left (min_le_right ..)]
    exact e.base p hn
  suffices Icc 0 h ⊆ {z | Past u Y.a X.s z} from this ht
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((past_closed hN).inter isClosed_Icc) init
  rintro y ⟨gy,hy⟩
  have prior := (past_iff hy.1).mp gy
  have now := prior y (right_mem_Icc.mpr hy.1)
  have near : {z | Separated (P N) (Y.a • F (along u Y.a X.s z) (X.s+z))} ∈ 𝓝[>] y :=
    nhdsWithin_le_nhds (e.extend p hn (mem_Icc_of_Ico hy) gy)
  obtain ⟨z,hz,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨z,hz,?_⟩
  intro s hs
  apply (past_iff (hy.1.trans hs.1.le)).mpr
  intro x hx
  rcases le_or_gt x y with v|v
  · exact prior x ⟨hx.1,v⟩
  have k := hx.2.trans hs.2
  refine ⟨preserve hN p.toFrame v.le now.1 ?_,sub ⟨v,k⟩⟩
  intro w hw
  rcases hw.1.eq_or_lt with rfl|r
  · exact now.2
  exact sub ⟨r,hw.2.trans k⟩

theorem arrive (ht : t ∈ Icc 0 h) :
    ∃ w : Register N, ∃ c, Ready w {Y with s:=X.s+t} c :=
  ⟨_,_,e.at_time p hn ht (e.all_times p hn ht)⟩

end Step

def Covers (N : ℕ) [NeZero N] (X : Node) :=
  (∃ u : Register N, ∃ c, Ready u X c) ∧
  ∀ b ∈ Icc 0 X.s, ∃ Z : Node, Z.s = b ∧ X.k ≤ Z.k ∧ ∃ u : Register N, ∃ c, Ready u Z c

theorem start (hn : 1073741824 ≤ N) : Covers N origin := by
  have k : ∃ u : Register N, ∃ c, Ready u origin c := ⟨_,_,Ready.initial hn⟩
  refine ⟨k,fun b hb => ⟨origin,?_,le_rfl,k⟩⟩
  exact (le_antisymm (show b ≤ 0 from hb.2) hb.1).symm

theorem Step.covers (e : Step X Y d h R B) (hn : 1073741824 ≤ N) (hx : Covers N X) : Covers N Y := by
  obtain ⟨⟨u,c,p⟩,pv⟩ := hx
  constructor
  · have v := e.arrive p hn (right_mem_Icc.mpr e.dt)
    rwa [e.time,show {Y with s:=Y.s} = Y from rfl] at v
  intro b hb
  rcases le_total b X.s with k|k
  · obtain ⟨Z,eZ,hZ,kZ⟩ := pv b ⟨hb.1,k⟩
    exact ⟨Z,eZ,e.mono.trans hZ,kZ⟩
  have v := e.arrive p hn (show b-X.s ∈ Icc 0 h from
    ⟨sub_nonneg.mpr k,by linarith [hb.2,e.time]⟩)
  exact ⟨{Y with s:=X.s+(b-X.s)},add_sub_cancel ..,le_rfl,v⟩

end
end Theory.KitaevStrict.JW.Stages
