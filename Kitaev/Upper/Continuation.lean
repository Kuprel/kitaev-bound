import Kitaev.Upper.Site

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### The continuation argument -/

section Safety
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {p E F : A}

theorem sandwich_smul (hp : IsStarProjection p) (c : ℝ) :
    p*(c • (1:A))*p = c • p := by
  rw [mul_smul_comm,mul_one,smul_mul_assoc,pm hp]

theorem margin (hp : IsStarProjection p) (h : IsSelfAdjoint E) (k : IsSelfAdjoint F)
    (small : p*E*p ≤ (gap/20000) • p)
    (large : (41/4*gap) • (1-p) ≤ E)
    (v : ‖F-E‖ ≤ gap/20000) : Separated p F := by
  have a := star_right_conjugate_le_conjugate (leR (k.sub h) v) p
  rw [ps hp,sandwich_smul hp,mul_sub,sub_mul] at a
  have b := star_right_conjugate_le_conjugate (leR (h.sub k)
    (by rw [norm_sub_rev];exact v : ‖E-F‖ ≤ gap/20000)) (1-p)
  rw [ps hp.one_sub,sandwich_smul hp.one_sub,mul_sub (1-p) E F,sub_mul] at b
  have w := star_right_conjugate_le_conjugate large (1-p)
  rw [ps hp.one_sub,mul_smul_comm,pm hp.one_sub,smul_mul_assoc,pm hp.one_sub] at w
  constructor
  · exact (sub_le_iff_le_add.mp a).trans ((add_le_add le_rfl small).trans_eq
      (by rw [← add_smul,show gap/20000+gap/20000=gap/10000 by ring]))
  · apply le_trans _ (sub_le_comm.mp b)
    rw [le_sub_iff_add_le,← add_smul]
    exact (smul_le_smul_of_nonneg_right (by linarith [gap_pos]) hp.one_sub.nonneg).trans w

end Safety

theorem good_zero (hN : 1073741824 ≤ N) : Good N 0 := by
  have hp := proj (show 1 < N by omega)
  have h := annihilate (show 2 < N by omega)
  have u : P N * H N 0 = 0 := by
    simpa only [star_mul,ps hp,(Hself (show 2 < N by omega) 0).star_eq,star_zero] using
      congrArg star h
  rw [Good,moved_init (by omega)]
  refine ⟨u.trans h.symm, margin hp (Hself (by omega) 0) (Hself (by omega) _) ?_ ?_ ?_⟩
  · rw [u,zero_mul]; exact smul_nonneg (by have := gap_pos; positivity) hp.nonneg
  · exact (smul_le_smul_of_nonneg_right (by norm_num [gap]) hp.one_sub.nonneg).trans
      (reference_long hN)
  · rw [sub_self,norm_zero];have := gap_pos;positivity

theorem improved (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (g : History N s) :
    (41/4*gap) • (1-P N) ≤ moved N s - level N s • (1:Register N) := by
  apply upgraded hN hs (site_cancellation hN hs.1 g)
  rw [abs_of_nonneg level_nonneg]
  exact (level_small hN hs).trans (by have := gap_pos; linarith)

theorem next (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) (g : History N s) :
    ∀ᶠ t in 𝓝 s, Separated (P N) (moved N t) := by
  have now := (history_iff hs.1).mp g s (right_mem_Icc.mpr hs.1)
  have hp := proj (show 1 < N by omega)
  have u : P N * moved N s * P N ≤ (gap/20000) • P N := by
    rw [now.1.eq,mul_assoc,pm hp,level_eq (by omega) now]
    exact smul_le_smul_of_nonneg_right (level_small hN hs) hp.nonneg
  have h : 2 < N := by omega
  have v := Metric.tendsto_nhds.mp ((moved_cont h).tendsto s)
    (gap/20000) (by have := gap_pos; positivity)
  have large := (improved hN hs g).trans (sub_le_self _ (smul_nonneg level_nonneg zero_le_one))
  filter_upwards [v] with t ht
  rw [dist_eq_norm] at ht
  exact margin hp (moved_sa h _) (moved_sa h _) u large ht.le

/-- All earlier points remain admissible as the interval extends to the right. -/
theorem history (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) : History N s := by
  have h : 2 < N := by omega
  have init : History N 0 := by
    intro x
    rw [max_eq_left (min_le_right ..)]
    exact good_zero hN
  suffices Icc 0 stepSize ⊆ {t | History N t} from this hs
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    ((history_closed h).inter isClosed_Icc) init
  rintro a ⟨ga,ha⟩
  have prior := (history_iff ha.1).mp ga
  have now := prior a (right_mem_Icc.mpr ha.1)
  have e : {t | Separated (P N) (moved N t)} ∈ 𝓝[>] a :=
    nhdsWithin_le_nhds (next hN (mem_Icc_of_Ico ha) ga)
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨b,hb,?_⟩
  intro t ht
  apply (history_iff (ha.1.trans ht.1.le)).mpr
  intro x hx
  rcases le_or_gt x a with u|u
  · exact prior x ⟨hx.1,u⟩
  have k := hx.2.trans ht.2
  refine ⟨stable_block h u.le now.1 ?_,sub ⟨u,k⟩⟩
  intro y hy
  rcases hy.1.eq_or_lt with rfl|w
  · exact now.2
  · exact sub ⟨w,hy.2.trans k⟩

theorem good (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) : Good N s :=
  (history_iff hs.1).mp (history hN hs) s (right_mem_Icc.mpr hs.1)

theorem exact_level (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    moved N s * P N = level N s • P N :=
  level_eq (by omega) (good hN hs)

theorem gap_above (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (41/4*gap) • (1-P N) ≤ moved N s - level N s • (1:Register N) :=
  improved hN hs (history hN hs)

/-- A rigorous finite-ring upper bound on the energy in the transported sector. -/
theorem level_rate (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (N:ℝ)^2 * level N s ≤ (1/2:ℝ)^49 := by
  have v := pow_le_pow_left₀ (by positivity) (edge_decay hN hs) 2
  rw [mul_pow] at v
  rw [level]
  linarith

end JW


end
end Theory.KitaevStrict
