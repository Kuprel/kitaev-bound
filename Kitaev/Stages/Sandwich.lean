import Kitaev.Upper.Weight
import Kitaev.Upper.Spectral

/-!
# Two relative inequalities for a positive operator

A localized approximant to a square root gives errors quadratic in
the distance. The inequalities are stable under positive integration.
We use separation in a product space so no measurable choice of local
approximants is required.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

/-- The completion of the square is adjusted separately at each radius.
    The error on the factor is at most δ/d times the short-time exponential.
    The resulting two-sided estimate costs at most χ times the charge. -/
structure Tier where
  m : ℝ
  δ : ℝ
  χ : ℝ
  valid : 1 ≤ m
  nonneg : 0 ≤ χ
  price : m * (51/10*δ^2 + 4/10^8) ≤ χ*(1521/4000)

def Tier.keep (L : Tier) := L.m / (L.m + 1)

theorem Tier.lo (L : Tier) : 1/2 ≤ L.keep := by
  rw [Tier.keep,le_div_iff₀ (by linarith [L.valid])]
  linarith [L.valid]

theorem Tier.hi (L : Tier) : L.keep ≤ 1 := by
  rw [Tier.keep,div_le_iff₀ (by linarith [L.valid])]
  linarith

theorem Tier.positive (L : Tier) : 0 ≤ L.keep := by linarith [L.lo]

def Approx (L : Tier) {N : ℕ} [NeZero N] (r : ℕ) (z : Register N) (e : ℝ) : Prop :=
  ∃ w : Register N, w ∈ insideSpace N r ∧ 0 ≤ w ∧
    L.keep • z ≤ w + e • (1:Register N) ∧ L.keep • w ≤ z + e • (1:Register N)

namespace Approx

variable {L : Tier} {N r : ℕ} [NeZero N] {z y : Register N} {a b c : ℝ}

theorem zero (L : Tier) (N : ℕ) [NeZero N] (r : ℕ) : Approx L r (0:Register N) 0 :=
  ⟨0,Submodule.zero_mem _,le_rfl,by simp,by simp⟩

theorem mono (p : Approx L r z a) (h : a ≤ b) : Approx L r z b := by
  obtain ⟨w,u,v,x,y⟩ := p
  have e := smul_le_smul_of_nonneg_right h (zero_le_one : 0 ≤ (1:Register N))
  exact ⟨w,u,v,x.trans (add_le_add le_rfl e),y.trans (add_le_add le_rfl e)⟩

theorem add (p : Approx L r z a) (h : Approx L r y b) : Approx L r (z+y) (a+b) := by
  obtain ⟨w,u,v,x,k⟩ := p
  obtain ⟨w',u',v',x',k'⟩ := h
  refine ⟨w+w',Submodule.add_mem _ u u',add_nonneg v v',?_,?_⟩
  · rw [smul_add,add_smul,add_add_add_comm w w']
    exact add_le_add x x'
  · rw [smul_add,add_smul,add_add_add_comm z y]
    exact add_le_add k k'

theorem scale (p : Approx L r z a) (h : 0 ≤ c) : Approx L r (c • z) (c*a) := by
  obtain ⟨w,u,v,x,k⟩ := p
  refine ⟨c • w,Submodule.smul_mem _ c u,smul_nonneg h v,?_,?_⟩
  · simpa only [smul_add,smul_comm c L.keep,smul_smul,mul_comm c L.keep] using
      smul_le_smul_of_nonneg_left x h
  · simpa only [smul_add,smul_comm c L.keep,smul_smul,mul_comm c L.keep] using
      smul_le_smul_of_nonneg_left k h

def cone (L : Tier) (N : ℕ) [NeZero N] (r : ℕ) : Set (Register N × ℝ) := {p | Approx L r p.1 p.2}

theorem convex (L : Tier) (N : ℕ) [NeZero N] (r : ℕ) : Convex ℝ (cone L N r) := by
  intro x hx y hy a b ha hb _
  exact ((show Approx L r x.1 x.2 from hx).scale ha).add
    ((show Approx L r y.1 y.2 from hy).scale hb)

theorem closed (L : Tier) (N : ℕ) [NeZero N] (r : ℕ) : IsClosed (cone L N r) := by
  apply IsSeqClosed.isClosed
  intro f x hf hx
  change ∀ n, Approx L r (f n).1 (f n).2 at hf
  unfold Approx at hf
  choose w hw using hf
  have v : Tendsto (fun i => (f i).1+(f i).2 • (1:Register N)) atTop (𝓝 (x.1+x.2 • 1)) :=
    hx.fst_nhds.add (hx.snd_nhds.smul tendsto_const_nhds)
  let P := ‖x.1+x.2 • (1:Register N)‖+1
  have k : ∀ᶠ i in atTop, w i ∈ Metric.closedBall 0 (2*P) := by
    filter_upwards [v.norm.eventually (gt_mem_nhds
      (show ‖x.1+x.2 • (1:Register N)‖ < P by unfold P;linarith))] with i hi
    have u := CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (smul_nonneg L.positive (hw i).2.1) (hw i).2.2.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg L.positive] at u
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [mul_le_mul_of_nonneg_right L.lo (norm_nonneg (w i))]
  obtain ⟨u,_,g,hg,ug⟩ := (isCompact_closedBall (0:Register N) (2*P)).tendsto_subseq' k.frequently
  have e := hx.comp hg.tendsto_atTop
  have a := (insideSpace N r).closed_of_finiteDimensional.mem_of_tendsto ug
    (Eventually.of_forall fun i => (hw (g i)).1)
  refine ⟨u,a,ge_of_tendsto ug (Eventually.of_forall fun i => (hw (g i)).2.1),?_,?_⟩
  · exact le_of_tendsto_of_tendsto (e.fst_nhds.const_smul L.keep)
      (ug.add (e.snd_nhds.smul tendsto_const_nhds)) (Eventually.of_forall fun i => (hw (g i)).2.2.1)
  · exact le_of_tendsto_of_tendsto (ug.const_smul L.keep) (v.comp hg.tendsto_atTop)
      (Eventually.of_forall fun i => (hw (g i)).2.2.2)

theorem integrate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Z : α → Register N} {E : α → ℝ} (iz : Integrable Z μ) (ie : Integrable E μ)
    (h : ∀ᵐ t ∂μ, Approx L r (Z t) (E t)) :
    Approx L r (∫ t, Z t ∂μ) (∫ t, E t ∂μ) := by
  let F := fun t => (Z t,E t)
  have i : Integrable F μ := iz.prodMk ie
  have q : (∫ t, F t ∂μ) ∈ cone L N r := by
    by_contra! bad
    obtain ⟨Λ,c,lt,low⟩ := geometric_hahn_banach_point_closed (convex L N r) (closed L N r) bad
    have hc : c < 0 := by simpa only [map_zero] using low 0 (zero L N r)
    have k : 0 ≤ᵐ[μ] fun t => Λ (F t) := by
      filter_upwards [h] with t ht
      change 0 ≤ Λ (F t)
      by_contra! a
      have e := low ((c/Λ (F t)) • F t) (ht.scale (div_nonneg_of_nonpos hc.le a.le))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ a.ne] at e
      exact lt_irrefl _ e
    have u := integral_nonneg_of_ae k
    rw [Λ.integral_comp_comm i] at u
    exact (lt.trans hc).not_ge u
  have a := (ContinuousLinearMap.fst ℝ (Register N) ℝ).integral_comp_comm i
  have b := (ContinuousLinearMap.snd ℝ (Register N) ℝ).integral_comp_comm i
  change (∫ t, Z t ∂μ) = (∫ t, F t ∂μ).1 at a
  change (∫ t, E t ∂μ) = (∫ t, F t ∂μ).2 at b
  rwa [a,b]

end Approx

end
end Theory.KitaevStrict.JW.Stages
