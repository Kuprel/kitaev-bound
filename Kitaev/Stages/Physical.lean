import Kitaev.Stages.Continue
import Kitaev.SpinGap

/-!
# Normalization and the thermodynamic limit

A covered interval of the continuation parameter yields an explicit
energy and gap estimate for the original periodic Hamiltonian.
The least zero is bounded using only the closed interval.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u : Register N} {X : Node} {α c k δ E : ℝ}

theorem Ready.doublet (z : Ready u X c) (hn : 2^30 ≤ N) (f : 0 ≤ k) (hk : k ≤ X.k)
    (e : 2*(1+X.s)*α = 1) :
    GroundDoublet (hamiltonian N α) (adj (star u) (P N)) ((2*α)^2*c)
      ((2*α)^2*(k*(123874/1000000))) := by
  have hN : 2 < N := by omega
  have hu := z.unit
  have hv := adj_star_mem hu
  have hp := proj (show 1 < N by omega)
  rw [ham_rescale hN _ _ e]
  refine ⟨⟨?_,adj_sa _ hp.isSelfAdjoint⟩,?_,?_,?_⟩
  · change adj _ _ * adj _ _ = _
    rw [← adj_mul hv,pm hp]
  · rw [adj,star_star,Matrix.trace_mul_comm,← mul_assoc,hu.1,one_mul,P,
      Matrix.trace_add,tr_q,tr_p]
    norm_num
  · have act := congrArg (adj (star u)) z.eigen
    rw [adj_mul hv,F,adj_cancel' hu,adj_smul] at act
    rw [smul_mul_assoc,act,smul_smul]
  · have l : (k*(123874/1000000)) • (1-P N) ≤ F u X.s - c • (1:Register N) := by
      have d := smul_le_smul_of_nonneg_left (reference_improved hn) f
      rw [smul_smul] at d
      exact d.trans ((smul_le_smul_of_nonneg_right hk (reference_pos hN)).trans z.lower)
    have bound : adj (star u) ((k*(123874/1000000)) • (1-P N)) ≤
        adj (star u) (F u X.s - c • (1:Register N)) :=
      star_left_conjugate_le_conjugate l _
    rw [adj_smul,adj_sub,adj_sub,F,adj_cancel' hu,adj_smul,
      adj_fixed hv (Commute.one_left _)] at bound
    rw [← smul_smul,← smul_smul ((2*α)^2) c,← smul_sub]
    exact smul_le_smul_of_nonneg_left bound (sq_nonneg _)

/-- A closed interval with one strict lower bound on all large-ring gaps. -/
structure Span (left δ : ℝ) : Prop where
  pos : 0 < left
  half : left ≤ 1/2
  delta : 0 < δ
  ring : ∀ α ∈ Icc left (1/2:ℝ), ∀ (N : ℕ) [NeZero N], 2^30 ≤ N →
    ∀ E : ℝ, ground N α E →
      (0 ≤ E ∧ (N : ℝ)^2*E ≤ (1/2:ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (hamiltonian N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (hamiltonian N α).toLin' (L : ℂ) →
        E + δ < L

variable {left : ℝ}

theorem span_of_cover (hx : 0 ≤ X.s) (hk : 0 ≤ X.k) (ep : left = 1/(2*(1+X.s)))
    (hd : 0 < δ) (below : δ < (2*left)^2*(X.k*(123874/1000000)))
    (cover : ∀ (N : ℕ) [NeZero N], 1073741824 ≤ N → Covers N X) : Span left δ := by
  have p : 0 < left := by rw [ep];positivity
  have h : left ≤ 1/2 := by rw [ep];gcongr;linarith
  refine ⟨p,h,hd,?_⟩
  intro α ha N inst hn E he
  have ap := p.trans_le ha.1
  have ae := ha.1
  rw [ep] at ae
  have a := (div_le_iff₀ (by positivity)).mp ae
  let b := (1-2*α)/(2*α)
  have hb : b ∈ Icc 0 X.s :=
    ⟨div_nonneg (by linarith [ha.2]) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  obtain ⟨Y,ey,ky,w,c,v⟩ := (cover N hn).2 b hb
  have e : 2*(1+Y.s)*α = 1 := by rw [ey];unfold b;field_simp;ring
  have D := v.doublet hn hk ky e
  have gm : δ < (2*α)^2*(X.k*(123874/1000000)) := by
    apply below.trans_le
    gcongr
    exact ha.1
  have g := hd.trans gm
  have ground_w := make_ground D.nonzero
    ((smul_nonneg g.le D.proj.one_sub.nonneg).trans D.gap) D.energy
  rw [ground_unique he ground_w]
  have t : (2*α)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith [ha.2])
  refine ⟨⟨mul_nonneg (sq_nonneg _) v.nonneg,?_⟩, D.dimension g,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left v.nonneg t)
      (sq_nonneg _)).trans v.tiny
  intro L ne eigen
  exact (add_lt_add_right gm _).trans_le (D.eigenvalue_gap ne eigen)

namespace Span
variable (v : Span left δ)
include v

theorem mem (ha : α ∈ Icc left (1/2:ℝ)) : α ∈ Icc 0 (1/2:ℝ) :=
  ⟨v.pos.le.trans ha.1,ha.2⟩

theorem zero (ha : α ∈ Icc left (1/2:ℝ)) : densityE α = 0 := by
  have r : Tendsto (fun n : ℕ => (1:ℝ) / ((n+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine le_antisymm (le_of_tendsto_of_tendsto (ring_limit (v.mem ha)) r ?_)
    (density_nonneg (v.mem ha))
  filter_upwards [eventually_ge_atTop (2^30 : ℕ)] with n hn
  obtain ⟨e,h⟩ := (v.ring α ha (n+3) (by omega) _ (ring_ground α n)).1
  have k : (1:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+3 by omega)
  exact div_le_div_of_nonneg_right
    ((le_mul_of_one_le_left e (one_le_pow₀ k)).trans
      (h.trans (by norm_num))) (by positivity)

theorem least {z : ℝ}
    (h : IsLeast {α : ℝ | α ∈ Icc 0 (1/2:ℝ) ∧ densityE α = 0} z) : z ≤ left :=
  h.2 ⟨⟨v.pos.le,v.half⟩,v.zero ⟨le_rfl,v.half⟩⟩

open KitaevPauli in
theorem pauli (ha : α ∈ Icc left (1/2:ℝ)) :
    restored α ∧ ∀ (N : ℕ) [NeZero N], 2^30 ≤ N → ∀ E : ℝ, sumGround N α E →
      (0 ≤ E ∧ (N : ℝ)^2 * E ≤ (1/2 : ℝ)^49) ∧
      Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 ∧
      ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + δ < L := by
  refine ⟨(restored_iff (v.mem ha)).mpr (v.zero ha),?_⟩
  intro N _ hN E hE
  have h : 2 < N := by omega
  rw [spinSum_eq h]
  exact v.ring _ ha N hN E ((sumGround_iff h α E).mp hE)

open KitaevPauli in
theorem all_sizes :
    ∃ g : ℝ, 0 < g ∧ ∀ α ∈ Icc left (1/2:ℝ),
      ∀ (N : ℕ) [NeZero N], 2 < N → KitaevPauli.Separated N α g := by
  refine remove_cutoff isCompact_Icc ?_ (D := δ) v.delta (k := 2^30) ?_
  · exact fun α h => ⟨lt_of_lt_of_le v.pos h.1,h.2⟩
  · intro α ha N _ hN E g L ne hv
    exact (((v.pauli ha).2 N hN E g).2.2 L ne hv).le

end Span

end
end Theory.KitaevStrict.JW.Stages
