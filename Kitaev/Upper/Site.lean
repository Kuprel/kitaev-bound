import Kitaev.Upper.MatrixElement

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### The correction annihilates both product vacua before summing translates -/

section Sectors
variable {A : Type*} [CStarAlgebra A] {H x : A}

theorem low_comm [SpectralWeight] (h : IsSelfAdjoint H) {u : A} (hu : Commute u H) (hv : Commute u x) :
    Commute u (low H x) := by
  have e : (bracketL u) (low H x) = low H 0 := low_cov _ h fun t => by
    change br u (evolve H t x) = _
    rw [br_eq (evolve_comm h hu hv _),evolve,adj_zero]
  apply sub_eq_zero.mp
  change br u _ = _
  exact e.trans (by simp [low,evolve])

variable {N : ℕ} [NeZero N] [PartialOrder A] [StarOrderedRing A]
    {T : Shift N A} {C : Cells T} {u : ℤ → A}

theorem Frame.kill_site (F : Frame C u) {y : A} (c : Commute C.vac y)
    (h : T.S y * C.vac = 0) : y * C.vac = 0 := by
  have a := F.vac_id y
  rw [mul_assoc,h,mul_zero,c.eq,mul_assoc,pm C.vP_all] at a
  exact (smul_eq_zero.mp a.symm).resolve_left (by exact_mod_cast (NeZero.ne N))

end Sectors

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

/-- Every parameter reached so far has the required block structure. -/
def History (N : ℕ) [NeZero N] (s : ℝ) := ∀ x : ℝ, Good N (max 0 (min x s))

theorem history_iff (hs : 0 ≤ s) : History N s ↔ ∀ x ∈ Icc 0 s, Good N x := by
  constructor
  · intro g x hx
    simpa only [min_eq_left hx.2, max_eq_right hx.1] using g x
  · intro g x
    exact g _ ⟨le_max_left ..,max_le hs (min_le_right ..)⟩

theorem history_closed (hN : 2 < N) : IsClosed {s : ℝ | History N s} := by
  have eq : {s : ℝ | History N s} =
      ⋂ x : ℝ, (fun s => max 0 (min x s)) ⁻¹' {t | Good N t} := by
    ext s
    simp only [History,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [eq]
  apply isClosed_iInter
  intro x
  exact (good_closed hN).preimage (continuous_const.max (continuous_const.min continuous_id))

theorem portion_blocks (hn : 1073741824 ≤ N) (g : Good N s) :
    Commute (P N) (portion N s) ∧ Commute (parityOp N) (portion N s) := by
  have hN : 2 < N := by omega
  have h := (path hN).unit s
  constructor
  · rw [portion,low_adj (Hself hN _) h]
    apply Commute.smul_right
    exact low_split (proj (by omega)) (moved_sa hN _) g.2 g.1 (adj_sa _ (input_sa (size_ok hn) s))
  · have ev : EvenOp (inputH N s) := (Taper.local_even (by omega) _ _).shift (-12000)
    have e := adj_comm h (low_comm (Hself hN s) (PiH hN s) ev)
    rw [adj_fixed h (PiU hN _)] at e
    exact e.smul_right _

theorem correction_comm (hN : 2 < N) (hs : 0 ≤ s) {u : Register N}
    (a : ∀ t ∈ Icc 0 s, Commute u (portion N t)) (c : ℝ) :
    Commute u (errorSite N s c) := by
  have e : Commute u (increment N s) := by
    apply sub_eq_zero.mp
    change (bracketL u) (increment N s) = 0
    rw [increment,← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((portion_cont hN).intervalIntegrable _ _)]
    apply Eq.trans _ (intervalIntegral.integral_zero (a:=0) (b:=s) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact br_eq (a t ht)
  exact ((Commute.one_right u).smul_right _).sub_right e

theorem common_cancellation (hn : 1 < N) {x : Register N}
    (a : Commute (P N) x) (b : Commute (parityOp N) x)
    (z : (shift N).S x * P N = 0) : x * P N = 0 := by
  let S := system hn
  have d := b.mul_left a
  have p_id : (p N).vac = (1/2:ℝ) • (P N + parityOp N * P N) := by
    rw [P,mul_add,PiQ.1,PiP.1]
    module
  have q_id : (q N).vac = (1/2:ℝ) • (P N - parityOp N * P N) := by
    rw [P,mul_add,PiQ.1,PiP.1]
    module
  have cp : Commute (p N).vac x := by rw [p_id];exact (a.add_left d).smul_left _
  have cq : Commute (q N).vac x := by rw [q_id];exact (a.sub_left d).smul_left _
  have t := S.Zkill z
  have cp' : x * (p N).vac = 0 := S.fz.kill_site cp t.1
  have cq' : x * (q N).vac = 0 := S.fx.kill_site cq t.2
  change x * P N = 0
  rw [P,mul_add,cq',cp',zero_add]

/-- Separate the two rank-one sectors by their parity eigenvalues.
The shift sum kills each sector, so the compression of one summand vanishes. -/
theorem site_cancellation (hn : 1073741824 ≤ N) (hs : 0 ≤ s) (g : History N s) :
    errorSite N s (level N s) * P N = 0 := by
  have hN : 2 < N := by omega
  let x := errorSite N s (level N s)
  have k := (history_iff hs).mp g
  have a : Commute (P N) x :=
    correction_comm hN hs (fun t ht => (portion_blocks hn (k t ht)).1) _
  have b : Commute (parityOp N) x :=
    correction_comm hN hs (fun t ht => (portion_blocks hn (k t ht)).2) _
  have z : (shift N).S x * P N = 0 := by
    unfold x
    rw [sum_errorSite hN,sub_mul,annihilate hN,smul_mul_assoc,sub_mul,
      level_eq hN (k s (right_mem_Icc.mpr hs)),smul_mul_assoc,one_mul,sub_self,smul_zero,sub_zero]
  exact common_cancellation (by omega) a b z

end JW

end
end Theory.KitaevStrict
