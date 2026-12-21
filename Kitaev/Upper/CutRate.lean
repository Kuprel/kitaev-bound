import Kitaev.Upper.CutWeight

/-!
# Linear tests for the short and long parts of transport

At a fixed cut, quotient the commutator by all contributions of
interior and exterior Hamiltonians. This permits integration of the
crossing estimates without choosing representatives under the integral.
For the discarded times we bound the full commutator instead.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW
set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {x y : Register N} {m n : ℕ} {j : ℤ} {D q : ℝ}

def freeSpace (m : ℕ) (x : Register N) : Submodule ℝ (Register N) where
  carrier := {z | ∃ G H : Register N, IsSelfAdjoint G ∧ IsSelfAdjoint H ∧
    Off 0 m G ∧ Exterior m H ∧ br x (G+H) = z}
  zero_mem' := ⟨0,0,IsSelfAdjoint.zero _,IsSelfAdjoint.zero _,
    fun _ _ _ _ => Commute.zero_right _,fun _ _ => Commute.zero_right _,by simp [br]⟩
  add_mem' := by
    rintro z w ⟨G,H,a,b,c,d,rfl⟩ ⟨A,B,e,f,g,h,rfl⟩
    exact ⟨G+A,H+B,a.add e,b.add f,fun i t ht hi => (c i t ht hi).add_right (g i t ht hi),
      fun u hu => (d u hu).add_right (h u hu),by rw [add_add_add_comm,br_add]⟩
  smul_mem' := by
    rintro r z ⟨G,H,a,b,c,d,rfl⟩
    exact ⟨r • G,r • H,(IsSelfAdjoint.all _).smul a,(IsSelfAdjoint.all _).smul b,
      fun i t ht hi => (c i t ht hi).smul_right _,fun u hu => (d u hu).smul_right _,
      by rw [← smul_add,br_smul]⟩

instance free_closed (m : ℕ) (x : Register N) :
    IsClosed (freeSpace m x : Set (Register N)) :=
  (freeSpace m x).closed_of_finiteDimensional

def fullL (x : Register N) := (bracketL x).comp (shift N).sumL

def cutL (m : ℕ) (x : Register N) := (freeSpace m x).mkQL.comp (fullL x)

theorem rate_of_cut (hq : 1/8 ≤ q) {J : ℝ}
    (h : ∀ (x : Register N) D, (expWeight hq).Has x D → ∀ m,
      ‖cutL m x y‖ ≤ J*(D/(expWeight hq).w (m+1))) :
    (expWeight hq).Rate ((shift N).S y) J := by
  intro x D hx m
  let u := br x ((shift N).S y)
  obtain ⟨z,hz,e⟩ := (freeSpace m x).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(freeSpace m x).zero_mem⟩ u
  obtain ⟨G,H,a,b,c,d,rfl⟩ := hz
  refine ⟨G,H,a,b,c,d,?_⟩
  have r := h x D hx m
  change ‖Submodule.Quotient.mk (p:=freeSpace m x) u‖ ≤ _ at r
  have v : ‖Submodule.Quotient.mk (p:=freeSpace m x) u‖ =
      Metric.infDist u (freeSpace m x : Set (Register N)) :=
    QuotientAddGroup.norm_mk (S:=(freeSpace m x).toAddSubgroup) _
  rw [v,← mul_div_assoc] at r
  rw [br_rev,norm_neg,br_sub]
  apply (le_div_iff₀ ((expWeight hq).pos _)).mp
  rw [← dist_eq_norm]
  exact e.ge.trans r

theorem br_at (hq : 1/8 ≤ q) (hx : (expWeight hq).Has x D)
    (hy : Off j n y) (ey : EvenOp y) :
    ‖br x y‖ * (expWeight hq).w (rd N j - n) ≤ 2*D*‖y‖ := by
  by_cases b : rd N j ≤ n
  · rw [Nat.sub_eq_zero_of_le b,ew_zero,mul_one]
    exact (br_norm ..).trans (by gcongr;exact hx.1)
  let k := rd N j-n-1
  obtain ⟨z,hz,e⟩ := closest k x
  have c := disjoint hy ey (m:=k) (by unfold k;omega) z hz
  have h := br_norm y (x-z)
  rw [br_sub,br_eq c.symm,sub_zero,br_rev,norm_neg,e] at h
  rw [show rd N j - n = k+1 by unfold k;omega]
  apply (mul_le_mul_of_nonneg_right h ((expWeight hq).pos _).le).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (hx.2 k) (by positivity : 0 ≤ 2*‖y‖)).trans_eq
  ring

theorem cut_at (hq : 1/8 ≤ q) (hx : (expWeight hq).Has x D) (hy : Off j n y)
    (ey : EvenOp y) (sy : IsSelfAdjoint y) (m : ℕ) :
    ‖(freeSpace m x).mkQL (br x y)‖ ≤
      (2*(D/(expWeight hq).w (m+1))*‖y‖) * crossing hq m n (rd N j) := by
  have hd := (norm_nonneg _).trans hx.1
  have p := (expWeight hq).pos (m+1)
  by_cases a : m < rd N j+n ∧ rd N j ≤ m+n
  · apply (Submodule.Quotient.norm_mk_le (freeSpace m x) (br x y)).trans
    rw [crossing,if_pos a]
    let d := m+n-rd N j+1
    have b : (expWeight hq).w (m+1) ≤
        (expWeight hq).w (rd N j-n) * (expWeight hq).w d := by
      rw [← ew_add]
      exact (expWeight hq).mono (by unfold d;omega)
    apply le_of_mul_le_mul_right _ p
    apply (mul_le_mul_of_nonneg_left b (norm_nonneg (br x y))).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (br_at hq hx hy ey) ((expWeight hq).pos d).le).trans_eq
    unfold d
    field_simp
  have h : br x y ∈ freeSpace m x := by
    by_cases b : rd N j+n ≤ m
    · exact ⟨y,0,sy,IsSelfAdjoint.zero _,interior hy b,fun _ _ => Commute.zero_right _,
        by rw [add_zero]⟩
    exact ⟨0,y,IsSelfAdjoint.zero _,sy,fun _ _ _ _ => Commute.zero_right _,
      disjoint hy ey (by omega),by rw [zero_add]⟩
  have z : (freeSpace m x).mkQL (br x y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [z,norm_zero,crossing,if_neg a,mul_zero]

theorem full_at (hq : 1/8 ≤ q) (dx : ‖x‖ ≤ D)
    (hx : (expWeight hq).Has x (D*(expWeight hq).w m))
    (hy : Off j n y) (ey : EvenOp y) :
    ‖br x y‖ ≤ (2*D*‖y‖) * meeting hq m n (rd N j) := by
  rw [meeting]
  by_cases b : rd N j ≤ m+n
  · rw [Nat.sub_eq_zero_of_le b,ew_zero,div_one,mul_one]
    exact (br_norm ..).trans (by gcongr)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ ((expWeight hq).pos _)]
  apply le_of_mul_le_mul_left _ ((expWeight hq).pos m)
  have h := br_at hq hx hy ey
  rw [show rd N j-n=m+(rd N j-(m+n)) by omega,ew_add] at h
  linarith only [h]

theorem cut_probe (hq : 1/8 ≤ q) (hx : (expWeight hq).Has x D) (m : ℕ) :
    Probe (cutL m x) (D/(expWeight hq).w (m+1)) (crossCost q) := by
  have hd := (norm_nonneg _).trans hx.1
  have p := (expWeight hq).pos (m+1)
  refine ⟨by positivity,cross_nn hq,cross_grow hq,?_⟩
  intro n y hy ey sy
  change ‖(freeSpace m x).mkQL (bracketL x ((shift N).S y))‖ ≤ _
  rw [Shift.S,map_sum,map_sum]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (s:=Finset.range N) (fun i _ => cut_at hq hx (hy.shift i) (ey.shift i)
    (sy.map _) m)).trans
  simp only [Shift.norm_t,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (crossing_sum hq N m n)
    (by positivity : 0 ≤ 2*(D/(expWeight hq).w (m+1))*‖y‖)).trans_eq
  ring

theorem full_probe (hq : 1/8 ≤ q) (dx : ‖x‖ ≤ D)
    (hx : (expWeight hq).Has x (D*(expWeight hq).w m)) :
    Probe (fullL x) D (fullCost q m) := by
  have hd := (norm_nonneg _).trans dx
  refine ⟨hd,full_nn hq m,full_grow hq m,?_⟩
  intro n y hy ey _
  change ‖bracketL x ((shift N).S y)‖ ≤ _
  rw [Shift.S,map_sum]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (s:=Finset.range N) (fun i _ => full_at hq dx hx (hy.shift i) (ey.shift i))).trans
  simp only [Shift.norm_t,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (meeting_sum hq N m n)
    (by positivity : 0 ≤ 2*D*‖y‖)).trans_eq
  ring

end
end Theory.KitaevStrict.JW
