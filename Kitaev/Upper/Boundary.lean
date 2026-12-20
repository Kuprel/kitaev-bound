import Kitaev.Upper.Wave

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Boundary estimates for an interaction crossing the edge of an interval -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

def Exterior (m : ℕ) (g : Register N) := ∀ y, Off 0 m y → Commute y g

theorem disjoint (hy : Off j n y) (ey : EvenOp y) (far : m+n < rd N j) :
    Exterior m y := by
  intro x hx
  symm
  apply commute_of_even ey
  intro i g hg
  rcases lt_or_ge n (rd N (j-i)) with e|e
  · exact Or.inl (hy _ _ hg e)
  exact Or.inr (hx _ _ hg (by rw [zero_sub,rd_neg];have := rd_tri N j i;omega))

theorem interior (hy : Off j n y) (h : rd N j+n ≤ m) :
    Off 0 m y := by
  intro i g hg hi
  rw [zero_sub,rd_neg] at hi
  have a := rd_tri N i j
  rw [rd_symm] at a
  exact hy _ _ hg (by omega)

namespace Weight
variable {W : Weight} {K L : Register N} {I J : ℝ}

/-- Remove an interior and an exterior Hamiltonian at every cut.  Only
the commutator with the remaining boundary interaction needs estimating. -/
def Rate (W : Weight) (K : Register N) (J : ℝ) : Prop :=
  ∀ (x : Register N) (D : ℝ), W.Has x D → ∀ m : ℕ,
    ∃ G H : Register N, IsSelfAdjoint G ∧ IsSelfAdjoint H ∧ Off 0 m G ∧ Exterior m H ∧
      ‖br (K-(G+H)) x‖ * W.w (m+1) ≤ J*D

theorem Rate.mono (h : W.Rate K I) (v : I ≤ J) : W.Rate K J := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := h _ _ hx m
  exact ⟨G,H,a,b,c,d,r.trans (mul_le_mul_of_nonneg_right v ((norm_nonneg _).trans hx.1))⟩

theorem Rate.add (hk : W.Rate K I) (hl : W.Rate L J) :
    W.Rate (K+L) (I+J) := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := hk _ _ hx m
  obtain ⟨A,B,e,f,g,h,s⟩ := hl _ _ hx m
  refine ⟨G+A,H+B,a.add e,b.add f,fun i t ht hi => (c i t ht hi).add_right (g i t ht hi),
    fun z hz => (d z hz).add_right (h z hz),?_⟩
  rw [show K+L-(G+A+(H+B))=(K-(G+H))+(L-(A+B)) by abel,br_add',add_mul]
  apply (mul_le_mul_of_nonneg_right (norm_add_le ..) (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add r s

theorem Rate.neg (hk : W.Rate K I) : W.Rate (-K) I := by
  intro x D hx m
  obtain ⟨G,H,a,b,c,d,r⟩ := hk _ _ hx m
  refine ⟨-G,-H,a.neg,b.neg,fun i t ht hi => (c i t ht hi).neg_right,
    fun z hz => (d z hz).neg_right,?_⟩
  rw [show br (-K-(-G+ -H)) x = -br (K-(G+H)) x by unfold br; noncomm_ring,norm_neg]
  exact r

theorem br_shift (hx : W.Has x D) (hy : Off j n y) (ey : EvenOp y)
    (a : m < rd N j + n) :
    ‖br y x‖ * W.w (m+1) ≤ 2*‖y‖*W.w (n+n)*D := by
  have hd := (norm_nonneg _).trans hx.1
  rcases lt_or_ge m (n+n) with h|h
  · have z := W.pos (n+n)
    exact (mul_le_mul (br_norm ..) (W.mono h) (W.pos _).le (by positivity)).trans
      (by rw [mul_right_comm];gcongr;exact hx.1)
  let k := m-(n+n)
  have t := W.mul (k+1) (n+n)
  rw [show k+1+(n+n)=m+1 by dsimp [k];omega] at t
  obtain ⟨z,hz,kz⟩ := closest k x
  have c := disjoint hy ey (m:=k) (by dsimp [k];omega) z hz
  have w := br_norm y (x-z)
  rw [br_sub,br_eq c.symm,sub_zero,kz] at w
  calc
    _ ≤ (2*‖y‖*tail k x)*(W.w (k+1)*W.w (n+n)) :=
      mul_le_mul w t (W.pos _).le ((norm_nonneg _).trans w)
    _ = 2*‖y‖*W.w (n+n)*(tail k x * W.w (k+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx.2 _) (by have := W.pos (n+n);positivity)

theorem boundary_count (N : ℕ) [NeZero N] (m n : ℕ) :
    ((Finset.range N).filter (fun j : ℕ => m < rd N j+n ∧ rd N j ≤ m+n)).card ≤ 4*n := by
  have hi := rd_sum_self (N:=N) (fun p => if m < p+n ∧ p ≤ m+n then 1 else 0)
    (by intro p;split <;> norm_num)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hi
  have sub : (Finset.range N).filter (fun p => m < p+n ∧ p ≤ m+n) ⊆
      Finset.Ico (m+1-n) (m+1+n) := by
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr (by omega)
  have l := Finset.card_le_card sub
  rw [Nat.card_Ico] at l
  apply (show _ ≤ 2 * ((Finset.range N).filter (fun p => m < p+n ∧ p ≤ m+n)).card
    by exact_mod_cast hi).trans
  omega

theorem local_rate (W : Weight) (hy : Off 0 n y) (ey : EvenOp y) (sy : IsSelfAdjoint y) :
    W.Rate ((shift N).S y) (8*(n:ℝ)*W.w (n+n)*‖y‖) := by
  intro x D hx m
  let a (j : ℕ) := (shift N).t j y
  let L := (Finset.range N).filter fun j : ℕ => rd N j + n ≤ m
  let R := (Finset.range N).filter fun j : ℕ => m+n < rd N j
  let F := (Finset.range N).filter fun j : ℕ => m < rd N j+n ∧ rd N j ≤ m+n
  have sa (s : Finset ℕ) : IsSelfAdjoint (∑ j ∈ s, a j) := by
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun j _ => (sy.map _).star_eq
  refine ⟨_,_,sa L,sa R,fun i g hg hi => Commute.sum_right L a g (fun j hj =>
    interior (hy.shift j) (Finset.mem_filter.mp hj).2 _ _ hg hi),
    fun z hz => Commute.sum_right R a z (fun j hj =>
      disjoint (hy.shift j) (ey.shift j) (Finset.mem_filter.mp hj).2 _ hz),?_⟩
  have split : (shift N).S y - ((∑ j ∈ L, a j) + ∑ j ∈ R, a j) = ∑ j ∈ F, a j := by
    unfold L R F
    rw [Shift.S,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
        ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a]
    split_ifs <;> first | omega | abel
  rw [split,br_sum']
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (W.pos _).le).trans
  rw [Finset.sum_mul]
  have c : (F.card:ℝ) ≤ 4*n := by exact_mod_cast boundary_count N m n
  calc
    _ ≤ ∑ _j ∈ F, 2*‖y‖*W.w (n+n)*D := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Shift.norm_t] using
        br_shift hx (hy.shift j) (ey.shift j) (Finset.mem_filter.mp hj).2.1
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have := W.pos (n+n)
      have hd := (norm_nonneg _).trans hx.1
      exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)

end Weight
end JW

end
end Theory.KitaevStrict
