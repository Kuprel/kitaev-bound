import Kitaev.Upper.Commutator

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Conditional expectations and commutation on complementary sites -/

namespace JW

variable {N : ℕ} [NeZero N] {x y g t : Register N} {i j : ℤ}

theorem Site.distinct (hg : Site N i g) (ht : Site N j t) (hne : g ≠ t) :
    g*t=-(t*g) := by
  rcases hg with rfl|rfl <;> rcases ht with rfl|rfl
  · exact BB (fun h => hne (Bperiod h))
  · exact BC ..
  · exact CB ..
  · exact CC (fun h => hne (Cperiod h))

theorem complement_step (hg : Site N i g) (y : Register N) :
    Commute g (parityOp N * g * (y-avg g y)) := by
  have a : g * (y-avg g y) = -((y-avg g y)*g) := by
    rw [avg,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
      ← mul_assoc g (g*y),← mul_assoc g g,hg.sq,one_mul,mul_assoc _ g g,hg.sq,mul_one]
    module
  apply comm_two _ a
  rw [← mul_assoc,hg.anti,neg_mul]

theorem complement_ind (hx : EvenOp x) (s : Finset (Register N))
    (h : ∀ g ∈ s, (∃ i : ℤ, Site N i g) ∧ Commute g x)
    (hy : ∀ i g, Site N i g → g ∉ s → Commute g y) : Commute x y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    obtain ⟨z,hz⟩ := Ztests.scalar (N := N)
      (fun i => ((Commute.one_left _).add_left
        (((hy _ _ (siteB (i+0)) (by simp)).mul_left (hy _ _ (siteC i) (by simp))).smul_left
          Complex.I)).smul_left _) (fun i => hy _ _ (siteC i) (by simp))
    rw [hz]
    exact (Commute.one_right _).smul_right _
  | @insert g s gn ih =>
    obtain ⟨⟨i,hi⟩,hcx⟩ := h g (Finset.mem_insert_self ..)
    have u := fun (k : Register N) (hk : k ∈ s) => h k (Finset.mem_insert_of_mem hk)
    have a : ∀ j t, Site N j t → t ∉ s → Commute t (avg g y) := by
      intro j t ht hs
      by_cases v : t=g
      · rw [v];exact avg_comm hi.sq _
      · exact avg_preserve (ht.compat hi) hi.norm (hy _ _ ht (by simp [hs,v]))
    have b : ∀ j t, Site N j t → t ∉ s → Commute t (parityOp N*g*(y-avg g y)) := by
      intro j t ht hs
      by_cases v : t=g
      · rw [v];exact complement_step hi _
      · exact (show Commute t (parityOp N*g) from comm_two ht.anti (ht.distinct hi v)).mul_right
          ((hy _ _ ht (by simp [hs,v])).sub_right (a j t ht hs))
    have c := (hcx.symm.mul_right (show Commute x (parityOp N) from Commute.symm hx)).mul_right
      (ih u b)
    have v : g * parityOp N * (parityOp N*g*(y-avg g y)) = y-avg g y := by
      rw [← mul_assoc, ← mul_assoc,mul_assoc g (parityOp N) (parityOp N),Pi_sq,mul_one,
        hi.sq,one_mul]
    rw [v] at c
    simpa only [sub_add_cancel] using c.add_right (ih u a)

theorem commute_of_even (hx : EvenOp x)
    (h : ∀ i g, Site N i g → Commute g x ∨ Commute g y) : Commute x y := by
  classical
  let s := Finset.range N
  let f := (s.image fun j : ℕ => B N j) ∪ (s.image fun j : ℕ => C N j)
  refine complement_ind hx (f.filter (fun g => Commute g x)) ?_ ?_
  · intro g hg
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hg
    refine ⟨?_,v⟩
    rcases Finset.mem_union.mp u with u|u
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
      exact ⟨_,siteB _⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
      exact ⟨_,siteC _⟩
  · intro i g hg hs
    refine (h i g hg).resolve_left ?_
    intro u
    apply hs
    refine Finset.mem_filter.mpr ⟨?_,u⟩
    obtain ⟨j,lo,hi,he⟩ := inside_full (N := N) (a := 0) (i := i)
    have v : j.toNat ∈ s := Finset.mem_range.mpr (by omega)
    have w : Site N (j.toNat : ℤ) g := by rw [Int.toNat_of_nonneg lo]; exact hg.modEq he
    rcases w with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j : ℕ => B N j) v)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j : ℕ => C N j) v)

end JW

end
end Theory.KitaevStrict
