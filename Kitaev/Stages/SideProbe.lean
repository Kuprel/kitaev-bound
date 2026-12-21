import Kitaev.Stages.Tally

/-!
# Two-sided bounds for the quotient by the free evolutions

For terms larger than the auxiliary interval use the total number
of translates that meet the cut. For the shorter terms sum the two
geometric progressions separately.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Side

variable {N : ℕ} [NeZero N] {M m n r : ℕ} {A B q : ℝ} {i j σ : ℤ} {x y : Register N}


open Finset

theorem free_zero (m : ℕ) (hy : Off j n y) (ey : EvenOp y) (sy : IsSelfAdjoint y)
    (h : ¬(m < rd N j+n ∧ rd N j ≤ m+n)) (x : Register N) :
    (freeSpace m x).mkQL (br x y) = 0 := by
  have v : br x y ∈ freeSpace m x := by
    by_cases b : rd N j+n ≤ m
    · exact ⟨y,0,sy,IsSelfAdjoint.zero _,interior hy b,fun _ _ => Commute.zero_right _,
        by rw [add_zero]⟩
    exact ⟨0,y,IsSelfAdjoint.zero _,sy,fun _ _ _ _ => Commute.zero_right _,
      disjoint hy ey (by omega),by rw [zero_add]⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr v

def entry (m : ℕ) (x y : Register N) (j : ℕ) :=
  ‖(freeSpace m x).mkQL (br x ((shift N).t j y))‖

theorem narrow (hx : Has q M x A B) (hq : 1/8 ≤ q) (hN : 12*M ≤ N)
    (hm : m ≤ M) (hn : n ≤ 2*M) (hi : i.natAbs ≤ m)
    (hy : Off 0 n y) (ey : EvenOp y) (sy : IsSelfAdjoint y) :
    ∑ j ∈ range N, entry m ((shift N).t i x) y j ≤
      4*slopeBound q M A B m i * crossCost q n*‖y‖ := by
  have a := hx.nonneg
  have b := a.trans hx.le
  have c (j : ℤ) : 0 ≤ 2*‖y‖*side q M A B m j :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg a (edge_pos ..).le)
      (mul_nonneg (by positivity) (fence_pos ..).le))
  refine le_trans (signed_count N (m:=m) (n:=n) hq (c i) (c (-i)) ?_) ?_
  · intro j k e v
    by_cases h : m < rd N j+n ∧ rd N j ≤ m+n
    · rw [crossing,if_pos h,ite_mul]
      apply (Submodule.Quotient.norm_mk_le (freeSpace m ((shift N).t i x))
        (br ((shift N).t i x) ((shift N).t j y))).trans
      split
      · have u : Int.ModEq N j (1*(rd N j:ℤ)) := by rwa [show 1*(rd N j:ℤ)=k by omega]
        simpa only [one_mul,mul_assoc] using
          hx.crosses hq hN hm hn hi (Or.inl rfl) u h.2 hy ey
      · have u : Int.ModEq N j (-1*(rd N j:ℤ)) := by
          rwa [show -1*(rd N j:ℤ)=k by rw [neg_mul,one_mul];omega]
        simpa only [neg_mul,one_mul,mul_assoc] using
          hx.crosses hq hN hm hn hi (Or.inr rfl) u h.2 hy ey
    rw [entry,free_zero m (hy.shift j) (ey.shift j) (sy.map _) h,
      norm_zero,crossing,if_neg h,mul_zero]
  · unfold side slopeBound spread
    ring_nf
    exact le_rfl

theorem wide (hx : Has q M x A B) (hq : 1/8 ≤ q)
    (hm : m ≤ M) (hn : 2*M < n) (i : ℤ)
    (hy : Off 0 n y) (ey : EvenOp y) (sy : IsSelfAdjoint y) :
    ∑ j ∈ range N, entry m ((shift N).t i x) y j ≤
      4*slopeBound q M A B m i * crossCost q n*‖y‖ := by
  have a := hx.nonneg
  have b := a.trans hx.le
  let F := (range N).filter fun j : ℕ => rd N (0-(j:ℤ)) ≤ m+n
  have sub : F ⊆ range N := filter_subset ..
  have w : (F.card:ℝ) ≤ 4*n := by
    have v := rd_count (N:=N) 0 (m+n)
    have u : F.card ≤ 4*n := v.trans (by omega : 2*(m+n+1) ≤ 4*n)
    exact_mod_cast u
  have k : 2*B*fence q M ≤ slopeBound q M A B m i := by
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by positivity) (spread_pos ..).le))
    gcongr
    · exact (fence_pos ..).le
    · norm_num
  rw [← sum_subset sub (by
    intro j hj h
    have v : ¬ (m < rd N j+n ∧ rd N j ≤ m+n) := by
      simp only [F,mem_filter,hj,zero_sub,rd_neg,true_and] at h
      exact fun u => h u.2
    rw [entry,free_zero m (hy.shift j) (ey.shift j) (sy.map _) v,norm_zero])]
  apply le_trans (b:=∑ _j ∈ F, 2*B*‖y‖)
  · apply sum_le_sum
    intro j _
    apply (Submodule.Quotient.norm_mk_le _ _).trans
    apply (br_norm ..).trans
    rw [Shift.norm_t,Shift.norm_t]
    gcongr
    exact hx.norm.trans hx.le
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 2*B*‖y‖)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4))
      (cross_nn hq n)) (norm_nonneg y))
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (budget_large hq hn) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 2*B*‖y‖)).trans_eq
  ring

theorem probe (hx : Has q M x A B) (hq : 1/8 ≤ q) (hN : 12*M ≤ N)
    (hm : m ≤ M) (hi : i.natAbs ≤ m) :
    Probe (cutL m ((shift N).t i x)) (slopeBound q M A B m i) (crossCost q) := by
  have p := hx.nonneg
  have u := p.trans hx.le
  refine ⟨add_nonneg (mul_nonneg (by positivity) (spread_pos ..).le)
    (mul_nonneg (by positivity) (fence_pos ..).le),cross_nn hq,cross_grow hq,?_⟩
  intro n y hy ey sy
  let v := (shift N).t i x
  change ‖(freeSpace m v).mkQL (bracketL v ((shift N).S y))‖ ≤ _
  rw [Shift.S,map_sum,map_sum]
  apply (norm_sum_le ..).trans
  rcases le_or_gt n (2*M) with hn|hn
  · exact narrow hx hq hN hm hn hi hy ey sy
  · exact wide hx hq hm hn i hy ey sy

end Side

end
end Theory.KitaevStrict.JW.Stages
