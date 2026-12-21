import Kitaev.Stages.Reach

/-!
# Counting crossings on the periodic chain

Choose one shortest integer representative for each translate.
Each unsigned distance can occur at most once with each sign.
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

theorem cross_one (hq : 1/8 ≤ q) (N m n : ℕ) :
    ∑ j ∈ range N, crossing hq m n j ≤ crossCost q n := by
  let a := (range N).filter fun r => m < r+n ∧ r ≤ m+n
  let b (r : ℕ) := m+n-r
  let g (r : ℕ) := (expWeight hq).w (r+1)
  have u : Set.InjOn b (↑a) := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    unfold b at e
    omega
  have h : a.image b ⊆ range (2*n) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hi).2
    rw [Finset.mem_range]
    unfold b;omega
  unfold crossing
  rw [← sum_filter]
  change ∑ i ∈ a, g (b i) ≤ _
  rw [← sum_image (f:=g) u]
  apply (sum_le_sum_of_subset_of_nonneg h
    (fun _ _ _ => ((expWeight hq).pos _).le)).trans
  apply (ew_sum hq (2*n)).trans_eq
  simp only [expWeight,crossCost,Nat.cast_mul,Nat.cast_ofNat]

theorem signed_count (N : ℕ) [NeZero N] (hq : 1/8 ≤ q) {F : ℕ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ (j : ℕ) (k : ℤ), Int.ModEq N j k → k.natAbs = rd N j →
      F j ≤ (if 0 ≤ k then a else b)*crossing hq m n (rd N j)) :
    ∑ j ∈ range N, F j ≤ (a+b)*crossCost q n := by
  choose z hz hu using fun j : ℕ => rd_repr N j
  let g (j : ℕ) := (rd N j,decide (0 ≤ z j))
  let f (u : ℕ × Bool) := (if u.2 then a else b)*crossing hq m n u.1
  have inj : Set.InjOn g (↑(range N)) := by
    intro j hj k hk he
    have t := congrArg Prod.fst he
    have v := congrArg Prod.snd he
    change rd N j = rd N k at t
    change decide (0 ≤ z j) = decide (0 ≤ z k) at v
    have c : z j = z k := by
      simp only [decide_eq_decide] at v
      have := hu j
      have := hu k
      omega
    have w := (hz j).trans (c ▸ (hz k).symm)
    have := mem_range.mp hj
    have := mem_range.mp hk
    have := mod_ident w (by omega) (by omega)
    omega
  have sub : (range N).image g ⊆ range N ×ˢ (univ : Finset Bool) := by
    intro u h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (rd_lt _),mem_univ _⟩
  have w (j : ℕ) : F j ≤ f (g j) := by simpa [f,g] using h j _ (hz j) (hu j)
  apply (sum_le_sum (s:=range N) fun j _ => w j).trans
  rw [← sum_image (f:=f) inj]
  apply (sum_le_sum_of_subset_of_nonneg sub (f:=f) (by
    intro u _ _
    unfold f crossing
    apply mul_nonneg
    · split <;> assumption
    · split
      · exact ((expWeight hq).pos _).le
      · exact le_rfl)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cross_one hq N m n) (add_nonneg ha hb))
  rw [sum_product,mul_sum]
  apply sum_le_sum
  intro j _
  simp [f,add_mul]

theorem budget_large (hq : 1/8 ≤ q) (hn : 2*M < n) :
    (n:ℝ) ≤ fence q M * crossCost q n := by
  have hp : 0 < 1300*q := by linarith
  have a : 0 ≤ n/(1300*q) := by positivity
  have b : 1 ≤ exp (n/(1300*q)) := one_le_exp_iff.mpr a
  have v : exp ((M+1)/(1300*q)) ≤ exp (n/(1300*q)) := by
    rw [exp_le_exp]
    gcongr
    exact_mod_cast (by omega : M+1 ≤ n)
  have d : (n:ℝ) ≤ 1300*q*(exp (n/(1300*q))-1) := by
    rw [← div_le_iff₀' hp]
    linarith [add_one_le_exp (n/(1300*q))]
  have e : fence q M = (exp ((M+1)/(1300*q)))⁻¹ := by
    rw [← exp_neg,fence,edge]
    push_cast;congr 1;ring
  rw [e,le_inv_mul_iff₀ (exp_pos _)]
  apply (mul_le_mul v d (by positivity) (by positivity)).trans
  rw [crossCost,show 2*(n:ℝ)/(1300*q)=n/(1300*q)+n/(1300*q) by ring,exp_add]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr b),one_le_pow₀ (n:=2) b]

end Side

end
end Theory.KitaevStrict.JW.Stages
