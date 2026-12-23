import Kitaev.Cone.Distance

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local operators and their distance from a given operator -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m : ℕ} {s : ℝ}

/-- An operator that commutes with all generators at a distance larger than `m` from `j`. -/
def Off (j : ℤ) (m : ℕ) (x : Register N) : Prop :=
  ∀ i g, Site N i g → m < rd N (j-i) → Commute g x

theorem EvenOp.shift (hx : EvenOp x) (j : ℤ) : EvenOp ((JW.shift N).t j x) := by
  let v := (JW.shift N).t j (parityOp N)
  have hv (i : ℤ) (g : Register N) (hg : Site N i g) : g*v=-(v*g) := by
    simpa only [v,map_mul,map_neg,Shift.add,add_neg_cancel,Shift.t0] using
      congrArg ((JW.shift N).t j) (hg.shift (-j)).anti
  have a (i : ℤ) (g : Register N) (hg : Site N i g) : Commute g (parityOp N*v) :=
    comm_two hg.anti (hv i g hg)
  obtain ⟨z,hz⟩ := Ztests.scalar (N := N)
    (fun i => ((Commute.one_left _).add_left
      (((a _ _ (siteB (i+0))).mul_left (a _ _ (siteC i))).smul_left Complex.I)).smul_left _)
    (fun i => a _ _ (siteC i))
  have t : Commute v ((JW.shift N).t j x) := by
    simpa only [map_mul] using! congrArg ((JW.shift N).t j) (Commute.eq hx)
  have b : Commute (parityOp N*v) ((JW.shift N).t j x) := by
    rw [hz]
    exact (Commute.one_left _).smul_left _
  have sq : v*v=1 := by dsimp only [v];rw [← map_mul, Pi_sq,map_one]
  have w := b.mul_left t
  rw [mul_assoc,sq,mul_one] at w
  exact w

/-- The linear space of radius-m observables in the graded representation. -/
def insideSpace (N : ℕ) [NeZero N] (m : ℕ) : Submodule ℝ (Register N) where
  carrier := {x | Off 0 m x}
  zero_mem' _ _ _ _ := Commute.zero_right _
  add_mem' h k i g hg hi := (h i g hg hi).add_right (k i g hg hi)
  smul_mem' c _ h i g hg hi := (h i g hg hi).smul_right c

/-- The distance of an operator from the operators of radius `m`. -/
def tail (m : ℕ) (x : Register N) : ℝ := ‖(insideSpace N m).mkQL x‖

theorem tail_inf (m : ℕ) (x : Register N) :
    tail m x = Metric.infDist x (insideSpace N m : Set (Register N)) :=
  QuotientAddGroup.norm_mk (S:=(insideSpace N m).toAddSubgroup) _

theorem tail_le (h : Off 0 m y) : tail m x ≤ ‖x-y‖ := by
  rw [tail_inf, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (show y ∈ insideSpace N m from h)

theorem closest (m : ℕ) (x : Register N) :
    ∃ y : Register N, Off 0 m y ∧ ‖x-y‖ = tail m x := by
  obtain ⟨y,hy,h⟩ := (insideSpace N m).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(insideSpace N m).zero_mem⟩ x
  exact ⟨y, hy, by rw [tail_inf,h,dist_eq_norm]⟩

/-! ### The local supercharge -/

theorem p_comm {x : Register N} (b : Commute x (Z N 0)) :
    Commute x (1-(p N).e 0) :=
  negR (((Commute.one_right _).add_right b).smul_right (1/2:ℝ))

theorem PiX : Commute (parityOp N) (X N 1) := by
  apply Commute.symm
  exact (show Commute (B N (1+1)*C N 1) (parityOp N) from by
    show _*_=_*_
    rw [mul_assoc,PiC,mul_neg,← mul_assoc,PiB,neg_mul,neg_neg,mul_assoc]).smul_left (-Complex.I)

theorem far_site (hg : Site N i g) (hi : 2 < rd N (0-i)) :
    Commute g (Z N 0) ∧ Commute g (X N 1) := by
  rw [zero_sub,rd_neg] at hi
  have h (k : ℤ) (hk : k.natAbs ≤ 2) : ¬Int.ModEq N i k :=
    fun e => (not_le_of_gt hi) ((rd_le e).trans hk)
  rcases hg with rfl|rfl
  · exact ⟨B_test (h _ (by decide)) _,B_test (h _ (by decide)) _⟩
  · exact ⟨C_test (h _ (by decide)) _ _,C_test (h _ (by decide)) _ _⟩

theorem offr (s : ℝ) : Off 0 2 (r N s 0 * parityOp N) := by
  intro i g hg hi
  have t : Commute g (a N s 0) := (p_comm (far_site hg hi).1).add_right
    ((Commute.one_right _).smul_right _)
  have e : g * B N (0+1) = -(B N (0+1)*g) := by
    rcases hg with rfl|rfl
    · rw [zero_sub,rd_neg] at hi
      exact BB (fun h => by have := rd_le h; omega)
    · exact CB ..
  have u : g*r N s 0 = -(r N s 0*g) := by
    rw [r,← mul_assoc,t.eq,mul_assoc,e,mul_neg,mul_assoc]
  exact comm_two u hg.anti

end JW

end
end Theory.KitaevStrict
