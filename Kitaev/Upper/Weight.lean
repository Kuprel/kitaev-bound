import Kitaev.Upper.Support

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Even interactions and a weighted commutator estimate -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m : ℕ} {D : ℝ}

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

/-- Submultiplicative weights on distance. -/
structure Weight where
  w : ℕ → ℝ
  lo : ∀ d, 1 ≤ w d
  mono : Monotone w
  mul : ∀ a b, w (a+b) ≤ w a * w b

def exponential : Weight where
  w d := 2^d
  lo d := one_le_pow₀ (by norm_num)
  mono _ _ h := pow_le_pow_right₀ (by norm_num) h
  mul a b := (pow_add (2:ℝ) a b).le

namespace Weight
variable (W : Weight)
theorem pos (d : ℕ) : 0 < W.w d := lt_of_lt_of_le zero_lt_one (W.lo _)
end Weight

/-- The linear space of radius-m observables in the graded representation. -/
def insideSpace (N : ℕ) [NeZero N] (m : ℕ) : Submodule ℝ (Register N) where
  carrier := {x | Off 0 m x}
  zero_mem' _ _ _ _ := Commute.zero_right _
  add_mem' h k i g hg hi := (h i g hg hi).add_right (k i g hg hi)
  smul_mem' c _ h i g hg hi := (h i g hg hi).smul_right c

def tail (m : ℕ) (x : Register N) : ℝ := ‖(insideSpace N m).mkQL x‖

theorem tail_inf (m : ℕ) (x : Register N) :
    tail m x = Metric.infDist x (insideSpace N m : Set (Register N)) :=
  QuotientAddGroup.norm_mk (S:=(insideSpace N m).toAddSubgroup) _

theorem tail_nn (m : ℕ) (x : Register N) : 0 ≤ tail m x := norm_nonneg _

theorem tail_le (h : Off 0 m y) : tail m x ≤ ‖x-y‖ := by
  rw [tail_inf, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (show y ∈ insideSpace N m from h)

theorem tail_norm (m : ℕ) (x : Register N) : tail m x ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

theorem closest (m : ℕ) (x : Register N) :
    ∃ y : Register N, Off 0 m y ∧ ‖x-y‖ = tail m x := by
  obtain ⟨y,hy,h⟩ := (insideSpace N m).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(insideSpace N m).zero_mem⟩ x
  exact ⟨y, hy, by rw [tail_inf,h,dist_eq_norm]⟩

theorem tail_cont (m : ℕ) : Continuous (tail (N:=N) m) :=
  (insideSpace N m).mkQL.continuous.norm

theorem tail_compare (m : ℕ) (x y : Register N) :
    tail m x - tail m y ≤ ‖x-y‖ := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact tail_norm ..

namespace Weight
variable {W : Weight}

def Has (W : Weight) (x : Register N) (D : ℝ) : Prop :=
  ‖x‖ ≤ D ∧ ∀ m, tail m x * W.w (m+1) ≤ D

theorem Has.mono {b : ℝ} (h : W.Has x D) (v : D ≤ b) : W.Has x b :=
  ⟨h.1.trans v, fun m => (h.2 m).trans v⟩

theorem of_off (W : Weight) (h : Off 0 m x) (n : ‖x‖ ≤ D) :
    W.Has x (D*W.w m) := by
  have hd := (norm_nonneg _).trans n
  have hd' := n.trans (le_mul_of_one_le_right hd (W.lo m))
  refine ⟨hd', fun k => ?_⟩
  rcases lt_or_ge k m with e|e
  · exact mul_le_mul ((tail_norm ..).trans n) (W.mono e) (W.pos _).le hd
  · have r := tail_le (x:=x) (h.mono e)
    rw [sub_self,norm_zero] at r
    exact (mul_nonpos_of_nonpos_of_nonneg r (W.pos _).le).trans ((norm_nonneg _).trans hd')

end Weight

end JW

end
end Theory.KitaevStrict
