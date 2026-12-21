import Kitaev.Upper.CutRate

/-!
# A finer geometric localization estimate

The radius increases by seven sites at each cut. The exponentially
weighted cost grows by a factor at most 8/5 even at the first cut.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Fine

variable {N : ℕ} [NeZero N] {x : Register N} {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {c : ℕ → ℝ} {D q : ℝ}

def Gentle (c : ℕ → ℝ) := ∀ n, 14 ≤ n → c (n+7) ≤ 8/5*c n

theorem cross (hq : 1/8 ≤ q) : Gentle (crossCost q) := by
  intro n hn
  have p : 0 < q := by linarith
  have x : 14/(1300*q) ≤ 9/100 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e : exp (14/(1300*q)) ≤ 11/10 := by
    have m := add_one_le_exp (-(14/(1300*q)))
    rw [exp_neg] at m
    have l : 10/11 ≤ (exp (14/(1300*q)))⁻¹ := by linarith
    rw [← one_div,le_div_iff₀ (by positivity)] at l
    linarith
  have f : exp (14/(1300*q)) ^ 2 ≤ exp (2*n/(1300*q)) := by
    have v : (14:ℝ) ≤ n := by exact_mod_cast hn
    rw [sq,← exp_add,exp_le_exp,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  unfold crossCost
  rw [show 2*↑(n+7:ℕ)/(1300*q)=2*(n:ℝ)/(1300*q)+14/(1300*q) by push_cast;ring,
    exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : 1 ≤ exp (2*n/(1300*q)) := one_le_exp_iff.mpr (by positivity)
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr a),sq_nonneg (exp (14/(1300*q))-1)]

theorem full (hq : 1/8 ≤ q) (m : ℕ) : Gentle (fullCost q m) := by
  intro n _
  unfold fullCost
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) n]

theorem small_steps (g : Gentle c) (hn : 14 ≤ n) (k : ℕ) :
    c (n+7*k) ≤ (8/5:ℝ)^k*c n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc]
    exact (g _ (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem localize {v ε : ℝ} (p : Probe L D c) (g : Gentle c) (hε : 0 ≤ ε) (hn : 14 ≤ n)
    (hl : IsSelfAdjoint x) (he : EvenOp x) (hx : ‖x‖ ≤ v)
    (a : ∀ k : ℕ, tail (n+7*k) x ≤ ε*(1/60:ℝ)^k) :
    ‖L x‖ ≤ 4*D*c n*(v+27/10*ε) := by
  have hd := p.pos
  have hc := p.nn n
  have z (k : ℕ) (y : Register N) (hy : Off 0 (n+7*k) y) (ey : EvenOp y)
      (sy : IsSelfAdjoint y) (b : ‖y-x‖ ≤ ε*(1/60:ℝ)^k) :
      ‖L y‖ ≤ 4*D*c n*(v+27/10*ε-17/10*ε*(2/75:ℝ)^k) := by
    induction k generalizing y with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one] at hy b ⊢
      exact (p.bound _ y hy ey sy).trans (mul_le_mul_of_nonneg_left
        (by linarith [norm_le_norm_sub_add y x]) (by positivity))
    | succ k ih =>
      obtain ⟨v,hv,sv,ev,d⟩ := even_closest hl he (n+7*k)
      have dv := d.trans (a k)
      have f : ‖y-v‖ ≤ 61/60*ε*(1/60:ℝ)^k := by
        rw [pow_succ] at b
        linarith [norm_sub_le_norm_sub_add_norm_sub y x v,norm_sub_rev v x,norm_nonneg (y-x)]
      have g : ‖L (y-v)‖ ≤ 4*D*((8/5:ℝ)^(k+1)*c n)*(61/60*ε*(1/60:ℝ)^k) := by
        apply (p.bound _ _ (hy.sub (hv.mono (by omega)))
          (Commute.sub_right ey ev) (sy.sub sv)).trans
        exact mul_le_mul (mul_le_mul_of_nonneg_left (small_steps g hn _) (by positivity))
          f (norm_nonneg _) (by positivity)
      rw [map_sub] at g
      apply (norm_le_norm_sub_add (L y) (L v)).trans
      apply (add_le_add g (ih v hv ev sv dv)).trans
      rw [pow_succ,pow_succ,show (2/75:ℝ)^k = (8/5:ℝ)^k*(1/60:ℝ)^k by rw [← mul_pow];norm_num]
      linarith [show 0 ≤ D*c n*ε*(8/5:ℝ)^k*(1/60:ℝ)^k by positivity]
  apply (z N x (Off.full (by omega)) he hl (by rw [sub_self,norm_zero]; positivity)).trans
  linarith [show 0 ≤ D*c n*ε*(2/75:ℝ)^N by positivity]


end Fine
end
end Theory.KitaevStrict.JW.Stages
