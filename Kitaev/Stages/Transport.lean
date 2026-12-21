import Kitaev.Stages.LocalSlope

/-!
# Propagation with two exponential rates

The two end terms grow at half the symmetric rate J. A remainder
at the far side of the ring is allowed to grow at twice J.
Iteration of a scalar excess gives both estimates at once.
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


variable {K U : ℝ → Register N} {t L J b : ℝ}

theorem envelope_deriv (q A B J t : ℝ) (m M : ℕ) (i : ℤ) :
    HasDerivAt (fun u => barrier q M (A*exp (J/2*u)) (B*exp (2*J*u)) m i)
      (J*slopeBound q M (A*exp (J/2*t)) (B*exp (2*J*t)) m i) t := by
  have f := (((hasDerivAt_id' t).const_mul (J/2)).exp.const_mul A).mul_const (spread q m i)
  have g := ((((hasDerivAt_id' t).const_mul (2*J)).exp.const_mul B).const_mul 2).mul_const (fence q M)
  unfold barrier slopeBound
  convert f.add g using 1 <;> first | rfl | ring

theorem contract (hj : 0 ≤ J) (ht : t ∈ Icc 0 L) (hb : 0 ≤ b) {z : ℝ}
    (hz : z ≤ 2*J) :
    (A+b)*exp (z*t) - b ≤ (A+(1-exp (-(2*J*L)))*b)*exp (z*t) := by
  have e : exp (-(2*J*L))*exp (z*t) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_right hz ht.1,
      mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*J by positivity)]
  linarith [mul_le_mul_of_nonneg_right e hb]

theorem expand_le (h : A ≤ B) (a : 0 ≤ A) (hj : 0 ≤ J) (ht : 0 ≤ t) :
    A*exp (J/2*t) ≤ B*exp (2*J*t) :=
  mul_le_mul h (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht))
    (exp_pos _).le (a.trans h)

theorem step (hq : 1/8 ≤ q) (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, Rate q M (K t) J) (a : Has q M x A B) (hb : 0 ≤ b)
    (v : ∀ t ∈ Icc 0 L, Has q M (adj (star (U t)) x)
      ((A+b)*exp (J/2*t)) ((B+b)*exp (2*J*t))) :
    ∀ t ∈ Icc 0 L, Has q M (adj (star (U t)) x)
      ((A+(1-exp (-(2*J*L)))*b)*exp (J/2*t))
      ((B+(1-exp (-(2*J*L)))*b)*exp (2*J*t)) := by
  intro t ht
  let X := fun u => adj (star (U u)) x
  have hp := a.nonneg
  have hs : 0 ≤ 1-exp (-(2*J*L)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by have := ht.1.trans ht.2;positivity)))
  have hA : ‖adj (star (U t)) x‖ ≤ (A+(1-exp (-(2*J*L)))*b)*exp (J/2*t) := by
    rw [adj_norm (adj_star_mem (e.unit _))]
    exact (a.norm.trans (le_add_of_nonneg_right (mul_nonneg hs hb))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by have := ht.1;positivity)))
  refine ⟨hA,expand_le (add_le_add a.le le_rfl) (by positivity) hj ht.1,?_⟩
  intro m hm i
  by_cases hi : i.natAbs ≤ m
  · let F := fun u => (shift N).t i (X u)
    have dx (u : ℝ) : HasDerivAt F (Complex.I • br ((shift N).t i (K u)) (F u)) u :=
      translate_deriv (e.forward_deriv x u) _
    have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (dx u).continuousAt
    let C := fun u => barrier q M ((A+b)*exp (J/2*u)) ((B+b)*exp (2*J*u)) m i -
      barrier q M b b m i
    let C' := fun u => J*slopeBound q M ((A+b)*exp (J/2*u)) ((B+b)*exp (2*J*u)) m i
    have dc (u : ℝ) : HasDerivAt C (C' u) u := (envelope_deriv ..).sub_const _
    have goal : C t ≤ barrier q M ((A+(1-exp (-(2*J*L)))*b)*exp (J/2*t))
        ((B+(1-exp (-(2*J*L)))*b)*exp (2*J*t)) m i := by
      have u := mul_le_mul_of_nonneg_right
        (contract (A:=A) hj ht hb (by linarith : J/2 ≤ 2*J)) (spread_pos q m i).le
      have w := mul_le_mul_of_nonneg_right (contract (A:=B) hj ht hb le_rfl) (fence_pos q M).le
      unfold C barrier
      linarith only [u,w]
    apply le_trans _ goal
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (f:=fun u => tail m (F u)) (B:=C) (B':=C')
      ((tail_cont _).comp cf).continuousOn ?_
      (continuous_iff_continuousAt.mpr fun u => (dc u).continuousAt).continuousOn
      (fun u _ => (dc u).hasDerivWithinAt)
      (fun u hu => local_slope (dx u) (r u ⟨hu.1,hu.2.le⟩ (v u ⟨hu.1,hu.2.le⟩) hm hi)) ht
    simp only [F,X,e.init,star_one,adj_id,C,mul_zero,exp_zero,mul_one]
    apply (a.shifted _ hm i).trans_eq
    unfold barrier
    ring
  apply (tail_norm ..).trans
  rw [Shift.norm_t]
  have u := (norm_nonneg _).trans hA
  have w := hp.trans a.le
  exact (hA.trans (le_mul_of_one_le_right u (outside hq (by omega : m < i.natAbs)))).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (fence_pos ..).le))

theorem forward (hq : 1/8 ≤ q) (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, Rate q M (K t) J) (a : Has q M x A B) (hl : 0 ≤ L) :
    Has q M (adj (star (U L)) x) (A*exp (J/2*L)) (B*exp (2*J*L)) := by
  let d := ‖x‖ / fence q M
  let z := 1-exp (-(2*J*L))
  have hz : 0 ≤ z := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have lt : z < 1 := sub_lt_self _ (exp_pos _)
  have ha := a.nonneg
  have hb := ha.trans a.le
  have hd : 0 ≤ d := div_nonneg (norm_nonneg _) (fence_pos ..).le
  have v (n : ℕ) (u : ℝ) (hu : u ∈ Icc 0 L) :
      Has q M (adj (star (U u)) x)
        ((A+z^n*d)*exp (J/2*u)) ((B+z^n*d)*exp (2*J*u)) := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero,one_mul]
      have hn := hu.1
      have up := one_le_exp_iff.mpr (by positivity : 0 ≤ J/2*u)
      have un := one_le_exp_iff.mpr (by positivity : 0 ≤ 2*J*u)
      refine ⟨?_,expand_le (add_le_add a.le le_rfl) (by positivity) hj hn,?_⟩
      · rw [adj_norm (adj_star_mem (e.unit _))]
        exact (a.norm.trans (le_add_of_nonneg_right hd)).trans (le_mul_of_one_le_right (by positivity) up)
      intro m _ i
      apply (tail_norm ..).trans
      rw [Shift.norm_t,adj_norm (adj_star_mem (e.unit _))]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by positivity) (spread_pos ..).le))
      rw [← div_le_iff₀ (fence_pos q M)]
      apply le_trans (show d ≤ 2*(B+d) by linarith)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) un) (by norm_num)
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact step hq hj e r a (by positivity) ih u hu
  refine ⟨?_,expand_le a.le ha hj hl,?_⟩
  · rw [adj_norm (adj_star_mem (e.unit _))]
    exact a.norm.trans (le_mul_of_one_le_right ha (one_le_exp_iff.mpr (by positivity)))
  intro m hm i
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one hz lt).mul_const d
  have c := ((b.const_add A).mul_const (exp (J/2*L))).mul_const (spread q m i)
  have f := (((b.const_add B).mul_const (exp (2*J*L))).const_mul 2).mul_const (fence q M)
  have p := c.add f
  rw [zero_mul,add_zero,add_zero] at p
  exact ge_of_tendsto p (Filter.Eventually.of_forall fun n =>
    (v n L (right_mem_Icc.mpr hl)).shifted m hm i)

theorem backward (hq : 1/8 ≤ q) (hj : 0 ≤ J) (e : Evolution K U)
    (r : ∀ t ∈ Icc 0 L, Rate q M (K t) J) (a : Has q M x A B) (hl : 0 ≤ L) :
    Has q M (adj (U L) x) (A*exp (J/2*L)) (B*exp (2*J*L)) := by
  have u := forward hq hj (e.reverse L)
    (fun t ht => Rate.neg (r (L-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)) a hl
  simpa only [sub_self,e.init,one_mul,star_star] using u

end Side

end
end Theory.KitaevStrict.JW.Stages
