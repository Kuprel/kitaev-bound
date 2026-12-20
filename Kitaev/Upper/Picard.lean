import Kitaev.Upper.Shells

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

/-! ### A global solution of a bounded linear evolution by the Picard series -/

namespace Ordered
variable {A : Type*} [CStarAlgebra A] {F : ℝ → A} {M : ℝ}

def term (F : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ u in (0:ℝ)..t, F u * term F n u

def derivTerm (F : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 0
  | n+1 => fun t => F t * term F n t

theorem term_deriv (h : Continuous F) (n : ℕ) (t : ℝ) :
    HasDerivAt (term F n) (derivTerm F n t) t := by
  induction n generalizing t with
  | zero => exact hasDerivAt_const t _
  | succ n ih =>
    have c : Continuous fun u => F u * term F n u :=
      h.mul (continuous_iff_continuousAt.mpr fun u => (ih u).continuousAt)
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem major_deriv (M : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (M*s)^(n+1) / (n+1).factorial)
      (M*((M*t)^n/n.factorial)) t := by
  convert (((hasDerivAt_id' t).const_mul M).pow (n+1)).div_const
    ((n+1).factorial:ℝ) using 1 <;> try rfl
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,mul_one]
  field_simp

theorem term_bound (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖term F n t‖ ≤ (M*|t|)^n / n.factorial := by
  induction n generalizing t with
  | zero => simpa [term] using unit_norm (x := (1:A)) (by simp)
  | succ n ih =>
    have nn := (norm_nonneg _).trans (b 0)
    have v (a : ℝ) (ha : |a|=1) (u : ℝ) (hu : 0 ≤ u) :
        ‖term F (n+1) (a*u)‖ ≤ (M*u)^(n+1) / (n+1).factorial := by
      let g (r : ℝ) := term F (n+1) (a*r)
      let d (r : ℝ) := a • (F (a*r) * term F n (a*r))
      have dg (r : ℝ) : HasDerivAt g (d r) r := by
        simpa only [mul_one,derivTerm] using!
          (term_deriv h (n+1) (a*r)).scomp r ((hasDerivAt_id' r).const_mul a)
      have w (r : ℝ) (hr : r ∈ Ico 0 u) :
          ‖d r‖ ≤ M*((M*r)^n/n.factorial) := by
        dsimp only [d]
        rw [norm_smul,Real.norm_eq_abs,ha,one_mul]
        apply (norm_mul_le ..).trans
        have k := ih (a*r)
        rw [abs_mul,ha,one_mul,abs_of_nonneg hr.1] at k
        exact mul_le_mul (b _) k (norm_nonneg _) nn
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := g) (f' := d) (B := fun s : ℝ => (M*s)^(n+1) / (n+1).factorial)
        (B' := fun s => M*((M*s)^n/n.factorial))
        (fun s _ => (dg s).continuousAt.continuousWithinAt)
        (fun s _ => (dg s).hasDerivWithinAt) (by simp [g,term]) (major_deriv M n) w
        (right_mem_Icc.mpr hu)
    rcases le_total 0 t with ht|ht
    · simpa [abs_of_nonneg ht] using v 1 (by simp) t ht
    · simpa [abs_of_nonpos ht] using v (-1) (by simp) (-t) (by linarith)

def solve (F : ℝ → A) (t : ℝ) := ∑' n, term F n t

theorem terms (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (t : ℝ) :
    Summable fun n => term F n t :=
  .of_norm_bounded (Real.summable_pow_div_factorial _) (fun n => term_bound h b n t)

theorem solve_zero (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) : solve F 0 = 1 := by
  rw [solve,(terms h b _).tsum_eq_zero_add]
  simp [term]

theorem solve_deriv (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (t : ℝ) :
    HasDerivAt (solve F) (F t * solve F t) t := by
  let L := |t|+1
  have tl : |t| < L := by dsimp [L];linarith
  let z (n : ℕ) : ℝ := M*((M*L)^n/n.factorial)
  let u (n : ℕ) := if n=0 then 0 else z (n-1)
  have sm : Summable u := by
    apply (summable_nat_add_iff 1).mp
    simpa [u,z] using (Real.summable_pow_div_factorial (M*L)).mul_left M
  have d (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-L) L) : ‖derivTerm F n s‖ ≤ u n := by
    have v : |s| ≤ L := (abs_lt.mpr hs).le
    have w := (norm_nonneg _).trans (b 0)
    cases n with
    | zero => simp [u,derivTerm]
    | succ n =>
      simp only [derivTerm,u,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,z]
      exact (norm_mul_le ..).trans (mul_le_mul (b _) ((term_bound h b _ _).trans
        (by gcongr)) (norm_nonneg _) w)
  have ht := abs_lt.mp tl
  have v := hasDerivAt_tsum_of_isPreconnected sm isOpen_Ioo isPreconnected_Ioo
    (g := term F) (g' := derivTerm F)
    (fun n u _ => term_deriv h n u) d (show t ∈ Ioo (-L) L from ht) (terms h b t) ht
  have k : Summable (fun n => derivTerm F n t) := .of_norm_bounded sm (fun n => d n _ ht)
  rw [k.tsum_eq_zero_add,derivTerm,zero_add] at v
  simp only [derivTerm,(terms h b t).tsum_mul_left] at v
  exact v

theorem solve_fixed (h : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (φ : A ≃⋆ₐ[ℂ] A)
    (k : ∀ t, φ (F t) = F t) (t : ℝ) : φ (solve F t) = solve F t := by
  have eq (n : ℕ) (u : ℝ) : φ (term F n u) = term F n u := by
    induction n generalizing u with
    | zero => exact map_one φ
    | succ n ih =>
      have c : Continuous fun r => F r * term F n r :=
        h.mul (continuous_iff_continuousAt.mpr fun r => (term_deriv h n r).continuousAt)
      have a := ((autoL φ).intervalIntegral_comp_comm (μ := volume) (c.intervalIntegrable 0 u)).symm
      change φ (∫ r in (0:ℝ)..u, F r * term F n r) = ∫ r in (0:ℝ)..u, φ (F r * term F n r) at a
      simp only [map_mul,k,ih] at a
      exact a
  have a := (autoL φ).map_tsum (terms h b t)
  change φ (solve F t) = ∑' n, φ (term F n t) at a
  simpa only [eq] using! a

end Ordered

section FromSolution
variable {A : Type*} [CStarAlgebra A] {K U : ℝ → A}

theorem constant_of_zero {f : ℝ → A} (h : ∀ t, HasDerivAt f 0 t) (s : ℝ) :
    f s = f 0 :=
  is_const_of_deriv_eq_zero (fun _ => (h _).differentiableAt) (fun _ => (h _).deriv) s 0

theorem Evolution.of_deriv [IsDedekindFiniteMonoid A] (init : U 0 = 1)
    (sa : ∀ t, IsSelfAdjoint (K t))
    (d : ∀ t, HasDerivAt U (Complex.I • (K t * U t)) t) : Evolution K U := by
  have e (t : ℝ) : HasDerivAt (fun u => star (U u)*U u) 0 t := by
    have v := (d t).star.mul (d t)
    simpa only [star_smul,star_mul,(sa t).star_eq,Complex.star_def,Complex.conj_I,neg_smul,
      neg_mul,smul_mul_assoc,mul_smul_comm,mul_assoc,neg_add_cancel] using! v
  refine ⟨init,sa,fun t => ?_,d⟩
  have b := constant_of_zero e t
  rw [init,star_one,one_mul] at b
  exact ⟨b,mul_eq_one_symm b⟩

theorem Evolution.conserved (e : Evolution K U) {x : A} (h : ∀ t, Commute x (K t)) (s : ℝ) :
    Commute x (U s) := by
  have a (t : ℝ) : HasDerivAt (fun u => adj (U u) x) 0 t := by
    simpa only [br_eq (h t),adj_zero,smul_zero] using e.deriv_adj x t
  have b := constant_of_zero a s
  rw [e.init,adj_id] at b
  have c := congrArg (U s * ·) b
  rw [adj,← mul_assoc, ← mul_assoc, (e.unit s).2,one_mul] at c
  exact c

end FromSolution


end
end Theory.KitaevStrict

