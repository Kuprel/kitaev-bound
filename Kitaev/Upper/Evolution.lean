import Kitaev.Upper.Weight

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Unitary paths, conjugation and the Heisenberg derivative -/

variable {A : Type*} [CStarAlgebra A]

def adj (u x : A) := star u * x * u

section Adj
variable {u v x y : A}

@[simp] theorem adj_id (x : A) : adj 1 x = x := by simp [adj]
@[simp] theorem adj_zero (u : A) : adj u 0 = 0 := by simp [adj]
theorem adj_add (u x y : A) : adj u (x+y) = adj u x + adj u y := by
  simp [adj,mul_add,add_mul]
theorem adj_sub (u x y : A) : adj u (x-y) = adj u x - adj u y := by
  simp [adj,mul_sub,sub_mul]
theorem adj_smul (u x : A) (a : ℝ) : adj u (a • x) = a • adj u x := by
  simp [adj]
theorem adj_c (u x : A) (a : ℂ) : adj u (a • x) = a • adj u x := by
  simp [adj]
theorem adj_star (u x : A) : star (adj u x) = adj u (star x) := by
  simp [adj,mul_assoc]
theorem adj_sa (u : A) (h : IsSelfAdjoint x) : IsSelfAdjoint (adj u x) :=
  (adj_star ..).trans (by rw [h.star_eq])
theorem adj_comp (u v x : A) : adj v (adj u x) = adj (u*v) x := by
  simp [adj,mul_assoc]
theorem adj_mul (hu : u ∈ unitary A) (x y : A) : adj u (x*y) = adj u x * adj u y := by
  simp only [adj,mul_assoc]
  rw [← mul_assoc u (star u),hu.2,one_mul]
theorem adj_br (hu : u ∈ unitary A) (x y : A) : adj u (br x y) = br (adj u x) (adj u y) := by
  rw [br,adj_sub,adj_mul hu,adj_mul hu,br]
theorem adj_norm (hu : u ∈ unitary A) (x : A) : ‖adj u x‖ = ‖x‖ := by
  rw [adj,unitR _ hu.2,unitL (by rw [star_star,hu.2])]
theorem adj_cancel (hu : u ∈ unitary A) (x : A) : adj u (adj (star u) x) = x := by
  rw [adj_comp,hu.1,adj_id]
theorem adj_cancel' (hu : u ∈ unitary A) (x : A) : adj (star u) (adj u x) = x := by
  rw [adj_comp,hu.2,adj_id]
theorem adj_fixed (hu : u ∈ unitary A) (h : Commute x u) : adj u x = x := by
  rw [adj,mul_assoc,h.eq,← mul_assoc,hu.1,one_mul]
theorem adj_star_mem (hu : u ∈ unitary A) : star u ∈ unitary A := by
  rw [Unitary.mem_iff,star_star]; exact ⟨hu.2,hu.1⟩
theorem adj_comm (hu : u ∈ unitary A) (h : Commute x y) : Commute (adj u x) (adj u y) :=
  by show _*_=_*_;rw [← adj_mul hu,← adj_mul hu,h.eq]

end Adj

structure Evolution (K U : ℝ → A) : Prop where
  init : U 0 = 1
  sa : ∀ t, IsSelfAdjoint (K t)
  unit : ∀ t, U t ∈ unitary A
  der : ∀ t, HasDerivAt U (Complex.I • (K t * U t)) t

namespace Evolution
variable {K U : ℝ → A} (e : Evolution K U)
include e

theorem cont : Continuous U := continuous_iff_continuousAt.mpr fun t => (e.der t).continuousAt

theorem derivative {X : ℝ → A} {t : ℝ} {d : A} (h : HasDerivAt X d t) :
    HasDerivAt (fun v => adj (U v) (X v))
      (adj (U t) (d + Complex.I • br (X t) (K t))) t := by
  have a := (((e.der t).star.mul h).mul (e.der t))
  convert a using 1
  · rfl
  change adj (U t) (d + Complex.I • br (X t) (K t)) =
    (star (Complex.I • (K t * U t)) * X t + star (U t) * d)*U t +
      star (U t) * X t * (Complex.I • (K t * U t))
  simp only [adj,br,star_smul,star_mul,(e.sa t).star_eq,Complex.star_def,
    Complex.conj_I,neg_smul,mul_add,add_mul,neg_mul,mul_smul_comm,smul_mul_assoc,
    mul_sub,sub_mul,mul_assoc]
  module

theorem deriv_adj (x : A) (t : ℝ) : HasDerivAt (fun v => adj (U v) x)
    (Complex.I • adj (U t) (br x (K t))) t := by
  simpa only [zero_add,adj_c] using e.derivative (hasDerivAt_const t x)

theorem deriv_br (g x : A) (t : ℝ) : HasDerivAt (fun v => br (adj (U v) g) x)
    (Complex.I • adj (U t) (br (br g (K t)) (adj (star (U t)) x))) t := by
  rw [adj_br (e.unit t),adj_cancel (e.unit t)]
  simpa only [br,smul_mul_assoc,mul_smul_comm,smul_sub] using!
    ((e.deriv_adj g t).mul_const x).sub ((e.deriv_adj g t).const_mul x)

theorem reverse (s : ℝ) :
    Evolution (fun t => -K (s-t)) (fun t => U (s-t)*star (U s)) where
  init := by rw [sub_zero,(e.unit _).2]
  sa t := (e.sa _).neg
  unit t := mul_mem (e.unit _) (adj_star_mem (e.unit _))
  der t := by
    have h := (e.der (s-t)).scomp t ((hasDerivAt_id' t).const_sub s)
    simpa only [Function.comp_def,neg_smul,one_smul,neg_mul,smul_mul_assoc,smul_neg,mul_assoc]
      using! h.mul_const (star (U s))

theorem flip : Evolution (fun t => -K (-t)) (fun t => U (-t)) := by
  simpa only [zero_sub,e.init,star_one,mul_one] using e.reverse 0

end Evolution

theorem deriv_norm_bound {f d : ℝ → A} {a b C : ℝ}
    (h : ∀ t, HasDerivAt f (d t) t) (v : ∀ t ∈ Icc a b, ‖d t‖ ≤ C) (hab : a ≤ b) :
    ‖f b - f a‖ ≤ C*(b-a) := by
  have z (t : ℝ) : HasDerivAt (fun s => f s - f a) (d t) t := (h t).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => f t - f a) (f' := d)
    (B := fun t => C*(t-a)) (B' := fun _ => C)
    (fun t _ => (z t).continuousAt.continuousWithinAt)
    (fun t _ => (z t).hasDerivWithinAt) (by simp)
    (fun t => by simpa using (((hasDerivAt_id' t).sub_const a).const_mul C))
    (fun t ht => v t ⟨ht.1,ht.2.le⟩) (right_mem_Icc.mpr hab)

end
end Theory.KitaevStrict
