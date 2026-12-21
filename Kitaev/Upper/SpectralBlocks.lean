import Kitaev.Upper.Stability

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
variable [SpectralWeight]

/-! ### Spectral matrix elements and the cutoff -/

section Elements
variable {A : Type*} [CStarAlgebra A] {E l r : A} {a b : ℝ}

def element (l r : A) : A →L[ℝ] A where
  toFun x := l*x*r
  map_add' := by intro x y;rw [mul_add,add_mul]
  map_smul' := by intro c x;rw [mul_smul_comm,smul_mul_assoc];rfl
  cont := by fun_prop

theorem element_deriv (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (x : A) (t : ℝ) :
    HasDerivAt (fun z => l*evolve E z x*r)
      ((↑(a-b)*Complex.I) • (l*evolve E t x*r)) t := by
  have q (y : A) : l*br E y*r = (a-b) • (l*y*r) := by
    rw [br,mul_sub,sub_mul,← mul_assoc,u,smul_mul_assoc,smul_mul_assoc,
      mul_assoc l (y*E),mul_assoc y E,v,mul_smul_comm,mul_smul_comm,sub_smul,mul_assoc]
  have e := ((evolve_deriv h x t).const_mul l).mul_const r
  rw [mul_smul_comm,smul_mul_assoc,q,← Complex.coe_smul,smul_smul,mul_comm Complex.I] at e
  exact e

theorem element_evolve (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (x : A) (t : ℝ) :
    l*evolve E t x*r = Complex.exp (↑((a-b)*t)*Complex.I) • (l*x*r) := by
  let z (t : ℝ) := ↑((a-b)*t)*Complex.I
  have d (t : ℝ) : HasDerivAt z (↑(a-b)*Complex.I) t := by
    simpa [z] using! (((hasDerivAt_id' t).const_mul (a-b)).ofReal_comp.mul_const Complex.I)
  have k (t : ℝ) : HasDerivAt (fun s => Complex.exp (-z s) • (l*evolve E s x*r)) 0 t := by
    have e := (d t).neg.cexp.smul (element_deriv h u v x t)
    simpa only [smul_smul,mul_neg,neg_smul,add_neg_cancel,Pi.neg_apply] using! e
  have e := congrArg (Complex.exp (z t) • ·) (constant_of_zero k t)
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel,Complex.exp_zero,one_smul,
    show z 0 = 0 by simp [z],neg_zero,Complex.exp_zero,one_smul,evolve_zero] at e
  exact e

theorem element_low (h : IsSelfAdjoint E) (u : l*E=a • l) (v : E*r=b • r)
    (s : 10*gap ≤ |a-b|) (x : A) : l*low E x*r = 0 := by
  have w (t : ℝ) : l*(f t • evolve E (timeScale*t) x)*r =
      (f t • Complex.exp (↑(timeScale*t*(a-b))*Complex.I)) • (l*x*r) := by
    rw [mul_smul_comm,smul_mul_assoc,element_evolve h u v, mul_comm (a-b), smul_assoc]
  have e := ((element l r).integral_comp_comm (low_int h x)).symm
  change l*low E x*r = ∫ t, l*(f t • evolve E (timeScale*t) x)*r at e
  simp_rw [w] at e
  rw [integral_smul_const,zero_mean s,zero_smul] at e
  exact e

end Elements

section Resolve
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem resolve {E : Mat ι} (h : IsSelfAdjoint E) :
    ∃ (p : ι → Mat ι) (a : ι → ℝ), (∑ i, p i) = 1 ∧
      (∀ i, p i*E = (a i) • p i) ∧ (∀ i, E*p i = (a i) • p i) := by
  classical
  have e : E.IsHermitian := h
  let φ := Unitary.conjStarAlgAut ℂ (Mat ι) e.eigenvectorUnitary
  let a := e.eigenvalues
  let v (i j : ι) : ℂ := if j=i then 1 else 0
  let z : ι → ℂ := fun j => a j
  have hz : E = φ (diagonal z) := e.spectral_theorem
  have p : ∑ i, diagonal (v i) = (1 : Mat ι) := by
    ext i j
    by_cases r : i=j
    · subst j; simp [Matrix.sum_apply,v]
    · simp [Matrix.sum_apply,r]
  have eq (i : ι) : diagonal (v i) * diagonal z = (↑(a i):ℂ) • diagonal (v i) := by
    rw [diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext j
    by_cases h : j=i <;> simp [v,h,z]
  refine ⟨fun i => φ (diagonal (v i)),a,?_,?_,?_⟩
  · rw [← map_sum,p,map_one]
  · intro i
    rw [hz,← map_mul,eq,map_smul,Complex.coe_smul]
  · intro i
    have b : diagonal z * diagonal (v i) = diagonal (v i) * diagonal z := by
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal];congr 1;funext;ring
    rw [hz,← map_mul,b,eq,map_smul,Complex.coe_smul]

end Resolve

section Splitting
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Separated (p E : A) : Prop where
  small : p*E*p ≤ (gap/10000) • p
  large : (100001/10000*gap) • (1-p) ≤ (1-p)*E*(1-p)

variable {p E l r : A} {a b : ℝ}

theorem left_bound (hp : IsStarProjection p) (v : Separated p E)
    (h : l*E = a • l) (k : l*p=l) (e : l ≠ 0) : a ≤ gap/10000 := by
  have w : 0 < l * star l := lt_of_le_of_ne (mul_star_self_nonneg _) (by
    intro c;exact e ((CStarRing.mul_star_self_eq_zero_iff _).mp c.symm))
  have b : p * star l = star l := by simpa only [star_mul,ps hp] using congrArg star k
  have z := star_right_conjugate_le_conjugate v.small l
  rw [← mul_assoc, ← mul_assoc,k,mul_assoc _ p (star l),b,h,smul_mul_assoc,
    mul_smul_comm,k,smul_mul_assoc] at z
  exact (smul_le_smul_iff_of_pos_right w).mp z

theorem right_bound (hp : IsStarProjection p) (v : Separated p E)
    (h : E*r = b • r) (k : (1-p)*r=r) (e : r ≠ 0) : 100001/10000*gap ≤ b := by
  have w : 0 < star r * r := lt_of_le_of_ne (star_mul_self_nonneg _) (by
    intro c;exact e ((CStarRing.star_mul_self_eq_zero_iff _).mp c.symm))
  have a : star r * (1-p) = star r := by
    simpa only [star_mul,ps hp.one_sub] using congrArg star k
  have z := star_left_conjugate_le_conjugate v.large r
  rw [mul_smul_comm,a,smul_mul_assoc, ← mul_assoc, ← mul_assoc,a,mul_assoc _ (1-p) r,k,
    mul_assoc,h,mul_smul_comm] at z
  exact (smul_le_smul_iff_of_pos_right w).mp z

end Splitting

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p E x : Mat ι}

theorem filter_corner (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (x : Mat ι) :
    p * low E x * (1-p) = 0 := by
  obtain ⟨b,a,hb,bl,br⟩ := resolve h
  have z (i j : ι) : b i * (p*low E x*(1-p)) * b j = 0 := by
    let L := b i * p
    let R := (1-p)*b j
    have hL : L*E = a i • L := by
      unfold L
      rw [mul_assoc,c.eq,← mul_assoc,bl,smul_mul_assoc]
    have hR : E*R = a j • R := by
      unfold R
      rw [← mul_assoc, (negR c.symm).eq,mul_assoc,br,mul_smul_comm]
    have y : L*p=L := by rw [show L=b i*p from rfl,mul_assoc,pm hp]
    have t : (1-p)*R=R := by rw [show R=(1-p)*b j from rfl,← mul_assoc,pm hp.one_sub]
    rw [show b i * (p*low E x*(1-p)) * b j = L * low E x * R by simp only [L,R,mul_assoc] ]
    by_cases lz : L=0
    · rw [lz,zero_mul,zero_mul]
    by_cases rz : R=0
    · rw [rz,mul_zero]
    have u := left_bound hp v hL y lz
    have w := right_bound hp v hR t rz
    exact element_low h hL hR (by linarith [gap_pos,neg_le_abs (a i-a j)]) x
  have w : (∑ i, b i) * (p*low E x*(1-p)) * (∑ j, b j) = 0 := by
    simp only [Finset.sum_mul,Finset.mul_sum,z,Finset.sum_const_zero]
  rwa [hb,one_mul,mul_one] at w

theorem low_split (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (hx : IsSelfAdjoint x) :
    Commute p (low E x) := by
  have a := filter_corner hp h v c x
  rw [mul_sub,mul_one,sub_eq_zero] at a
  have b := congrArg star a
  rw [star_mul, star_mul,star_mul, ps hp, (low_sa h hx).star_eq,← mul_assoc] at b
  exact a.trans b.symm

theorem separated_commute (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (c : Commute p E) (hx : IsSelfAdjoint x) (k : Commute x E) :
    Commute p x := by
  have e (t : ℝ) : evolve E t x = x :=
    adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h]; exact wave_comm k _)
  have z := low_split hp h v c hx
  simp only [low,e,integral_smul_const,f_total,one_smul] at z
  exact z

end Blocks

end
end Theory.KitaevStrict
