import Kitaev.Limit

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
noncomputable section

/-! ### Projection and order estimates in a unital C*-algebra -/

section Order

variable {A : Type*} [CStarAlgebra A]
variable {p q r x y : A}

theorem pm (hp : IsStarProjection p) : p * p = p := hp.isIdempotentElem.eq

theorem ps (hp : IsStarProjection p) : star p = p := hp.isSelfAdjoint

theorem pn (hp : IsStarProjection p) : ‖p‖ ≤ 1 := hp.norm_le _

variable [PartialOrder A] [StarOrderedRing A]

theorem pmL (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    p * q = p := (hp.le_iff_mul_eq_left hq).mp h

theorem pmR (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    q * p = p := (hp.le_iff_mul_eq_right hq).mp h

theorem same_le (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = p) :
    p ≤ q := (hp.le_iff_mul_eq_left hq).mpr h

omit [PartialOrder A] [StarOrderedRing A] in
theorem pn_mul (hp : IsStarProjection p) (x : A) : ‖p * x‖ ≤ ‖x‖ :=
  (norm_mul_le p x).trans (mul_le_of_le_one_left (norm_nonneg _) (pn hp))

omit [PartialOrder A] [StarOrderedRing A] in
theorem mul_pn (x : A) (hp : IsStarProjection p) : ‖x * p‖ ≤ ‖x‖ :=
  (norm_mul_le x p).trans (mul_le_of_le_one_right (norm_nonneg _) (pn hp))

theorem leR (hx : IsSelfAdjoint x) {b : ℝ} (h : ‖x‖ ≤ b) : x ≤ b • (1 : A) := by
  have k := hx.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at k
  exact k.trans (smul_le_smul_of_nonneg_right h zero_le_one)

theorem leP (hx : IsSelfAdjoint x) (hp : IsStarProjection p)
    (e : x * p = x) {b : ℝ} (h : ‖x‖ ≤ b) : x ≤ b • p := by
  have a : p * x = x := by simpa only [star_mul, ps hp, hx.star_eq] using congrArg star e
  have k := star_left_conjugate_le_conjugate (leR hx h) p
  rwa [ps hp, a, e, mul_smul_comm, mul_one, smul_mul_assoc, pm hp] at k

omit [PartialOrder A] [StarOrderedRing A] in
theorem ppsum (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ‖p+q‖ * ‖p+q‖ ≤ ‖p+q‖ + 2 * ‖p*q‖ := by
  have h : ‖q*p‖ = ‖p*q‖ := by
    simpa only [star_mul, ps hp, ps hq] using norm_star (p*q)
  rw [← CStarRing.norm_star_mul_self, star_add, ps hp, ps hq,
    show (p+q)*(p+q) = p+q+(p*q+q*p) by
      rw [add_mul, mul_add, mul_add, pm hp, pm hq]; abel]
  exact (norm_add_le ..).trans (add_le_add le_rfl ((norm_add_le ..).trans (by rw [h,two_mul])))

omit [PartialOrder A] [StarOrderedRing A] in
theorem ppbound (hp : IsStarProjection p) (hq : IsStarProjection q) {d : ℝ}
    (h : ‖p*q‖ ≤ d) : ‖p+q‖ ≤ 1+2*d := by
  nlinarith [ppsum hp hq, sq_nonneg (‖p+q‖ - 1)]

end Order

section Two
variable {A : Type*} [CStarAlgebra A] {p q : A} {d : ℝ}

/-- The norm of a product of two projections from the compression of one to the other. -/
theorem pqp_norm (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p*q*p = d • p) (hd : 0 ≤ d) {b : ℝ} (hb : d ≤ b^2) (hb' : 0 ≤ b) :
    ‖p*q‖ ≤ b := by
  have f : ‖p*q‖ * ‖p*q‖ ≤ d := by
    rw [← CStarRing.norm_self_mul_star, star_mul, ps hp, ps hq, ← mul_assoc,
      mul_assoc p q q, pm hq, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (pn hp)
  nlinarith [norm_nonneg (p*q)]

end Two

end
end Theory.KitaevStrict
