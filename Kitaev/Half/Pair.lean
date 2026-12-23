import Kitaev.Half.Cells

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The two families of elementary vacuum projections -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

/-- p is the empty-site test and q is the aligned-bond test. -/
structure Pair (T : Shift N A) where
  p : Cells T
  q : Cells T
  far : ∀ i j, ¬ Int.ModEq N i j → ¬ Int.ModEq N i (j+1) → Commute (p.e i) (q.e j)
  half : ∀ j, p.e (j+1) * q.e j * p.e (j+1) = (1/2 : ℝ) • p.e (j+1)
  flip₀ : ∀ j, ((2:ℝ) • p.e j-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e j-1)
  flip₁ : ∀ j, ((2:ℝ) • p.e (j+1)-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e (j+1)-1)
  twist : p.vac * q.vac = 0

namespace Pair
variable (C : Pair T)

theorem distant {i j : ℤ} (a : i < j) (b : j+1 < i+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne a (by omega)) (mod_ne (by omega) b)

theorem behind {i j : ℤ} (a : j+1 < i) (b : i < j+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne (by omega) b ∘ Int.ModEq.symm) (mod_ne a (by omega) ∘ Int.ModEq.symm)

theorem right_com (a : ℤ) {n : ℕ} (h : n+1 < N) :
    Commute (C.q.V a n) (C.p.e (a+n+1)) :=
  C.q.Vcom fun j hj hk => (C.behind (by omega) (by omega)).symm

/-- The two product subspaces have exponentially small overlap on an interval. -/
theorem pinch (a : ℤ) {n m : ℕ} (hm : m < N) (hn : m+1 ≤ n) :
    C.p.V a n * C.q.V a m * C.p.V a n = (1/2 : ℝ)^m • C.p.V a n := by
  induction m with
  | zero => rw [Cells.V0, mul_one, pm (C.p.vP ..), pow_zero, one_smul]
  | succ m ih =>
    let z := C.p.V a n
    let e := C.p.e (a+m+1)
    let f := C.q.V a m
    let u := C.q.e (a+m)
    have t : z * e = z := C.p.absorb (by omega) (by omega)
    have v : e * z = z := (C.p.comV a n (a+m+1)).eq.symm.trans t
    have w : z*f*e = z*f := by
      rw [mul_assoc, (C.right_com a hm).eq, ← mul_assoc, t]
    rw [Cells.VS]
    calc
      _ = z*f*u*z := by simp only [z, f, u, mul_assoc]
      _ = z*f*e*u*(e*z) := by rw [w,v]
      _ = z*f*(e*u*e)*z := by simp only [mul_assoc]
      _ = _ := by
        have he : e*u*e=(1/2 : ℝ) • e := C.half _
        have h0 : z*f*z = (1/2 : ℝ)^m • z := ih (by omega) (by omega)
        rw [he, mul_smul_comm, w, smul_mul_assoc, h0, smul_smul, pow_succ', show z=C.p.V a n from rfl]

/-- The projection onto both vacua. -/
def groundP := C.q.vac + C.p.vac

theorem gp : IsStarProjection C.groundP := by
  have u : C.q.vac * C.p.vac = 0 := by
    simpa only [star_mul, ps C.q.vP_all, ps C.p.vP_all, star_zero] using congrArg star C.twist
  refine ⟨?_, C.q.vP_all.isSelfAdjoint.add C.p.vP_all.isSelfAdjoint⟩
  show C.groundP * C.groundP = C.groundP
  rw [groundP, add_mul, mul_add, mul_add, pm C.q.vP_all, pm C.p.vP_all, u, C.twist, zero_add,
    add_zero]

variable [PartialOrder A] [StarOrderedRing A]

theorem p_q {a b i : ℤ} {n m k : ℕ} (u : a ≤ i) (v : i + 2*k + 1 ≤ a + n)
    (w : b ≤ i) (x : i + 2*k ≤ b + m) (hk : 2*k < N) :
    ‖C.p.V a n * C.q.V b m‖ ≤ (1/2:ℝ)^k := by
  let e := C.p.V i (2*k+1)
  let f := C.q.V i (2*k)
  have hp : C.p.V a n * e = C.p.V a n :=
    pmL (C.p.vP ..) (C.p.vP ..) (C.p.v_le u (by omega))
  have hq : f * C.q.V b m = C.q.V b m :=
    pmR (C.q.vP ..) (C.q.vP ..) (C.q.v_le w (by omega))
  have he : ‖e*f‖ ≤ (1/2:ℝ)^k :=
    pqp_norm (C.p.vP ..) (C.q.vP ..) (C.pinch i hk le_rfl)
      (by positivity) (by rw [Nat.mul_comm, pow_mul]) (by positivity)
  calc
    _ = ‖C.p.V a n * (e*f) * C.q.V b m‖ := by rw [← mul_assoc, hp, mul_assoc, hq]
    _ ≤ _ := (mul_pn _ (C.q.vP ..)).trans ((pn_mul (C.p.vP ..) _).trans he)

end Pair

end
end Theory.KitaevStrict
