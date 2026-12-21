import Kitaev.Goldstone.Current
import Kitaev.Upper.GroundSpace
import Kitaev.Upper.Order

/-!
# Gap bound from a pair of trial operators

The estimates are in matrix order. In particular, no normalization or
nonvanishing assumption on either individual trial vector is needed.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open Matrix KitaevStrict UnsolvedTargets
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H D X : Mat ι} {E δ : ℝ}

private theorem squared (v w : Mat ι) (hδ : 0 ≤ δ)
    (h : δ • (star v * v) ≤ star v * w) : δ^2 • (star v * v) ≤ star w * w := by
  have a := sub_nonneg.mpr (smul_le_smul_of_nonneg_left h hδ)
  have b := IsSelfAdjoint.of_nonneg (sub_nonneg.mpr h)
  have e : star w * v = star v * w := by
    have t := b.star_eq
    simp only [star_sub, star_mul, star_star, star_smul, star_trivial] at t
    exact sub_left_injective t
  apply sub_nonneg.mp
  convert add_nonneg (star_mul_self_nonneg (w - δ • v)) (add_nonneg a a) using 1
  simp only [star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, e]
  module

private theorem one_trial (hd : GroundDoublet H D E δ) (hδ : 0 ≤ δ) (hX : D*X*D = 0) :
    δ^2 • (D * (star X * X) * D) ≤ D * (star (diff H X) * diff H X) * D := by
  have e : diff H X * D = (H - E • (1 : Mat ι)) * (X*D) := by
    rw [diff, sub_mul, sub_mul, mul_assoc, mul_assoc, hd.energy, mul_smul_comm,
      smul_mul_assoc, one_mul]
  have h : δ • (star (X*D) * (X*D)) ≤ star (X*D) * (diff H X * D) := by
    have t := star_left_conjugate_le_conjugate hd.gap (X*D)
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc _ (1-D),
      sub_mul, one_mul, ← mul_assoc D X, hX, sub_zero, mul_assoc _ (H-_)] at t
    rw [e]
    exact t
  simpa only [star_mul, ps hd.proj, mul_assoc] using squared _ _ hδ h

private theorem two_trials (hd : GroundDoublet H D E δ) (hδ : 0 ≤ δ) (hX : D*X*D = 0) :
    let C := diff H X
    δ^2 • (D * (star X * X + X * star X) * D) ≤ D * (C * star C + star C * C) * D := by
  have t := congrArg star hX
  rw [star_mul, star_mul, ps hd.proj, star_zero, ← mul_assoc] at t
  have h := one_trial hd hδ t
  have k : diff H (star X) = -star (diff H X) := by
    rw [diff, diff, star_sub, star_mul, star_mul, hd.selfAdjoint.star_eq, neg_sub]
  rw [star_star, k, star_neg, star_star, neg_mul_neg] at h
  dsimp only
  rw [mul_add, add_mul, smul_add, mul_add, add_mul, add_comm (D * (diff H X * _) * D)]
  exact add_le_add (one_trial hd hδ hX) h

/-- Compare the trial norm to the current norm. The coefficient b is
allowed to be negative on small rings. -/
theorem variational (hd : GroundDoublet H D E δ) (hδ : 0 ≤ δ) (hX : D*X*D = 0)
    {b r : ℝ} (trial : b • (1 : Mat ι) ≤ star X * X + X * star X)
    (cost : ‖diff H X * star (diff H X) + star (diff H X) * diff H X‖ ≤ r) :
    δ^2*b ≤ r := by
  have u := leR ((IsSelfAdjoint.mul_star_self _).add (IsSelfAdjoint.star_mul_self _)) cost
  have t := star_left_conjugate_le_conjugate trial D
  have h := star_left_conjugate_le_conjugate u D
  rw [ps hd.proj, mul_smul_comm, mul_one, smul_mul_assoc, pm hd.proj] at t h
  have e := (smul_le_smul_of_nonneg_left t (sq_nonneg δ)).trans
    ((two_trials hd hδ hX).trans h)
  rw [smul_smul] at e
  exact le_of_smul_le_smul_right e (lt_of_le_of_ne hd.proj.nonneg hd.nonzero.symm)

end Theory.Goldstone
