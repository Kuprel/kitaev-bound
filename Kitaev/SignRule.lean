import Kitaev.Model

/-!
# A finite ground-state sign rule

On a set of configurations, assume a diagonal change of signs turns
each row into a real diagonal minus a nonnegative weighted sum over
neighbors. If the matrix is positive semidefinite, the absolute value
of a null vector on this set, with the signs restored, is still a null
vector. A zero of the original vector therefore propagates along every edge of strictly positive weight.

The rows outside the set are unrestricted. This allows one parity sector
of a periodic fermion chain to be studied without changing the seam.
-/

set_option autoImplicit false

namespace Theory
open Matrix UnsolvedTargets
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure SignRule (A : Mat ι) (P : ι → Prop) (g : ι → ℝ) (F : κ → ι → ι) where
  diag : ι → ℝ
  weight : ι → κ → ℝ
  nonneg : ∀ x j, 0 ≤ weight x j
  sign : ∀ x, g x * g x = 1
  closed : ∀ {x}, P x → ∀ j, P (F j x)
  row : ∀ {x}, P x → ∀ u : ι → ℂ,
    (g x : ℂ) * (A *ᵥ u) x = (diag x : ℂ) * ((g x : ℂ) * u x) -
      ∑ j, (weight x j : ℂ) * ((g (F j x) : ℂ) * u (F j x))

namespace SignRule
variable {A : Mat ι} {P : ι → Prop} {g : ι → ℝ} {F : κ → ι → ι}
  {u : ι → ℂ} {x : ι}

noncomputable def modulus (P : ι → Prop) [DecidablePred P] (g : ι → ℝ)
    (u : ι → ℂ) (x : ι) : ℂ := if P x then ↑(g x * ‖u x‖) else 0

private theorem norm_sign (r : SignRule A P g F) (y : ι) :
    ‖(g y : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs, pow_two, r.sign, one_pow])

private theorem row_le (r : SignRule A P g F) (h : A *ᵥ u = 0) (hx : P x) :
    r.diag x * ‖u x‖ ≤ ∑ j, r.weight x j * ‖u (F j x)‖ := by
  have e := r.row hx u
  rw [h, Pi.zero_apply, mul_zero] at e
  calc
    _ ≤ |r.diag x| * ‖u x‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ = ‖(r.diag x : ℂ) * ((g x : ℂ) * u x)‖ := by
      rw [norm_mul, norm_mul, r.norm_sign, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      rw [sub_eq_zero.mp e.symm]
      apply (norm_sum_le _ _).trans_eq
      exact Finset.sum_congr rfl fun j _ => by
        rw [norm_mul, norm_mul, r.norm_sign, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (r.nonneg x j)]

variable [DecidablePred P]

private theorem modulus_at (r : SignRule A P g F) (hx : P x) :
    (g x : ℂ) * modulus P g u x = ↑‖u x‖ := by
  rw [modulus, if_pos hx, ← Complex.ofReal_mul, ← mul_assoc, r.sign, one_mul]

private theorem modulus_row (r : SignRule A P g F) (hx : P x) (u : ι → ℂ) :
    (g x : ℂ) * (A *ᵥ modulus P g u) x =
    ↑(r.diag x * ‖u x‖ - ∑ j, r.weight x j * ‖u (F j x)‖) := by
  rw [r.row hx, r.modulus_at hx, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [r.modulus_at (r.closed hx j), Complex.ofReal_mul]

theorem modulus_kernel (r : SignRule A P g F) (psd : A.PosSemidef) (h : A *ᵥ u = 0) :
    A *ᵥ modulus P g u = 0 := by
  rw [← psd.dotProduct_mulVec_zero_iff]
  apply le_antisymm _ (psd.dotProduct_mulVec_nonneg _)
  apply Finset.sum_nonpos
  intro y _
  rw [Pi.star_apply]
  by_cases hy : P y
  · rw [show star (modulus P g u y) = (↑‖u y‖ : ℂ) * g y by
      simp [modulus, hy, mul_comm], mul_assoc, r.modulus_row hy]
    rw [← Complex.ofReal_mul]
    exact Complex.nonpos_iff.mpr
      ⟨mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (sub_nonpos.mpr (r.row_le h hy)), rfl⟩
  · simp [modulus, hy]

theorem propagate (r : SignRule A P g F) (psd : A.PosSemidef) (h : A *ᵥ u = 0)
    (hx : P x) (hz : u x = 0) (j : κ) (hw : 0 < r.weight x j) : u (F j x) = 0 := by
  have e := r.modulus_row hx u
  rw [r.modulus_kernel psd h, Pi.zero_apply, mul_zero, hz, norm_zero, mul_zero,
    zero_sub, Complex.ofReal_neg, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero] at e
  have hp (k : κ) (_ : k ∈ Finset.univ) : 0 ≤ r.weight x k * ‖u (F k x)‖ :=
    mul_nonneg (r.nonneg _ _) (norm_nonneg _)
  have t := (Finset.sum_eq_zero_iff_of_nonneg hp).mp e j (Finset.mem_univ _)
  exact norm_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hw.ne')

end SignRule
end Theory
