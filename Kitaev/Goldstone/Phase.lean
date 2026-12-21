import Mathlib

/-!
# A wave of one turn around the ring
-/

set_option autoImplicit false

namespace Theory.Goldstone
open scoped Fin.CommRing Real
noncomputable section

def step (N : ℕ) := 2*Real.sin (π/N)
def root (N : ℕ) := Complex.exp (2*π*Complex.I/N)
def wave {N : ℕ} (i : Fin N) := root N ^ i.val

variable {N : ℕ} [NeZero N]

private theorem root_exp (N : ℕ) : root N = Complex.exp (↑(2*π/N) * Complex.I) := by
  unfold root
  congr 1
  push_cast
  ring

omit [NeZero N] in
theorem wave_norm (i : Fin N) : ‖wave i‖ = 1 := by
  rw [wave, norm_pow, root_exp, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem wave_sum (hN : 4 ≤ N) : ∑ i : Fin N, wave i = 0 := by
  have t := (Complex.isPrimitiveRoot_exp N (NeZero.ne _)).geom_sum_eq_zero (by omega)
  rw [Finset.sum_range] at t
  exact t

private theorem successive (i : Fin N) : wave (i+1) = wave i * root N := by
  rw [wave, wave, ← pow_succ]
  by_cases h : i.val + 1 < N
  · rw [Fin.val_add_one_of_lt' h]
  have e : i.val + 1 = N := by omega
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, e, Nat.mod_self, pow_zero]
  exact (Complex.isPrimitiveRoot_exp N (NeZero.ne _)).pow_eq_one.symm

private theorem chord (x : ℝ) (h : 0 ≤ Real.sin x) :
    ‖1 - Complex.exp (↑(2*x) * Complex.I)‖ = 2*Real.sin x := by
  have t : ‖(Real.sin x : ℂ)‖ = Real.sin x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  rw [Complex.ofReal_sin, Complex.sin, norm_div, norm_mul, Complex.norm_I, Complex.norm_two,
    mul_one] at t
  rw [← one_mul ‖1 - _‖, ← Complex.norm_exp_ofReal_mul_I (-x), ← norm_mul,
    mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_neg]
  rw [show -(x:ℂ)*Complex.I + ↑(2*x)*Complex.I = ↑x*Complex.I by push_cast; ring]
  linarith

theorem wave_step (i : Fin N) : ‖wave i-wave (i+1)‖ = step N := by
  rw [successive, ← mul_one (wave i), mul_assoc, one_mul, ← mul_sub, norm_mul,
    wave_norm, one_mul, root_exp, show 2*π/N = 2*(π/N) by ring, step]
  exact chord _ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by exact_mod_cast NeZero.one_le)))

theorem step_bound (N : ℕ) : step N ≤ 2*π/N := by
  rw [step, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by norm_num)

omit [NeZero N] in
/-- The first nonzero momentum has nonnegative cosine. -/
theorem step_short (hN : 4 ≤ N) : 0 ≤ 2 - (step N)^2 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have u : 2 * (π/N) ≤ π/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
    nlinarith [Real.pi_pos]
  have t := Real.cos_nonneg_of_mem_Icc (Set.mem_Icc.mpr
    ⟨by linarith [show 0 ≤ 2 * (π/N) by positivity, Real.pi_pos], u⟩)
  rw [Real.cos_two_mul_eq_one_sub] at t
  unfold step
  linarith


end
end Theory.Goldstone
