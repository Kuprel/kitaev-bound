import Entries

/-! Symmetrization. The input is allowed to be nonsymmetric.
Both triangles pass the residual test, so averaging with the adjoint
preserves the required entry bounds. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open KitaevCheck (readout readout_apply idx idx_lt idx_low idx_inj
  entry_toggle entry_toggle' idx_toggle parity_diag)
open KitaevReduced (odd even reducedCharge Reduced even_entry odd_entry)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σz)
noncomputable section

variable {n : ℕ} {p : Layout} {w : Witness}

def sym (A : Register n) := (1/2 : ℝ) • (A + Aᴴ)

theorem sym_herm (A : Register n) : (sym A)ᴴ = sym A := by
  rw [sym, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem sym_add (A B : Register n) : sym (A+B) = sym A + sym B := by
  simp only [sym, conjTranspose_add, smul_add]
  abel

theorem sym_sub (A B : Register n) : sym (A-B) = sym A - sym B := by
  simp only [sym, conjTranspose_sub, smul_add, smul_sub]
  abel

theorem sym_scale (A : Register n) (s : ℝ) : sym (s • A) = s • sym A := by
  rw [sym, conjTranspose_smul, star_trivial, ← smul_add, smul_comm]; rfl

theorem sym_eq {A : Register n} (ha : Aᴴ = A) : sym A = A := by
  rw [sym, ha, ← two_smul ℝ, smul_smul]
  norm_num

theorem sym_bracket {Q : Register n} (hq : Qᴴ = Q) (A : Register n) :
    sym (bracket Q A) = bracket Q (sym A) := by
  simp only [sym, bracket, conjTranspose_add, conjTranspose_mul, hq, smul_add,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

theorem sym_front {Q : BitMat} (hq : Qᴴ = Q) (A : Register n) :
    sym (front Q A) = front Q (sym A) := by
  rw [sym, front_star, hq, ← front_add, ← front_smul]; rfl

theorem sym_even (A : Register n) : sym (even A) = even (sym A) := by
  ext x y
  simp only [sym, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply,
    even_entry, parity_diag, diagonal_apply_eq, Complex.real_smul]
  simp
  ring!

theorem sym_odd (A : Register n) : sym (odd A) = odd (sym A) := by
  ext x y
  simp only [sym, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply,
    odd_entry, parity_diag, diagonal_apply_eq, Complex.real_smul]
  simp
  ring!

theorem sym_op (n : ℕ) (α : ℝ) (D : Register (n+2)) (S b : Register (n+1)) :
    sym (op n α D S b) = op n α (sym D) (sym S) (sym b) := by
  have hh : (head n)ᴴ = head n := by rw [head, front_star, sx_herm, conjTranspose_one]
  simp only [op, sym_scale, sym_add, sym_sub, sym_bracket (charge_herm _ _),
    sym_front sz_herm, sym_bracket hh, sym_even, sym_front conjTranspose_one,
    sym_eq conjTranspose_one]

theorem sym_lower {P G : Register n} (hd : 2^n ≤ 8192)
    (hb : ∀ x y, ‖error P G x y‖ ≤ (tol : ℝ)) : 0 ≤ sym P := by
  have hs : sym (error P G) = error (sym P) G := by
    have h : (G*Gᴴ)ᴴ = G*Gᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [error, sym_sub, sym_scale, sym_sub, sym_scale, sym_eq conjTranspose_one,
      sym_eq h, error]
  refine KitaevCheck.gram_lower_of_error (G := G) (s := scale) (r := reserve)
    (sym_herm P) (by norm_num [scale]) (Nat.cast_nonneg tol) ?_ ?_
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _))
    norm_num [scale, reserve, tol]
  intro x y
  change ‖error (sym P) G x y‖ ≤ (tol : ℝ)
  rw [← hs, sym, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    Matrix.add_apply, conjTranspose_apply]
  have ht := norm_add_le (error P G x y) (star (error P G y x))
  rw [norm_star] at ht
  linarith [hb x y, hb y x]

theorem sym_anti {Q U : Register n} (hq : Qᴴ = Q) (h : Q*U = -(U*Q)) :
    Q*sym U = -(sym U * Q) := by
  have hh := congrArg Matrix.conjTranspose h
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, hq] at hh
  have hh' : Q*Uᴴ = -(Uᴴ*Q) := by rw [hh, neg_neg]
  rw [sym, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, hh', ← neg_add, smul_neg]

end
end Theory.KitaevBatch
