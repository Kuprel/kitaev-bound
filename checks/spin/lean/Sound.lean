import Symm
import Kitaev.SpinInterval

/-! A common reduced witness, two endpoint tests, and no symmetry assumption on the data. -/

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

variable {n : ℕ} {p : Layout} {w : Witness} {a : Endpoint} {t : ℤ}

def U (n : ℕ) (w : Witness) := matrix (n+2) w.d - odd (matrix (n+1) w.s)

theorem U_entry (w : Witness) (x y : Bits (n+2)) :
    U n w x y = (base (n+2) w (idx x) (idx y) : ℂ) := by
  rw [U, Matrix.sub_apply, odd_entry, matrix_entry, matrix_entry, base, rep,
    show n+2-1 = n+1 by omega, idx_low, idx_low, parity_diag,
    diagonal_apply_eq, diagonal_apply_eq, phase_eq, phase_eq]
  rcases phase_choice (n+2) (idx x) with h|h <;>
    rcases phase_choice (n+2) (idx y) with h'|h' <;> norm_num [h,h'] <;> rfl

theorem U_parity (hp : layoutTest (n+2) p = true)
    (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true) :
    parity (n+2) * U n w = -(U n w * parity (n+2)) := by
  rw [parity_diag]
  ext x y
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal, U_entry, phase_eq, phase_eq]
  by_cases h : phase (n+2) (idx x) = phase (n+2) (idx y)
  · rw [base_odd (by omega) hp hw (idx_lt x) (idx_lt y) h]
    simp
  · have he : phase (n+2) (idx x) = -phase (n+2) (idx y) := by
      have := phase_choice (n+2) (idx x)
      have := phase_choice (n+2) (idx y)
      omega
    rw [he, Int.cast_neg, neg_mul, mul_comm]

theorem U_head (hp : layoutTest (n+2) p = true)
    (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true) :
    head (n+1) * U n w = -(U n w * head (n+1)) := by
  ext x y
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [entry_toggle x, entry_toggle' _ y, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [U_entry, U_entry, idx_toggle, idx_toggle]
  exact_mod_cast base_anti (by omega) hp hw (idx_lt x) (idx_lt y)

theorem endpoint (hn : n+2 ≤ 13) (ht : 0 ≤ t) (ht' : t ≤ 50000)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hg : a.g.valid (2^(n+2)) = true) (he : every (endpointRow (n+2) p w a t) (2^(n+2)) = true)
    {α : ℝ} (hx : 100000 * α = t) :
    Reduced α (sym (U n w)) (sym (matrix (n+1) w.s)) (sym (matrix (n+1) a.b)) := by
  have hd : 2^(n+2) ≤ 8192 := Nat.pow_le_pow_right (by decide) hn
  have hl := sym_lower hd (bound_error hn ht ht' hp hw hg he hx)
  rw [target, sym_op, op] at hl
  rw [Reduced, U, sym_sub, sym_odd, sub_add_cancel, ← sub_nonneg]
  exact le_of_smul_le_smul_left (by rw [smul_zero]; exact hl)
    (show (0 : ℝ) < 100000 by norm_num)

/-! ## A uniform bound from the reduced certificate -/

open KitaevSpin (DensityBound entryCap of_tests)
open KitaevReduced (witness full_test admissible boundary_herm)
private theorem entry_sym {A : Register n} {c : ℝ} (hb : ∀ i j, ‖A i j‖ ≤ c) (i j : Bits n) :
    ‖sym A i j‖ ≤ c := by
  rw [sym, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num),
    Matrix.add_apply, conjTranspose_apply]
  have ht := norm_add_le (A i j) (star (A j i))
  rw [norm_star] at ht
  linarith [hb i j, hb j i]

private theorem entry_back {A : Register n} {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i j, ‖A i j‖ ≤ c) (i j : Bits (n+1)) :
    ‖back A 1 i j‖ ≤ c := by
  rw [back_apply, Matrix.one_apply]
  split
  · rw [mul_one]; exact hb _ _
  · rw [mul_zero, norm_zero]; exact hc

private theorem entry_odd {A : Register n} {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i j, ‖A i j‖ ≤ c) (i j : Bits (n+1)) :
    ‖odd A i j‖ ≤ c := by
  rw [odd_entry, parity_diag, diagonal_apply_eq, diagonal_apply_eq, phase_eq, phase_eq]
  rcases phase_choice (n+1) (idx i) with h|h <;>
    rcases phase_choice (n+1) (idx j) with h'|h' <;>
    norm_num [h,h'] <;> first | exact hc | exact hb _ _

private theorem entry_matrix {b : Code} (hg : ∀ i < 2^n, Good (2^n) (b i))
    (i j : Bits n) : ‖matrix n b i j‖ ≤ (bias : ℝ) := by
  rw [matrix_entry, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr ((hg _ (idx_lt i)).bound (idx_lt j))

private theorem entry_witness {w : Witness} (hf : Fixed (n+2) w) (i j : Bits (n+4)) :
    ‖witness (sym (U n w)) (sym (matrix (n+1) w.s)) i j‖ ≤ entryCap := by
  have hs : ∀ i < 2^(n+1), Good (2^(n+1)) (w.s i) := hf.s
  have hb : 0 ≤ (bias : ℝ) := Nat.cast_nonneg _
  have hu (x y : Bits (n+2)) : ‖U n w x y‖ ≤ (bias : ℝ) + bias := by
    rw [U, Matrix.sub_apply]
    exact (norm_sub_le _ _).trans
      (add_le_add (entry_matrix hf.d _ _) (entry_odd hb (entry_matrix hs) _ _))
  have hz (x y : Fin 2) : ‖σz x y‖ ≤ 1 := by
    fin_cases x <;> fin_cases y <;> norm_num [Qubit.σz]
  rw [witness, Matrix.add_apply, front_apply]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have h₂ := add_nonneg hb hb
  have he : entryCap = ((bias : ℝ) + bias) + 1 * (bias : ℝ) := by norm_num [entryCap, bias]
  rw [he]
  exact add_le_add (entry_back h₂ (entry_back h₂ (entry_sym hu)) _ _)
    (mul_le_mul (hz _ _) (entry_back hb (entry_odd hb (entry_sym (entry_matrix hs))) _ _)
      (norm_nonneg _) zero_le_one)

/-- Both endpoints have the same witness. Only the boundary corrections differ. -/
theorem certificate {lo hi : Endpoint} {r s : ℤ} {x y : ℝ}
    (hn : n+2 ≤ 13) (hr : 0 ≤ r) (hs : s ≤ 50000)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hl : lo.g.valid (2^(n+2)) = true)
    (hl' : every (endpointRow (n+2) p w lo r) (2^(n+2)) = true)
    (hh : hi.g.valid (2^(n+2)) = true)
    (hh' : every (endpointRow (n+2) p w hi s) (2^(n+2)) = true)
    (hx : 100000 * x = r) (hy : 100000 * y = s) (hxy : x < y) : DensityBound x y := by
  have hrs : r ≤ s := by exact_mod_cast (show (r : ℝ) ≤ (s : ℝ) by linarith)
  have hh₀ : (head (n+1))ᴴ = head (n+1) := by rw [head, front_star, sx_herm, conjTranspose_one]
  have h1 := sym_anti (KitaevReduced.parity_herm _) (U_parity hp hw)
  have h2 := sym_anti hh₀ (U_head hp hw)
  refine of_tests (n := n+3) (by omega) (admissible (sym_herm _) h1 h2 (sym_herm _))
    (entry_witness (fixed (by omega) hw))
    (boundary_herm x (sym_herm _) (sym_herm _))
    (boundary_herm y (sym_herm _) (sym_herm _))
    (full_test (sym_herm _) h1 h2 (endpoint hn hr (le_trans hrs hs) hp hw hl hl' hx))
    (full_test (sym_herm _) h1 h2 (endpoint hn (le_trans hr hrs) hs hp hw hh hh' hy))
    hxy ?_ ?_
  · have : (0:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  · have : (s:ℝ) ≤ 50000 := by exact_mod_cast hs
    linarith

end
end Theory.KitaevBatch
