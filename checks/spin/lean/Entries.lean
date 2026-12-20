import Charge
import Bounds
import Kitaev.Reduced

/-! The row test controls every entry of the residual, including both triangles. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open KitaevCheck (readout readout_apply number number_val idx idx_lt idx_low idx_inj
  entry_toggle entry_toggle' idx_toggle parity_diag idx_mod idx_div high z_entry prior_diag q_eq)
open KitaevReduced (odd even reducedCharge Reduced even_entry odd_entry)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σz)
noncomputable section

variable {n : ℕ} {p : Layout} {w : Witness} {a : Endpoint} {t : ℤ}

def matrix (n : ℕ) (b : Code) : Register n := readout n (fun i => val (b i))

theorem matrix_entry (b : Code) (x y : Bits n) :
    matrix n b x y = (val (b (idx x)) (idx y) : ℂ) := rfl

theorem charge_herm (n : ℕ) (α : ℝ) :
    (reducedCharge n α)ᴴ = reducedCharge n α := by
  rw [reducedCharge, conjTranspose_add, conjTranspose_add, block_herm, conjTranspose_smul,
    conjTranspose_smul, star_trivial, star_trivial, Theory.KitaevReduced.parity_herm,
    prior, back_star, Theory.KitaevReduced.parity_herm, conjTranspose_one]

theorem read_charge (n : ℕ) (t : ℤ) {α : ℝ} (ht : 100000 * α = t) :
    readout (n+2) (charge n t) = (100000 : ℝ) • reducedCharge (n+1) α := by
  have hm : 100000 * (1-α) = 100000 - (t : ℝ) := by linarith
  rw [reducedCharge, smul_add, smul_add, ← q_eq _ _ _ ht, smul_smul, smul_smul,
    ht, hm, prior_diag, parity_diag]
  ext x y
  simp only [readout_apply, charge, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
    (idx_inj _).eq_iff, Complex.real_smul]
  split_ifs <;> push_cast <;> ring!

theorem read_boundary (n : ℕ) (b : Code) :
    readout (n+2) (boundary n b) =
      (2 : ℝ) • (even (matrix (n+1) b) - front 1 (matrix (n+1) b)) := by
  ext x y
  rw [readout_apply, boundary, idx_low, idx_low, idx_mod, idx_mod, idx_div, idx_div,
    Matrix.smul_apply, Matrix.sub_apply, even_entry, front_apply, Matrix.one_apply,
    parity_diag, diagonal_apply_eq, diagonal_apply_eq, matrix_entry, matrix_entry]
  simp only [Fin.val_inj, Complex.real_smul]
  split_ifs <;> push_cast <;> ring!

theorem read_extra (n : ℕ) (s : Code) :
    readout (n+2) (extra s) = front σz (bracket (head n) (matrix (n+1) s)) := by
  ext x y
  rw [readout_apply, extra, idx_mod, idx_mod, idx_div, idx_div, front_apply, z_entry]
  change _ = _ * bracket _ _ (high x) (high y)
  rw [bracket, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [entry_toggle (high x), entry_toggle' _ (high y), ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.val_inj, matrix_entry, idx_toggle]
  split_ifs <;> simp [sg, KitaevCheck.sign]

theorem apply_sum (f : ℕ → ℤ) :
    ((∑ i ∈ Finset.range (2^n), f i : ℤ) : ℂ) = ∑ z : Bits n, (f (idx z) : ℂ) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (number n), Int.cast_sum]
  rfl

theorem gram_entry (a : Columns) (x y : Bits n) :
    ((matrix n a.col)ᴴ * matrix n a.col) x y =
      (gram (2^n) a (idx x) (idx y) : ℂ) := by
  rw [gram, apply_sum (n := n), Matrix.mul_apply]
  simp only [conjTranspose_apply, matrix_entry, Int.cast_mul, star_intCast]

theorem left_entry (hp : layoutTest (n+2) p = true) (t : ℤ) (b : Code) (x y : Bits (n+2)) :
    (readout (n+2) (charge n t) * matrix (n+2) b) x y =
      (leftRow (n+2) t b (idx x) (idx y) : ℂ) := by
  have he := charge_sum hp t (idx_lt x) (fun z => val (b z) (idx y))
  rw [leftRow, ← he, apply_sum (n := n+2), Matrix.mul_apply]
  simp only [readout_apply, matrix_entry, Int.cast_mul]

theorem right_entry (hp : layoutTest (n+2) p = true) (t : ℤ) (b : Code) (x y : Bits (n+2))
    {α : ℝ} (ht : 100000 * α = t) :
    (matrix (n+2) b * readout (n+2) (charge n t)) x y =
      (rightRow (n+2) t b (idx x) (idx y) : ℂ) := by
  have he := charge_sum hp t (idx_lt y) (fun z => val (b (idx x)) z)
  have hh : (readout (n+2) (charge n t))ᴴ = readout (n+2) (charge n t) := by
    rw [read_charge n t ht, conjTranspose_smul, star_trivial, charge_herm]
  rw [rightRow, ← he, apply_sum (n := n+2), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hh, conjTranspose_apply, readout_apply, matrix_entry, Int.cast_mul, star_intCast, mul_comm]

def op (n : ℕ) (α : ℝ) (D : Register (n+2)) (S b : Register (n+1)) : Register (n+2) :=
  (100000 : ℝ) • (bracket (reducedCharge (n+1) α) D +
    α • front σz (bracket (head n) S) + (2 : ℝ) • (even b - front 1 b) -
    (2 : ℝ) • (1 : Register (n+2)))

def target (n : ℕ) (w : Witness) (a : Endpoint) (α : ℝ) :=
  op n α (matrix (n+2) w.d) (matrix (n+1) w.s) (matrix (n+1) a.b)

theorem raw_entry (hp : layoutTest (n+2) p = true) (w : Witness) (a : Endpoint)
    {α : ℝ} (ht : 100000 * α = t) (x y : Bits (n+2)) :
    ((target n w a α - (reserve : ℝ) • 1) x y) =
      (raw (n+2) w a t (idx x) (idx y) : ℂ) := by
  rw [target, op, ← read_extra, ← read_boundary, smul_sub, smul_add, smul_add,
      ← bracket_scale, ← read_charge n t ht, smul_smul, ht, smul_smul, bracket,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      left_entry hp, right_entry hp t _ _ _ ht, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, readout_apply, readout_apply, Matrix.one_apply,
      insert_eq_extra, flow_twice, raw]
  simp only [(idx_inj _).eq_iff, Complex.real_smul]
  by_cases h : x = y
  · subst y
    simp
    ring
  · simp [h, Ne.symm h]
    ring

def error {k : ℕ} (P G : Register k) :=
  (scale : ℝ) • (P - (reserve : ℝ) • (1 : Register k)) - G*Gᴴ

theorem bound_error (hn : n+2 ≤ 13) (ht : 0 ≤ t) (ht' : t ≤ 50000)
    (hp : layoutTest (n+2) p = true) (hw : every (witnessRow (n+2) p w) (2^(n+2)) = true)
    (hg : a.g.valid (2^(n+2)) = true) (he : every (endpointRow (n+2) p w a t) (2^(n+2)) = true)
    {α : ℝ} (hx : 100000 * α = t) (x y : Bits (n+2)) :
    ‖error (target n w a α) (matrix (n+2) a.g.col)ᴴ x y‖ ≤ (tol : ℝ) := by
  have hb := residual (by omega) hn ht ht' hp hw hg he (idx_lt x) (idx_lt y)
  have hr : ∀ z : ℤ, z.natAbs ≤ tol → ‖(z : ℂ)‖ ≤ (tol : ℝ) := by
    intro z hz
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr hz
  rw [error, conjTranspose_conjTranspose, Matrix.sub_apply, Matrix.smul_apply, gram_entry,
    raw_entry hp _ _ hx, Complex.real_smul, Complex.ofReal_intCast]
  simpa only [Int.cast_sub, Int.cast_mul] using hr _ hb

end
end Theory.KitaevBatch
