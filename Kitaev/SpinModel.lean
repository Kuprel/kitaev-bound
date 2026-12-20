import Kitaev.Block

/-!
# The periodic chain in spin variables

The cut charge includes both linear end terms. Restoring the link across
the cut adds α X₀ Z_{L-1}. The periodic spin matrix below agrees at each
finite length with the charge in the stated problem.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli
open Matrix ManyBitPauli KitaevBound KitaevLimit KitaevBlock
open UnsolvedTargets.Kitaev
open Qubit (σx σy σz)
open scoped ComplexOrder
noncomputable section

/-- Recursively prepend one site. The length is n+1. -/
def cut (α : ℝ) : (n : ℕ) → Register (n+1)
  | 0 => (1-α) • head 0
  | n+1 => (1-α) • head (n+1) + α • front 1 (head n) + front σz (cut α n)

/-- The ring on n+2 sites, with the seam acting on the outer two bits. -/
def periodic (n : ℕ) (α : ℝ) : Register (n+2) :=
  cut α (n+1) + α • back (head n) σz

def spinH (n : ℕ) (α : ℝ) : Register (n+2) :=
  (1 / 2 : ℂ) • (periodic n α)^2

def spinGround (n : ℕ) (α E : ℝ) : Prop :=
  let H := spinH n α
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : Bits (n+2) → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

theorem cut_eq (α : ℝ) (n : ℕ) : cut α n = block n α := by
  induction n with
  | zero => rw [cut, block_zero]
  | succ n ih => rw [cut, block_front, ih]

private theorem xy : (-Complex.I) • (σx * σy) = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σz, Qubit.σy]

theorem seam_eq (n : ℕ) :
    Complex.I • (b (Fin.last (n+1)) * b 0 * c (Fin.last (n+1))) = back (head n) σz := by
  have hz : (-Complex.I) • (b (Fin.last (n+1)) * c (Fin.last (n+1))) =
      back (1 : Register (n+1)) σz := by
    rw [b, c, major_last, major_last, back_mul, parity_sq]
    have he (V : BitMat) : (-Complex.I) • back (1 : Register (n+1)) V =
        back 1 ((-Complex.I) • V) := by
      ext; simp only [back_apply, Matrix.smul_apply, mul_smul_comm]
    rw [he, xy]
  have hx : b (0 : Fin (n+2)) = back (head n) 1 := by
    change majorana (0 : Fin (n+1)).castSucc σx = _
    rw [major_cast, major_zero]
    rfl
  rw [mul_assoc, bc_anti, mul_neg, ← mul_assoc, smul_neg, ← neg_smul,
    ← smul_mul_assoc, hz, hx, back_mul, one_mul, mul_one]

theorem periodic_eq (n : ℕ) (α : ℝ) : periodic n α = charge (n+2) α := by
  rw [periodic, cut_eq, block, ring_line, edge, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.coe_smul, mul_comm Complex.I, mul_smul, seam_eq,
    Complex.coe_smul, add_assoc]

theorem spinH_eq (n : ℕ) (α : ℝ) : spinH n α = hamiltonian (n+2) α := by
  rw [spinH, periodic_eq, hamiltonian]

theorem spinGround_iff (n : ℕ) (α E : ℝ) : spinGround n α E ↔ ground (n+2) α E := by
  rw [spinGround, spinH_eq, ground]

end
end Theory.KitaevPauli
