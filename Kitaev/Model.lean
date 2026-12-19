import Mathlib

/-!
# Periodic interacting Kitaev chain

The register uses one bit per site. Pauli strings span its full matrix
algebra, which permits the disjoint-support argument for arbitrary local
matrices. The definitions from `majorana` through `kitaevSupersymmetry`
are taken verbatim from the originating project's U6 statement. The last
definition names the stronger conjecture, which remains open.
-/

set_option autoImplicit false
noncomputable section

namespace Theory.Qubit
open Matrix

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

end Theory.Qubit

namespace Theory.Universal
open Qubit (σx σy σz)

def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, σx, σy, σz]

end Theory.Universal

namespace Theory.ManyBitPauli
open Matrix Universal
open scoped ComplexOrder

abbrev Bits (m : ℕ) := Fin m → Fin 2
abbrev Labels (m : ℕ) := Fin m → Fin 4
abbrev Register (m : ℕ) := Matrix (Bits m) (Bits m) ℂ
abbrev BitMat := Matrix (Fin 2) (Fin 2) ℂ

variable {m : ℕ}

def piKron (E : Fin m → BitMat) : Register m :=
  Matrix.of fun x y => ∏ k, E k (x k) (y k)

theorem piKron_apply (E : Fin m → BitMat) (x y : Bits m) :
    piKron E x y = ∏ k, E k (x k) (y k) := rfl

theorem piKron_mul (E F : Fin m → BitMat) :
    piKron E * piKron F = piKron (fun k => E k * F k) := by
  ext x y
  simp only [mul_apply, piKron_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => E i (x i) j * F i j (y i))).symm

theorem piKron_trace (E : Fin m → BitMat) :
    (piKron E).trace = ∏ k, (E k).trace := by
  exact (Fintype.prod_sum (fun i j => E i j j)).symm

theorem piKron_star (E : Fin m → BitMat) :
    (piKron E)ᴴ = piKron (fun k => (E k)ᴴ) := by
  ext i j
  simp [piKron_apply, conjTranspose_apply, star_prod]

theorem piKron_one : piKron (fun _ : Fin m => 1) = 1 := by
  ext x y
  rw [piKron_apply, one_apply]
  split_ifs with h
  · subst y; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [one_apply, if_neg hk])

def pauliString (s : Labels m) : Register m := piKron (fun k => pauli4 (s k))

theorem pauli4_mul_trace (a b : Fin 4) :
    (pauli4 a * pauli4 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli4, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two] <;> norm_num

theorem trace_pauliString_mul (s t : Labels m) :
    (pauliString s * pauliString t).trace = if s = t then (2 : ℂ)^m else 0 := by
  rw [pauliString, pauliString, piKron_mul, piKron_trace]
  split_ifs with h
  · subst t; simp [pauli4_mul_trace]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [pauli4_mul_trace, if_neg hk])

def synth (m : ℕ) : (Labels m → ℂ) →ₗ[ℂ] Register m where
  toFun c := ∑ s, c s • pauliString s
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [smul_smul, Finset.smul_sum]

theorem synth_trace (c : Labels m → ℂ) (t : Labels m) :
    (synth m c * pauliString t).trace = c t * 2^m := by
  change ((∑ i, c i • pauliString i) * pauliString t).trace = _
  simp [Finset.sum_mul, trace_sum, trace_smul, trace_pauliString_mul]

theorem synth_bijective (m : ℕ) : Function.Bijective (synth m) := by
  have hi : Function.Injective (synth m) := by
    intro c d he
    funext s
    apply mul_right_cancel₀ (show (2 : ℂ)^m ≠ 0 by positivity)
    rw [← synth_trace, ← synth_trace, he]
  have hr : Module.finrank ℂ (Labels m → ℂ) = Module.finrank ℂ (Register m) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix, Module.finrank_self]
    simp [Labels, Bits, ← mul_pow]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩

end Theory.ManyBitPauli

open Theory Filter Set
open scoped Topology ComplexOrder Matrix Fin.CommRing

namespace UnsolvedTargets

abbrev Mat (ι : Type) := Matrix ι ι ℂ

-- U6. Use a Jordan-Wigner representation of the 2L Majorana operators.
namespace Kitaev
open ManyBitPauli

def majorana {L : ℕ} (j : Fin L) (P : BitMat) : Register L :=
  piKron fun k => if k < j then Qubit.σz else if k = j then P else 1

def b {L : ℕ} (j : Fin L) := majorana j Qubit.σx
def c {L : ℕ} (j : Fin L) := majorana j Qubit.σy

/-- The successor wraps around the ring in the fermion variables. -/
def charge (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  ∑ j : Fin L, ((1 - (α : ℂ)) • b j + (Complex.I * α) • (b j * b (j + 1) * c j))

def hamiltonian (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  (1 / 2 : ℂ) • (charge L α)^2

/-- E is an attained spectral lower bound, including at degeneracies. -/
def ground (L : ℕ) [NeZero L] (α E : ℝ) : Prop :=
  let H := hamiltonian L α
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

end Kitaev

-- U6 kitaev-supersymmetry-restoration
def kitaevSupersymmetry : Prop :=
  ∃ αc : ℝ, 46 / 100 < αc ∧ αc < 47 / 100 ∧
    ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, Kitaev.ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)

end UnsolvedTargets
end
