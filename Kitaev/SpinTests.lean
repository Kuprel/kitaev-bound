import Kitaev.SpinModel
import Kitaev.Upper.Normalization

/-!
# Spin projections in the restoration argument

Each site test selects Z = -1. An interior bond selects XX = -1. On the
bond closing the ring the reflection is P·XX, with P the product of all
Pauli Z matrices. These signs implement the periodic indexing of the
charge and distinguish this Hamiltonian from a cyclic spin translation.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli
open Matrix ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevStrict
open Qubit (σx σy σz)
open scoped Fin.CommRing Matrix.Norms.L2Operator MatrixOrder
noncomputable section

variable {N : ℕ}

def onSite (i : Fin N) (u : BitMat) : Register N :=
  piKron fun k => if k = i then u else 1

private theorem factor (E : Fin N → BitMat) (j : Fin N) (z : ℂ) :
    z • piKron E = piKron (Function.update E j (z • E j)) := by
  ext x y
  simp only [piKron_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun k => Function.update E j (z • E j) k (x k) (y k))
      (Finset.mem_univ j)]
  have h : ∀ k ∈ Finset.univ.erase j,
      Function.update E j (z • E j) k (x k) (y k) = E k (x k) (y k) := by
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [Finset.prod_congr rfl h]
  simp [mul_assoc]

private theorem local_site : Complex.I • (σx * σy) = -σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σy, Qubit.σz]

private theorem local_bond : Complex.I • (σz * σy) = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σy, Qubit.σz]

private theorem local_seam : Complex.I • σy = σz * σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
    Qubit.σx, Qubit.σy, Qubit.σz]

theorem site_sign (j : Fin N) : Complex.I • (b j * c j) = -onSite j σz := by
  unfold onSite b c majorana
  rw [piKron_mul, factor _ j, ← piKron_neg_at _ j]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [local_site]
  rw [Function.update_of_ne hk, Function.update_of_ne hk]
  split_ifs <;> simp_all [sz_sq]

variable [NeZero N]

theorem bond_sign (j : Fin N) (h : j.val + 1 < N) :
    (-Complex.I) • (b (j+1) * c j) = -(onSite j σx * onSite (j+1) σx) := by
  have hj := Fin.val_add_one_of_lt' h
  have hl : j < j+1 := by omega
  unfold onSite b c majorana
  rw [piKron_mul, piKron_mul, factor _ j, ← piKron_neg_at _ j]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [hl, hl.ne, local_bond]
  rw [Function.update_of_ne hk, Function.update_of_ne hk]
  by_cases hk' : k = j+1
  · subst k
    simp [hl.ne', not_lt.mpr hl.le]
  by_cases hkj : k < j
  · simp [hkj, hkj.trans hl, hk, hk', sz_sq]
  have hkj' : ¬ k < j+1 := by omega
  simp [hkj, hk, hkj', hk']

theorem closing_sign (j : Fin N) (h : j.val + 1 = N) :
    (-Complex.I) • (b 0 * c j) = parity N * onSite j σx * onSite 0 σx := by
  rw [bc_anti, smul_neg, ← neg_smul, neg_neg]
  unfold parity onSite b c majorana
  rw [piKron_mul, piKron_mul, piKron_mul, factor _ j]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp only [Function.update_self, lt_self_iff_false, ↓reduceIte]
    rw [← smul_mul_assoc, local_seam]
    simp
  rw [Function.update_of_ne hk]
  have hl : k < j := by omega
  simp [hk,hl]

/-- Reflection of the site projection, with any integer label. -/
theorem site_reflection (i : ℤ) :
    JW.Z N i = -onSite (i : Fin N) σz := by
  rw [JW.Z, JW.test, add_zero, JW.B, JW.C, site_sign]

/-- The parity factor is present exactly on the bond that crosses the cut. -/
def bondReflection (j : Fin N) : Register N :=
  if j.val + 1 = N then parity N * onSite j σx * onSite 0 σx
  else -(onSite j σx * onSite (j+1) σx)

theorem bond_reflection (i : ℤ) : JW.X N i = bondReflection (i : Fin N) := by
  rw [JW.X, JW.test, JW.B, JW.C, Int.cast_add, Int.cast_one, bondReflection]
  generalize (i : Fin N) = j
  split
  · rename_i hj
    have he : j+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hj, Nat.mod_self, Fin.val_zero]
    rw [he, closing_sign j hj]
  · exact bond_sign j (by omega)

theorem site_projector (i : ℤ) :
    (JW.p N).e i = (1/2 : ℝ) • (1 - onSite (i : Fin N) σz) := by
  change plusP (JW.Z N i) = _
  rw [site_reflection, plusP, sub_eq_add_neg]

theorem bond_projector (i : ℤ) :
    (JW.q N).e i = (1/2 : ℝ) • (1 + bondReflection (i : Fin N)) := by
  change plusP (JW.X N i) = _
  rw [bond_reflection, plusP]

/-- The quadratic Hamiltonian in Pauli matrices. In the bulk the three
    nonconstant terms are Z, XX, and ZXX. The closing XX includes parity. -/
def spinTerm (j : Fin N) (α : ℝ) : Register N :=
  let z := onSite j σz
  let u := bondReflection (j+1)
  (((1-α)^2+α^2)/2) • (1 : Register N) +
    (α*(1-α)) • (z-u) - (α^2) • (z*u)

def spinSum (N : ℕ) [NeZero N] (α : ℝ) : Register N :=
  ∑ j : Fin N, spinTerm j α

omit [NeZero N] in
private theorem expand_term (z u : Register N) (s α : ℝ) (hs : 2*(1+s)*α = 1) :
    let a := 1 - (1/2 : ℝ) • (1-z)
    let b := 1 - (1/2 : ℝ) • (1+u)
    ((2*α)^2) • (a*b + s • (a+b-(1/2:ℝ) • (1:Register N)) + (s^2/2) • (1:Register N)) =
      (((1-α)^2+α^2)/2) • (1 : Register N) +
        (α*(1-α)) • (z-u) - (α^2) • (z*u) := by
  have h1 : (2*α)^2*s = 2*α*(1-2*α) := by linear_combination (2*α)*hs
  have h2 : (2*α)^2*(s^2/2) = (1-2*α)^2/2 := by
    have h : 2*α*s = 1-2*α := by linarith
    rw [← h]; ring
  dsimp only
  rw [smul_add, smul_add, smul_smul _ s, smul_smul _ (s^2/2), h1, h2]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_add, mul_one,
    one_mul]
  module

private theorem one_term (j : Fin N) (s α : ℝ) (hs : 2*(1+s)*α = 1) :
    ((2*α)^2) • (JW.shift N).t (j.val : ℤ) (JW.h N s) = spinTerm j α := by
  simp only [JW.h, map_add, map_mul, map_sub, map_one, Shift.t_real, Cells.shift, add_zero]
  simp only [site_projector, bond_projector, Int.cast_add, Int.cast_one, Int.cast_natCast, Fin.cast_val_eq_self]
  exact expand_term (onSite j σz) (bondReflection (j+1)) s α hs

theorem spinSum_eq (hN : 2 < N) (α : ℝ) :
    spinSum N α = hamiltonian N α := by
  by_cases h : α = 0
  · subst α
    have hc : charge N 0 = bsum N := by simp [charge, bsum]
    rw [hamiltonian, hc, pow_two, bsum_sq]
    simp only [spinSum, spinTerm, zero_mul, zero_pow (show 2 ≠ 0 by decide),
      zero_smul, sub_zero, one_pow, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Complex.coe_smul, smul_comm]
    norm_num
  let s : ℝ := (1 - 2*α) / (2*α)
  have e : 2*(1+s)*α = 1 := by dsimp [s]; field_simp; ring
  rw [JW.ham_rescale hN s α e, JW.H, Shift.S, Finset.sum_range, Finset.smul_sum, spinSum]
  exact Finset.sum_congr rfl fun j _ => (one_term j s α e).symm

theorem spinH_pauli (n : ℕ) (α : ℝ) : spinH (n+1) α = spinSum (n+3) α := by
  rw [spinH_eq, spinSum_eq (by omega)]

open Filter Set
open scoped ComplexOrder Topology

/-- An attained spectral lower bound for the Pauli polynomial. -/
def sumGround (N : ℕ) [NeZero N] (α E : ℝ) : Prop :=
  let H := spinSum N α
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : Bits N → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

theorem sumGround_iff (hN : 2 < N) (α E : ℝ) :
    sumGround N α E ↔ ground N α E := by
  rw [sumGround, spinSum_eq hN, ground]

/-- The ring Hamiltonian in this predicate uses only products of Pauli matrices. -/
def restored (α : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ n, sumGround (n+3) α (E n)) ∧
    Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)

theorem restored_iff {α : ℝ} (h : α ∈ Icc 0 (1/2 : ℝ)) :
    restored α ↔ densityE α = 0 := by
  constructor
  · rintro ⟨E, hg, hz⟩
    have he : E = ringE α := funext fun n =>
      ground_unique ((sumGround_iff (by omega) _ _).mp (hg n)) (ring_ground α n)
    rw [he] at hz
    exact tendsto_nhds_unique (ring_limit h) hz
  · intro he
    refine ⟨ringE α, fun n => (sumGround_iff (by omega) _ _).mpr (ring_ground _ _), ?_⟩
    exact he ▸ ring_limit h

end
end Theory.KitaevPauli
