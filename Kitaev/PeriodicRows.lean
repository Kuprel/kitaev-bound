import Kitaev.SpinTests
import Kitaev.PairFlips
import Kitaev.SignRule

/-!
# The signs of the physical ring in the spin basis

In the negative parity sector, including the Jordan-Wigner sign on
the closing bond makes every bond reflection a positive pair flip
after the alternating change of signs. We also compute the vacuum row
of the supercharge in this same convention.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open Qubit (σx σz)
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}

private theorem one_row (a b : Fin 2) :
    (1 : BitMat) a b = if b = a then 1 else 0 := by simp [one_apply, eq_comm]

private theorem z_row (a b : Fin 2) :
    σz a b = if b = a then (z a : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Qubit.σz, z]

private theorem x_row (a b : Fin 2) :
    σx a b = if b = a + 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Qubit.σx]

private theorem kron_row (A : Fin N → BitMat) (x y : Bits N) (d : Fin N → ℂ)
    (h : ∀ i a, A i (x i) a = if a = y i then d i else 0) (u : Bits N → ℂ) :
    (piKron A *ᵥ u) x = (∏ i, d i) * u y := by
  simp only [mulVec, dotProduct, piKron_apply, h, Finset.prod_ite_zero, Finset.mem_univ,
    forall_const, ← funext_iff, ite_mul, zero_mul, Finset.sum_ite_eq', if_true]

theorem z_action (j : Fin N) (u : Bits N → ℂ) (x : Bits N) :
    (onSite j σz *ᵥ u) x = (z (x j) : ℂ) * u x := by
  unfold onSite
  rw [kron_row _ x x (fun k => if j = k then ↑(z (x k)) else 1) _ u,
    Fintype.prod_ite_eq]
  intro i a
  by_cases hi : i = j
  · subst i
    simp [z_row]
  simp [hi, Ne.symm hi, one_row]

theorem x_action (j : Fin N) (u : Bits N → ℂ) (x : Bits N) :
    (onSite j σx *ᵥ u) x = u (flip j x) := by
  unfold onSite
  rw [kron_row _ x (flip j x) (fun _ => 1) _ u, Finset.prod_const_one, one_mul]
  intro i a
  by_cases hi : i = j
  · subst i
    simp [x_row]
  simp [hi, flip_other hi, one_row]

theorem parity_action (u : Bits N → ℂ) (x : Bits N) :
    (parity N *ᵥ u) x = (∏ j, (z (x j) : ℂ)) * u x :=
  kron_row _ x x _ (fun _ _ => z_row ..) u

theorem b_action (j : Fin N) (u : Bits N → ℂ) (x : Bits N) :
    (b j *ᵥ u) x = (∏ i ∈ Finset.Iio j, (z (x i) : ℂ)) * u (flip j x) := by
  unfold b majorana
  rw [kron_row _ x (flip j x) (fun i => if i < j then (z (x i) : ℂ) else 1) _ u,
    ← Finset.prod_filter]
  · rw [show Finset.univ.filter (fun i => i < j) = Finset.Iio j by ext; simp]
  intro i a
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h, flip_other h.ne, z_row]
  · simp [x_row]
  · simp [h.not_gt, h.ne', flip_other h.ne', one_row]

private theorem seam (x : Bits N) (hx : negative x) :
    (∏ i, z (x i)) = -(-1 : ℝ)^N := by
  have h : (-1 : ℝ)^N * ∏ i, z (x i) = -1 := by
    simpa only [← neg_one_mul (z _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, negative, paritySign] using hx
  have e : (-1 : ℝ)^N * (-1)^N = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = (-1 : ℝ)^N * ((-1)^N * ∏ i, z (x i)) := by rw [← mul_assoc, e, one_mul]
    _ = _ := by rw [h, mul_neg_one]

variable [NeZero N]

theorem bond_action (i : Fin N) (u : Bits N → ℂ) {x : Bits N} (hx : negative x) :
    (gauge x : ℂ) * (bondReflection i *ᵥ u) x =
      (gauge (pairFlip i x) : ℂ) * u (pairFlip i x) := by
  unfold bondReflection pairFlip
  rw [gauge_flip, gauge_flip]
  split
  · rename_i hi
    have e : i+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hi, Nat.mod_self, Fin.val_zero]
    rw [e, Fin.val_zero, pow_zero, one_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        parity_action, x_action, x_action, ← Complex.ofReal_prod, seam x hx,
        show (-1 : ℝ)^N = (-1)^i.val * (-1) by rw [← pow_succ, hi]]
    push_cast
    ring
  · rename_i hi
    rw [neg_mulVec, Pi.neg_apply, ← mulVec_mulVec, x_action, x_action,
      Fin.val_add_one_of_lt' (show i.val + 1 < N by omega), pow_succ, ← mul_assoc _ ((-1:ℝ)^i.val),
      mul_right_comm ((-1:ℝ)^i.val) (-1), ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    push_cast
    ring


private def diagonalTerm (α : ℝ) (x : Bits N) (j : Fin N) : ℝ :=
  ((1-α)^2+α^2)/2 + α*(1-α)*z (x j)

private def rate (α : ℝ) (x : Bits N) (j : Fin N) : ℝ :=
  α*(1-α+α*z (x j))

private theorem local_row (j : Fin N) (α : ℝ) (u : Bits N → ℂ) {x : Bits N}
    (hx : negative x) :
    (gauge x : ℂ) * (spinTerm j α *ᵥ u) x =
      ↑(diagonalTerm α x j) * ((gauge x : ℂ) * u x) -
      ↑(rate α x j) * ((gauge (pairFlip (j+1) x) : ℂ) * u (pairFlip (j+1) x)) := by
  simp only [spinTerm, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, z_action]
  rw [← bond_action (j+1) u hx]
  unfold diagonalTerm rate
  push_cast
  ring

/-- A single choice of gauge works at every energy shift. -/
def ringRule {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) (E : ℝ) :
    SignRule (hamiltonian N α - (E : ℂ) • 1) negative gauge
      (fun j x => pairFlip (j+1) x) where
  diag x := (∑ j, diagonalTerm α x j) - E
  weight := rate α
  nonneg x j := by
    unfold rate z
    apply mul_nonneg hα.1.le
    split <;> linarith [hα.2]
  sign := gauge_sq
  closed := by intro x hx j; simpa only [negative, parity_pair] using hx
  row := by
    intro x hx u
    rw [← spinSum_eq hN, spinSum, sub_mulVec, sum_mulVec, smul_mulVec, one_mulVec,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    simp_rw [local_row _ _ _ hx]
    rw [Finset.sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_sum, sub_mul, Finset.sum_mul]
    ring

theorem zeros {α E : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N)
    (psd : (hamiltonian N α - (E : ℂ) • 1).PosSemidef)
    {u : Bits N → ℂ} (hu : (hamiltonian N α - (E : ℂ) • 1) *ᵥ u = 0)
    {x : Bits N} (hx : negative x) (hz : u x = 0) {y : Bits N} (hy : negative y) :
    u y = 0 := by
  have step (j : Fin N) (v : Bits N) (h : negative v ∧ u v = 0) (hj : v j = 0) :
      negative (pairFlip (j+1) v) ∧ u (pairFlip (j+1) v) = 0 := by
    refine ⟨by simpa only [negative, parity_pair] using h.1, ?_⟩
    apply (ringRule hα hN E).propagate psd hu h.1 h.2 j
    change 0 < rate α v j
    rw [rate, z, if_pos hj]
    simpa using hα.1
  exact (connected hN step (fun _ h => h.1) ⟨hx, hz⟩ hy).2

private theorem cubic (i : Fin N) :
    Complex.I • (b i * b (i+1) * c i) = onSite i σz * b (i+1) := by
  rw [show onSite i σz = -(Complex.I • (b i * c i)) by rw [site_sign, neg_neg],
    neg_mul, smul_mul_assoc, mul_assoc (b i) (c i), cb_anti, mul_neg, smul_neg, neg_neg, ← mul_assoc]

/-- The coefficient at i is evaluated just before flipping i+1. -/
theorem charge_action (α : ℝ) (u : Bits N → ℂ) (x : Bits N) :
    (charge N α *ᵥ u) x =
      ∑ i, ((1-(α:ℂ)) + (α:ℂ) * ↑(z (x i))) * (b (i+1) *ᵥ u) x := by
  unfold charge
  simp only [sum_mulVec, Finset.sum_apply, add_mulVec, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_equiv (Equiv.addRight (1:Fin N)) _ _ fun i => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rfl
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm Complex.I, ← smul_smul, cubic, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply,
      smul_eq_mul, z_action, mul_assoc]

end
end Theory.KitaevPauli.Ring
