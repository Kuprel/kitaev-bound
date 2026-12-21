import Kitaev.PeriodicRows

/-!
# Strictly positive finite-ring energy for 0 < α < 1/2

The vacuum row of the supercharge, acting on the signed modulus of a
vector, is a sum with a common positive coefficient. A null vector must
therefore vanish on the one-flip configurations. Connectivity deals with
the rest of the negative parity sector. A fixed single flip identifies
the two sectors, so injectivity on one implies injectivity on both.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ} [NeZero N] {α E : ℝ} {u : Bits N → ℂ}

omit [NeZero N] in
@[simp] theorem negative_flip (i : Fin N) (x : Bits N) :
    negative (flip i x) ↔ ¬negative x := by
  have h : paritySign x * paritySign x = 1 := by
    unfold paritySign
    rw [← Finset.prod_mul_distrib]
    simp only [neg_mul_neg, z_sq, Finset.prod_const_one]
  rw [negative, parity_flip, negative]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show paritySign x ^ 2 = (1 : ℝ)^2 by
    rw [pow_two, h, one_pow]) with e|e <;> norm_num [e]

/-- The supercharge reverses parity. -/
theorem charge_zero (α : ℝ) {x : Bits N} (h : ∀ y, negative y ≠ negative x → u y = 0) :
    (charge N α *ᵥ u) x = 0 := by
  rw [charge_action]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [b_action, h (flip (i+1) x) (by simp), mul_zero, mul_zero]

private theorem vacuum_row (α : ℝ) (u : Bits N → ℂ) :
    (charge N α *ᵥ SignRule.modulus negative gauge u) (fun _ => 1) =
      ↑((1-2*α) * ∑ i : Fin N, ‖u (flip (i+1) fun _ => 1)‖) := by
  rw [charge_action, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : negative (flip (i+1) fun _ : Fin N => 1) := by
    rw [negative, parity_flip, parity_vacuum]
  rw [b_action, SignRule.modulus, if_pos h, gauge_flip, gauge_vacuum, mul_one,
      Finset.prod_const, Fin.card_Iio, show z 1 = -1 by simp [z]]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.ofReal_pow]
  have e : (-1 : ℝ)^(i+1).val * (-1)^(i+1).val = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc (↑((-1:ℝ)^(i+1).val) : ℂ), ← Complex.ofReal_mul _ ((-1:ℝ)^(i+1).val), e]
  push_cast
  ring

theorem zero_kernel_iff (hN : 2 < N) :
    hamiltonian N α *ᵥ u = 0 ↔ charge N α *ᵥ u = 0 := by
  rw [← conjTranspose_mul_self_mulVec_eq_zero (charge N α), charge_herm (by omega),
    hamiltonian, pow_two, smul_mulVec, smul_eq_zero]
  norm_num

theorem psd (hN : 2 < N) (α : ℝ) : (hamiltonian N α).PosSemidef := by
  rw [hamiltonian, pow_two]
  exact energy_psd (charge_herm (by omega) _)

private theorem no_negative_kernel (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hu : charge N α *ᵥ u = 0) {x : Bits N} (hx : negative x) : u x = 0 := by
  have h := (zero_kernel_iff hN).mpr hu
  have p := psd hN α
  have h' := (ringRule (Set.Ioo_subset_Ioc_self hα) hN 0).modulus_kernel (by simpa using p) (u := u) (by simpa using h)
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, zero_kernel_iff hN] at h'
  have e := vacuum_row α u
  rw [h', Pi.zero_apply, eq_comm, Complex.ofReal_eq_zero] at e
  have z := (mul_eq_zero.mp e).resolve_left (show 1-2*α ≠ 0 by linarith [hα.2])
  have z' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _)).mp z 0
    (Finset.mem_univ _)
  exact zeros (E := 0) (Set.Ioo_subset_Ioc_self hα) hN (by simpa using p) (by simpa using h)
    (by rw [negative, parity_flip, parity_vacuum]) (norm_eq_zero.mp z') hx

/-- Vectors supported on the positive parity sector. -/
def positiveSpace (N : ℕ) : Submodule ℂ (Bits N → ℂ) where
  carrier := {v | ∀ x, negative x → v x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hu hv x h => by rw [Pi.add_apply, hu x h, hv x h, add_zero]
  smul_mem' := fun _ _ hu x h => by rw [Pi.smul_apply, hu x h, smul_zero]

def evenMap (N : ℕ) [NeZero N] (α : ℝ) : Module.End ℂ (positiveSpace N) :=
  ((charge N α * b 0).toLin').restrict (by
    intro v hv x hx
    rw [toLin'_apply, ← mulVec_mulVec]
    refine charge_zero α fun y hy => ?_
    rw [b_action, hv (flip 0 y) ((negative_flip _ _).mpr (by
      intro h
      exact hy (propext ⟨fun _ => hx, fun _ => h⟩))), mul_zero])

/-- Injectivity of the supercharge on the entire spin register. -/
theorem no_kernel (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hu : charge N α *ᵥ u = 0) : u = 0 := by
  have inj : Function.Injective (evenMap N α) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e : (charge N α * b 0) *ᵥ v.val = 0 := congrArg Subtype.val hv
    rw [← mulVec_mulVec] at e
    apply Subtype.ext
    funext x
    by_cases h : negative x
    · exact v.property x h
    have f := no_negative_kernel hN hα e ((negative_flip 0 x).mpr h)
    simpa [b_action, show Finset.Iio (0 : Fin N) = ∅ from Finset.Iio_bot] using f
  let w : positiveSpace N := ⟨u, fun _ hx => no_negative_kernel hN hα hu hx⟩
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp inj w
  have e : (charge N α * b 0) *ᵥ v.val = u := congrArg Subtype.val hv
  rw [← mulVec_mulVec] at e
  rw [← e]
  rw [← conjTranspose_mul_self_mulVec_eq_zero (charge N α), charge_herm (by omega), ← mulVec_mulVec, e, hu]

theorem energy_pos (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (hE : ground N α E) :
    0 < E := by
  obtain ⟨u, ne, hu⟩ := hE.2
  have lo : 0 ≤ E := eigen_ge (by simpa using psd hN α) ne hu
  apply lo.lt_of_ne
  intro h
  rw [← h, Complex.ofReal_zero, zero_smul, zero_kernel_iff hN] at hu
  exact ne (no_kernel hN hα hu)

end
end Theory.KitaevPauli.Ring
