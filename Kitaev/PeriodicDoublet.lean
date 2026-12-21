import Kitaev.FiniteEnergy

/-!
# Exact finite-ring multiplicity away from the endpoints

For a ground vector v, evaluate v and Qv at a single configuration in
the negative parity sector. The two numbers give linear coordinates on
the entire ground eigenspace. The argument does not assume a gap.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ} [NeZero N] {α E : ℝ} {u : Bits N → ℂ}

namespace Ring

abbrev eigenspace (N : ℕ) [NeZero N] (α E : ℝ) :=
  Module.End.eigenspace (hamiltonian N α).toLin' (E : ℂ)

theorem mem_iff : u ∈ eigenspace N α E ↔
    (hamiltonian N α - (E : ℂ) • 1) *ᵥ u = 0 := by
  rw [eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply, sub_mulVec,
    smul_mulVec, one_mulVec, sub_eq_zero]

theorem charge_mem (h : u ∈ eigenspace N α E) :
    charge N α *ᵥ u ∈ eigenspace N α E := by
  rw [eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply] at h ⊢
  have e : hamiltonian N α * charge N α = charge N α * hamiltonian N α := by
    rw [hamiltonian, pow_two, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, h, mulVec_smul]

theorem charge_square (h : u ∈ eigenspace N α E) :
    charge N α *ᵥ charge N α *ᵥ u = (2*(E : ℂ)) • u := by
  rw [eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply, hamiltonian, pow_two,
    smul_mulVec] at h
  rw [mulVec_mulVec, ← smul_smul, ← h, smul_smul]
  norm_num

/-- The two coordinates belong to opposite parity sectors. -/
def coordinates (x : Bits N) (α E : ℝ) : eigenspace N α E →ₗ[ℂ] ℂ × ℂ where
  toFun v := (v.val x, (charge N α *ᵥ v.val) x)
  map_add' v w := by simp [mulVec_add]
  map_smul' c v := by simp [mulVec_smul]

theorem determined (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {x : Bits N} (hx : negative x)
    (hu : u ∈ eigenspace N α E) (hz : u x = 0) (hq : (charge N α *ᵥ u) x = 0) :
    u = 0 := by
  have h (y : Bits N) (hy : negative y) : u y = 0 :=
    zeros (Set.Ioo_subset_Ioc_self hα) hN hE.1 (mem_iff.mp hu) hx hz hy
  have g (y : Bits N) (hy : negative y) : (charge N α *ᵥ u) y = 0 :=
    zeros (Set.Ioo_subset_Ioc_self hα) hN hE.1 (mem_iff.mp (charge_mem hu)) hx hq hy
  apply no_kernel hN hα
  funext y
  by_cases hy : negative y
  · exact g y hy
  apply charge_zero
  intro v hv
  exact h v (by_contra fun e => hv (propext (iff_of_false e hy)))

theorem exists_at (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {x : Bits N} (hx : negative x) :
    ∃ w ∈ eigenspace N α E, w x ≠ 0 := by
  obtain ⟨v, ne, he⟩ := hE.2
  have hv : v ∈ eigenspace N α E := Module.End.mem_eigenspace_iff.mpr he
  by_cases h : v x = 0
  · exact ⟨_, charge_mem hv, fun e => ne (determined hN hα hE hx hv h e)⟩
  exact ⟨v, hv, h⟩

private theorem bijective (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {x : Bits N} (hx : negative x) :
    Function.Bijective (coordinates x α E) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    exact Subtype.ext (determined hN hα hE hx v.property
      (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  · obtain ⟨w, hw, hwx⟩ := exists_at hN hα hE hx
    let a := SignRule.modulus negative gauge w
    have ha : a ∈ eigenspace N α E :=
      mem_iff.mpr ((ringRule (Set.Ioo_subset_Ioc_self hα) hN E).modulus_kernel hE.1 (mem_iff.mp hw))
    have hg : gauge x ≠ 0 := fun h => by simpa [h] using gauge_sq x
    have ax : a x ≠ 0 := by simp [a, SignRule.modulus, hx, hg, hwx]
    have qx : (charge N α *ᵥ a) x = 0 := by
      refine charge_zero α fun y hy => ?_
      have h : ¬negative y := fun e => hy (propext (iff_of_true e hx))
      simp [a, SignRule.modulus, h]
    rintro ⟨c, d⟩
    let b := charge N α *ᵥ a
    let m : ℂ := c / a x
    let n : ℂ := d / (2 * (E : ℂ) * a x)
    refine ⟨⟨m • a + n • b, (eigenspace N α E).add_mem
      ((eigenspace N α E).smul_mem m ha)
      ((eigenspace N α E).smul_mem n (charge_mem ha))⟩, ?_⟩
    have ez := Complex.ofReal_ne_zero.mpr (energy_pos hN hα hE).ne'
    change ((m • a + n • b) x, (charge N α *ᵥ (m • a + n • b)) x) = (c, d)
    simp only [b, mulVec_add, mulVec_smul, charge_square ha, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, qx, mul_zero, zero_add, add_zero, m, n]
    rw [div_mul_cancel₀ c ax, div_mul_cancel₀ d (by exact mul_ne_zero (mul_ne_zero (by norm_num) ez) ax)]

end Ring

/-- At every interior coupling and every length from three on, the
finite periodic minimum is strictly positive and exactly twofold. -/
theorem finite_doublet (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : sumGround N α E) :
    0 < E ∧ Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E : ℂ)) = 2 := by
  rw [sumGround_iff hN] at hE
  rw [spinSum_eq hN]
  have hx : Ring.negative (Ring.flip (0 : Fin N) fun _ => 1) := by
    rw [Ring.negative, Ring.parity_flip, Ring.parity_vacuum]
  refine ⟨Ring.energy_pos hN hα hE, ?_⟩
  have e := LinearEquiv.ofBijective _ (Ring.bijective hN hα hE hx)
  change Module.finrank ℂ (Ring.eigenspace N α E) = 2
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

end
end Theory.KitaevPauli
