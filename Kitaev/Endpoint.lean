import Kitaev.PeriodicDoublet

/-!
# The endpoint on every finite ring

At α = 1/2 the entire vacuum row vanishes. Adding one rank-one
map makes the parity block invertible and its inverse supplies
the second zero vector. The proof works from three sites on.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ} [NeZero N]

namespace Ring

private abbrev vac (N : ℕ) : Bits N := fun _ => 1

private theorem odd_site : negative (flip (0 : Fin N) (vac N)) := by
  rw [negative, parity_flip, parity_vacuum]

private theorem vac_row (v : Bits N → ℂ) :
    (charge N (1/2) *ᵥ v) (vac N) = 0 := by
  rw [charge_action]
  exact Finset.sum_eq_zero fun i _ => by norm_num [vac,z]

private def vacuum (N : ℕ) : positiveSpace N :=
  ⟨Pi.single (vac N) 1, by
    intro x hx
    apply Pi.single_eq_of_ne
    rintro rfl
    rw [negative, parity_vacuum] at hx
    norm_num at hx⟩

omit [NeZero N] in
private theorem vacuum_self : (vacuum N).val (vac N) = 1 := Pi.single_eq_same ..

private theorem vac_kernel (hN : 2 < N) : charge N (1/2) *ᵥ (vacuum N).val = 0 := by
  change charge N (1/2) *ᵥ Pi.single (vac N) 1 = 0
  rw [mulVec_single_one]
  funext x
  have e := vac_row (Pi.single x 1)
  rw [mulVec_single_one] at e
  change charge N (1/2) (vac N) x = 0 at e
  change charge N (1/2) x (vac N) = 0
  rw [← charge_herm (by omega : 2 ≤ N) (1/2), conjTranspose_apply, e, star_zero]

private def completed (N : ℕ) [NeZero N] : Module.End ℂ (positiveSpace N) where
  toFun v := evenMap N (1/2) v + v.val (vac N) • vacuum N
  map_add' v w := by simp [add_smul]; abel
  map_smul' c v := by simp [mul_smul]

private theorem complete_eq (v : positiveSpace N) :
    (completed N v).val = charge N (1/2) *ᵥ (b 0 *ᵥ v.val) +
      v.val (vac N) • (vacuum N).val := by
  rw [mulVec_mulVec]
  rfl

/-- Solve the even-sector equation after filling the one missing row. -/
private theorem solve (hN : 2 < N) (y : positiveSpace N) :
    ∃ w : positiveSpace N, w.val (vac N) = y.val (vac N) ∧
      charge N (1/2) *ᵥ (b 0 *ᵥ w.val) = y.val - y.val (vac N) • (vacuum N).val := by
  have coord (v : positiveSpace N) : (completed N v).val (vac N) = v.val (vac N) := by
    rw [complete_eq, Pi.add_apply, vac_row, zero_add, Pi.smul_apply, vacuum_self,
      smul_eq_mul, mul_one]
  have hin : Function.Injective (completed N) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hz : v.val (vac N) = 0 := (coord v).symm.trans (by rw [hv]; rfl)
    have e : (completed N v).val = 0 := congrArg Subtype.val hv
    rw [complete_eq, hz, zero_smul, add_zero] at e
    have hzero : (b 0 *ᵥ v.val) (flip 0 (vac N)) = 0 := by rw [b_action, flip_twice, hz, mul_zero]
    apply Subtype.ext
    funext x
    by_cases h : negative x
    · exact v.property x h
    have h' := zeros (α := 1/2) (E := 0) (by norm_num) hN (by simpa using psd hN (1/2))
      (by simpa using (zero_kernel_iff hN).mpr e) odd_site hzero ((negative_flip 0 x).mpr h)
    simpa [b_action, show Finset.Iio (0 : Fin N) = ∅ from Finset.Iio_bot] using h'
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hin y
  have e := (coord w).symm.trans (congrArg (fun z : positiveSpace N => z.val (vac N)) hw)
  refine ⟨w, e, eq_sub_iff_add_eq.mpr ?_⟩
  rw [← e, ← complete_eq, hw]

private theorem at_half_iff (hN : 2 < N) {v : Bits N → ℂ} :
    v ∈ eigenspace N (1/2) 0 ↔ charge N (1/2) *ᵥ v = 0 := by
  rw [mem_iff, Complex.ofReal_zero, zero_smul, sub_zero, zero_kernel_iff hN]

private def at_half (N : ℕ) [NeZero N] : eigenspace N (1/2) 0 →ₗ[ℂ] ℂ × ℂ where
  toFun v := (v.val (vac N), v.val (flip 0 (vac N)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem endpoint_bijective (hN : 2 < N) : Function.Bijective (at_half N) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have e : v.val (vac N) = 0 := congrArg Prod.fst hv
    have z : v.val (flip 0 (vac N)) = 0 := congrArg Prod.snd hv
    have h {y : Bits N} (hy : negative y) : v.val y = 0 :=
      zeros (α := 1/2) (E := 0) (by norm_num) hN (by simpa using psd hN (1/2))
        (mem_iff.mp v.property) odd_site z hy
    let u : positiveSpace N := ⟨v.val, fun _ hx => h hx⟩
    obtain ⟨w, _, a⟩ := solve hN u
    change charge N (1/2) *ᵥ (b 0 *ᵥ w.val) = v.val - v.val (vac N) • (vacuum N).val at a
    rw [e, zero_smul, sub_zero] at a
    have hz := (at_half_iff hN).mp v.property
    apply Subtype.ext
    change v.val = 0
    rw [← a, ← conjTranspose_mul_self_mulVec_eq_zero (charge N (1/2)),
      charge_herm (by omega), ← mulVec_mulVec, a, hz]
  · rintro ⟨c,d⟩
    obtain ⟨w, hw, a⟩ := solve hN (vacuum N)
    rw [vacuum_self, one_smul, sub_self] at a
    rw [vacuum_self] at hw
    refine ⟨⟨c • (vacuum N).val + d • (b 0 *ᵥ w.val), (at_half_iff hN).mpr ?_⟩, ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_smul, vac_kernel hN, a, smul_zero, smul_zero, add_zero]
    · have e : w.val (flip 0 (vac N)) = 0 := w.property _ odd_site
      have f : (vacuum N).val (flip 0 (vac N)) = 0 := (vacuum N).property _ odd_site
      simp [at_half, vacuum_self, f, b_action, e, hw, show Finset.Iio (0 : Fin N) = ∅ from Finset.Iio_bot]

end Ring

open KitaevPauli.Ring in
/-- At the solvable endpoint the zero eigenspace has dimension two. -/
theorem endpoint_doublet (hN : 2 < N) :
    sumGround N (1/2) 0 ∧ Module.finrank ℂ (Module.End.eigenspace
      (spinSum N (1/2)).toLin' 0) = 2 := by
  rw [sumGround_iff hN, spinSum_eq hN]
  constructor
  · exact ground_half (by omega)
  · have e := LinearEquiv.ofBijective _ (endpoint_bijective hN)
    have h : Module.finrank ℂ (Ring.eigenspace N (1/2) 0) = 2 := by
      rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
    simpa only [Ring.eigenspace, Complex.ofReal_zero] using h

end
end Theory.KitaevPauli
