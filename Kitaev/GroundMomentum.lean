import Kitaev.PeriodicDoublet
import Kitaev.Upper.GroundSpace

/-!
# Fermionic translations on the ground eigenspace

A translation preserves the negative parity sector and commutes with
the supercharge. The two coordinates of a ground vector thus acquire
exactly the same factor. This proves orthogonality to the whole ground
space for trial operators with nonzero momentum.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli.Ring
open Matrix ManyBitPauli KitaevStrict KitaevLimit UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {α E : ℝ} {u : Bits N → ℂ}

private theorem through {X Y : Register N} {i : ℤ} (h : (JW.shift N).t i X = Y) :
    (JW.rotate N i).val * X = Y * (JW.rotate N i).val := by
  change Unitary.conjStarAlgAut ℂ _ (JW.rotate N i) X = Y at h
  rw [← h, Unitary.conjStarAlgAut_apply, mul_assoc _ (star _),
    Unitary.coe_star_mul_self, mul_one]

theorem rotation_charge (i : ℤ) (ha : 0 < α) :
    Commute (JW.rotate N i).val (charge N α) := by
  apply through
  let s := (1-2*α)/(2*α)
  have e : 2*(1+s)*α = 1 := by dsimp [s]; field_simp; ring
  rw [JW.charge_rescale s α e, Shift.t_real, JW.R, Shift.t_S]

private theorem rotation_parity (i : ℤ) {x y : Bits N}
    (h : (JW.rotate N i).val x y ≠ 0) : paritySign y = paritySign x := by
  have diag (k : ℤ) : JW.Z N k = -diagonal (fun v => (z (v (k : Fin N)) : ℂ)) := by
    rw [site_reflection]
    congr 1
    apply mulVec_injective
    funext v a
    rw [z_action, mulVec_diagonal]
  have eq (j : Fin N) : z (y j) = z (x ((i : Fin N)+j)) := by
    have w := through (JW.tZ (N := N) i j)
    rw [diag, diag, mul_neg, neg_mul, neg_inj] at w
    have t := congrArg (fun B : Register N => B x y) w
    rw [mul_diagonal, diagonal_mul, Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self,
      mul_comm (↑(z _):ℂ)] at t
    exact Complex.ofReal_injective (mul_left_cancel₀ h t)
  unfold paritySign
  exact Fintype.prod_equiv (Equiv.addLeft (i : Fin N)) _ _ fun j => congrArg Neg.neg (eq j)

theorem rotation_ground (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) (i : ℤ) :
    ∃ c : ℂ, ∀ u ∈ eigenspace N α E, (JW.rotate N i).val *ᵥ u = c • u := by
  let U := (JW.rotate N i).val
  let x : Bits N := flip 0 (fun _ => 1)
  have hx : negative x := by simp [x, negative, parity_vacuum]
  obtain ⟨w, hw, hwx⟩ := exists_at hN hα hE hx
  let c := (U *ᵥ w) x / w x
  have one (a : Bits N → ℂ) (ha : a ∈ eigenspace N α E) :
      (U *ᵥ a) x = c * a x := by
    let b := a - (a x / w x) • w
    have hb : b ∈ eigenspace N α E :=
      (eigenspace N α E).sub_mem ha ((eigenspace N α E).smul_mem _ hw)
    have bx : b x = 0 := by simp [b, div_mul_cancel₀ _ hwx]
    have e : (U *ᵥ b) x = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases t : U x y = 0
      · exact mul_eq_zero_of_left t _
      have hy : negative y := (rotation_parity i t).trans hx
      exact mul_eq_zero_of_right _ (zeros (Set.Ioo_subset_Ioc_self hα) hN hE.1 (mem_iff.mp hb) hx bx hy)
    unfold b at e
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_eq_zero] at e
    rw [e]
    unfold c
    ring
  refine ⟨c, fun a ha => sub_eq_zero.mp ?_⟩
  have q : Commute U (charge N α) := rotation_charge _ hα.1
  have m : Commute U (hamiltonian N α) := (q.pow_right 2).smul_right _
  have hUa : U *ᵥ a ∈ eigenspace N α E := by
    rw [eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply] at ha ⊢
    rw [mulVec_mulVec, ← m.eq, ← mulVec_mulVec, ha, mulVec_smul]
  apply determined hN hα hE hx ((eigenspace N α E).sub_mem hUa
    ((eigenspace N α E).smul_mem _ ha))
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one a ha, sub_self]
  · rw [mulVec_sub, mulVec_smul, mulVec_mulVec, ← q.eq, ← mulVec_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, one _ (charge_mem ha), sub_self]

theorem translated_corner (hN : 2 < N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : ground N α E) {D : Register N} {δ : ℝ}
    (hd : GroundDoublet (hamiltonian N α) D E δ) (X : Register N) (i : ℤ) :
    D * (JW.shift N).t i X * D = D * X * D := by
  obtain ⟨c, hc⟩ := rotation_ground hN hα hE (-i)
  let U := (JW.rotate N (-i)).val
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have h : U * D = c • D := by
    apply mulVec_injective
    funext a
    rw [← mulVec_mulVec, smul_mulVec]
    apply hc
    rw [eigenspace, Module.End.mem_eigenspace_iff, toLin'_apply, mulVec_mulVec,
        hd.energy, smul_mulVec, Complex.coe_smul]
  have u : star c * c = 1 := by
    apply smul_left_injective ℂ hd.nonzero
    change (star c * c) • D = (1:ℂ) • D
    have eq := congrArg (fun M : Register N => star M * M) h
    rw [star_mul, mul_assoc, ← mul_assoc (star U), hU, one_mul, ps hd.proj, pm hd.proj,
      star_smul, ps hd.proj, smul_mul_smul_comm, pm hd.proj] at eq
    rw [one_smul, ← eq]
  have e : U * (JW.shift N).t i X = X * U := through (i := -i)
    (by rw [Shift.add, neg_add_cancel, Shift.t0])
  have ee : (JW.shift N).t i X = star U * X * U := by
    rw [mul_assoc, ← e, ← mul_assoc, hU, one_mul]
  rw [ee, ← mul_assoc, ← mul_assoc, ← ps hd.proj, ← star_mul, h,
    star_smul, ps hd.proj, mul_assoc, h, smul_mul_assoc, smul_mul_smul_comm, u, one_smul]

end
end Theory.KitaevPauli.Ring
