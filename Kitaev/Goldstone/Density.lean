import Kitaev.Goldstone.CurrentBound
import Kitaev.Upper.Normalization

/-!
# Charge densities in the physical normalization

Use the existing periodic Jordan-Wigner translations, including their
action on the link at the cut. The estimates below are uniform in the
ring length and do not require a small perturbation.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open Matrix ManyBitPauli KitaevStrict KitaevLimit KitaevBound UnsolvedTargets.Kitaev
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {α : ℝ}

def coeff (α : ℝ) (i : Fin N) := (1-α) • (1 : Register N) - α • JW.Z N i.val
def density (α : ℝ) (i : Fin N) := coeff α i * b (i+1)

private theorem coeff_rescale {s : ℝ} (e : 2*(1+s)*α = 1) (i : Fin N) :
    (2*α) • JW.a N s i.val = coeff α i := by
  have h : (2*α)*s = 1-2*α := by linarith
  change (2*α) • (1 - plusP (JW.Z N i.val) + s • (1 : Register N)) = _
  rw [smul_add, smul_smul, h, plusP, coeff]
  module

private theorem density_rescale {s : ℝ} (e : 2*(1+s)*α = 1) (i : Fin N) :
    (2*α) • JW.r N s i.val = density α i := by
  rw [JW.r, ← smul_mul_assoc, coeff_rescale e, JW.B, Int.cast_add,
    Int.cast_natCast, Fin.cast_val_eq_self, Int.cast_one, density]

private theorem parameter (hα : 0 < α) : ∃ s : ℝ, 2*(1+s)*α = 1 := by
  refine ⟨(1-2*α)/(2*α), ?_⟩
  field_simp
  ring

theorem density_sum (hα : 0 < α) :
    ∑ i : Fin N, density α i = charge N α := by
  obtain ⟨s, e⟩ := parameter hα
  rw [JW.charge_rescale s α e, JW.R, Shift.S, Finset.sum_range, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [JW.tr, add_zero, density_rescale e]

theorem density_shift (hα : 0 < α) (i : Fin N) :
    (JW.shift N).t i.val (density α 0) = density α i := by
  obtain ⟨s, e⟩ := parameter hα
  rw [← density_rescale e, Shift.t_real, JW.tr, Fin.val_zero, Nat.cast_zero,
      add_zero, density_rescale e]

private theorem cast_ne {i j : Fin N} (h : i ≠ j) : ¬Int.ModEq N i.val j.val := by
  rw [← CharP.intCast_eq_intCast (Fin N) N, Int.cast_natCast, Int.cast_natCast,
    Fin.cast_val_eq_self, Fin.cast_val_eq_self]
  exact h

private theorem b_coeff {i j : Fin N} (h : i ≠ j) (α : ℝ) :
    Commute (b i) (coeff α j) := by
  have t : Commute (JW.B N i.val) (JW.Z N j.val) :=
    JW.B_test (by rw [add_zero]; exact cast_ne h) _
  rw [JW.B, Int.cast_natCast, Fin.cast_val_eq_self] at t
  exact ((Commute.one_right _).smul_right _).sub_right (t.smul_right _)

private theorem coeff_comm (i j : Fin N) (α : ℝ) : Commute (coeff α i) (coeff α j) := by
  have t : Commute (JW.Z N i.val) (JW.Z N j.val) := JW.tt_comm ..
  have u : Commute (JW.Z N i.val) (coeff α j) :=
    ((Commute.one_right _).smul_right _).sub_right (t.smul_right _)
  exact ((Commute.one_left _).smul_left _).sub_left (u.smul_left _)

private theorem diag_eq (hN : 4 ≤ N) (i : Fin N) (α : ℝ) :
    diag (density α) i = coeff α i * coeff α i := by
  rw [diag, density, mul_assoc, ← mul_assoc (b (i+1)), (b_coeff (apart hN i).1 α).eq,
    mul_assoc (coeff α i) (b _), b_sq, mul_one]

theorem density_local (hN : 4 ≤ N) (hα : 0 < α) :
    LocalCharge (density α : Fin N → Register N) where
  self i := by
    obtain ⟨s, e⟩ := parameter hα
    rw [← density_rescale e, star_smul, star_trivial, JW.rself (by omega)]
  far i j hi hj hk := by
    have v : j+1 ≠ i+1 := fun e => hi (add_right_cancel e)
    rw [density, density, mul_assoc, ← mul_assoc (b (i+1)),
      (b_coeff hj.symm α).eq, mul_assoc (coeff α j), ← mul_assoc (coeff α i),
      (coeff_comm i j α).eq, b_anti v.symm, mul_neg, mul_assoc (coeff α j),
      ← mul_assoc (coeff α i) (b (j+1)), ← (b_coeff hk α).eq,
      mul_assoc (b (j+1)), ← mul_assoc (coeff α j), neg_add_cancel]
  right i := by
    rw [diag_eq hN, density]
    have v := (coeff_comm i (i+1) α).mul_right (b_coeff (apart hN i).2.1 α).symm
    exact v.mul_left v

theorem bond_eq (hN : 4 ≤ N) (hα : 0 < α) (i : Fin N) :
    bond (density α) i = -(2*α) • (coeff α i * JW.X N (i.val+1)) := by
  obtain ⟨s, e⟩ := parameter hα
  have t := congrArg ((JW.shift N).t i.val) (JW.r_next (by omega : 2 < N) s)
  rw [map_add, map_mul, map_mul, map_neg, map_mul, JW.tr, JW.tr, JW.ta, JW.tX, add_zero] at t
  have p : JW.r N s (i.val+1) = JW.r N s (i+1).val := by
    have h : Int.ModEq N (i.val+1) (i+1).val := by
      rw [← CharP.intCast_eq_intCast (Fin N) N]
      simp
    have e := (JW.shift N).period h (JW.r N s 0)
    rwa [JW.tr, JW.tr, add_zero, add_zero] at e
  rw [bond, ← density_rescale e, ← density_rescale e (i+1), ← p,
    smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, t, smul_neg, neg_smul,
    ← coeff_rescale e, smul_mul_assoc, smul_smul]

private theorem coeff_norm (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (i : Fin N) :
    ‖coeff α i‖ ≤ 1 := by
  apply (norm_sub_le ..).trans
  rw [norm_smul, norm_smul, norm_one, involution_norm (JW.Zs _) (JW.Zsq _),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα.1, abs_of_pos (by linarith [hα.2])]
  linarith

private theorem density_norm (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (i : Fin N) :
    ‖density α i‖ ≤ 1 := by
  apply (norm_mul_le ..).trans
  rw [involution_norm (b_herm _) (b_sq _), mul_one]
  exact coeff_norm hα i

private theorem comm_norm (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (i j : Fin N) :
    ‖diff (JW.Z N j.val) (density α i)‖ ≤ 2 := by
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans
  rw [involution_norm (JW.Zs _) (JW.Zsq _), one_mul, mul_one]
  linarith [density_norm hα i]

private theorem first_norm (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (i : Fin N) :
    ‖first (density α) i‖ ≤ 4*α*(1-α) := by
  have eq (j : Fin N) : coeff α j * coeff α j =
      ((1-α)^2 + α^2) • (1 : Register N) - (2*α*(1-α)) • JW.Z N j.val := by
    rw [coeff, sub_mul, mul_sub, mul_sub]
    simp only [smul_mul_smul_comm, one_mul, mul_one, JW.Zsq]
    module
  have t : first (density α) i =
      -(2*α*(1-α)) • diff (JW.Z N (i+1).val) (density α i) := by
    rw [first, diag_eq hN, eq]
    simp only [diff, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hx : 0 ≤ 2*α*(1-α) := mul_nonneg (by linarith [hα.1]) (by linarith [hα.2])
  rw [t, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_left (comm_norm hα i (i+1)) hx).trans_eq (by ring)

private theorem next_comm (hN : 4 ≤ N) (i : Fin N) (α : ℝ) :
    Commute (JW.X N ((i+1).val+1)) (density α i) := by
  have eq : (((i+1).val:ℤ) : Fin N) = i+1 := by simp
  have h : Commute (JW.Z N i.val) (JW.X N ((i+1).val+1)) := by
    apply JW.ZX_far
    · rw [← CharP.intCast_eq_intCast (Fin N) N, Int.cast_add, eq]
      simpa using (apart hN i).2.1.symm
    · rw [← CharP.intCast_eq_intCast (Fin N) N, Int.cast_add, Int.cast_add, eq]
      simpa using (apart hN i).2.2.symm
  have k : Commute (JW.B N (i+1).val) (JW.X N ((i+1).val+1)) := by
    apply JW.B_test
    rw [← CharP.intCast_eq_intCast (Fin N) N, Int.cast_add, Int.cast_add, eq]
    simpa using (apart hN (i+1)).2.1.symm
  rw [JW.B, eq] at k
  exact (((Commute.one_left _).smul_left _).sub_left (h.smul_left _)).symm.mul_right k.symm

private theorem second_norm (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (i : Fin N) :
    ‖second (density α) i‖ ≤ 4*α^2 := by
  let X := JW.X N ((i+1).val+1)
  have t : second (density α) i =
      (2*α^2) • (diff (JW.Z N (i+1).val) (density α i) * X) := by
    rw [second, bond_eq hN hα.1, diff, diff, smul_mul_assoc, mul_smul_comm,
      mul_assoc, (next_comm hN i α).eq, ← mul_assoc (coeff α (i+1)), ← mul_assoc (density α i)]
    simp only [coeff, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, X]
    module
  rw [t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)).trans
  rw [show ‖X‖ = 1 from involution_norm (JW.Xs _) (JW.Xsq _), mul_one]
  exact (mul_le_mul_of_nonneg_left (comm_norm hα i (i+1)) (by positivity)).trans_eq (by ring)

theorem current_norm (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    {f : Fin N → ℂ} {d : ℝ} (hf : ∀ i, ‖f i - f (i+1)‖ ≤ d) (i : Fin N) :
    ‖current (density α) f i‖ ≤ 4*α*(1+α)*d := by
  have hd := (norm_nonneg _).trans (hf i)
  have h₂ : ‖f i-f (i+1+1)‖ ≤ 2*d := by
    rw [← dist_eq_norm]
    apply (dist_triangle _ (f (i+1)) _).trans
    rw [dist_eq_norm, dist_eq_norm, two_mul]
    exact add_le_add (hf _) (hf _)
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul (hf i) (first_norm hN hα i) (norm_nonneg _) hd)
    (mul_le_mul h₂ (second_norm hN hα i) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end
end Theory.Goldstone
