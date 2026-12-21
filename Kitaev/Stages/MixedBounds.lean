import Kitaev.Stages.MixedSum
import Kitaev.Upper.Interaction

/-!
# Local norm estimates for the two contributions

The diagonal part costs less than one unit. Use its surplus to
cover the slightly larger norm of the neighboring cross term.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Midpoint
open Taper
variable {N : ℕ} [NeZero N] {L : ℕ} {c v : ℝ}

theorem single_norm (h : 0 ≤ c) (k : c ≤ 511/1000) :
    ‖single N c‖ ≤ 7/8*(103/100) := by
  have y : ‖Z N 0 + X N 0‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith [z_unit (N:=N) 0,x_unit (N:=N) 0])
  unfold single
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_one,mul_one,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left y h,pow_le_pow_left₀ h k 2]

theorem link_norm (h : 0 ≤ c) (k : c ≤ 511/1000) :
    ‖link N c‖ ≤ 9/8*(103/100) := by
  have y : ‖Z N 0 + X N 1‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith [z_unit (N:=N) 0,x_unit (N:=N) 1])
  have z : ‖Z N 0 * X N 1‖ ≤ 1 := (normR _ (x_unit _)).trans (z_unit _)
  unfold link
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  simp only [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ c/2),
    abs_of_nonneg (by positivity : 0 ≤ c^2/2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [mul_le_mul_of_nonneg_left y h,pow_le_pow_left₀ h k 2]

theorem single_inside (c : ℝ) : Within 0 3 (single N c) := by
  intro i g hg hi
  have x := (x_here (N:=N) 0).mono le_rfl (d:=3) (by omega) i g hg hi
  have z := (z_here (N:=N) 0).mono le_rfl (d:=3) (by omega) i g hg hi
  exact ((Commute.one_right _).smul_right _).sub_right ((z.add_right x).smul_right _)

theorem link_inside (c : ℝ) : Within 0 3 (link N c) := by
  intro i g hg hi
  have a := (z_here (N:=N) 0).mono le_rfl (d:=3) (by omega) i g hg hi
  have b := (x_here (N:=N) 1).mono (by omega : (0:ℤ) ≤ 1) (d:=3) (by omega) i g hg hi
  exact ((((a.mul_right b).smul_right _).sub_right ((a.add_right b).smul_right _))).add_right
    ((Commute.one_right _).smul_right _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Register N →ₗ[ℝ] E} {d : ℝ}

theorem rescale (e : ∀ y : Register N, Within 0 3 y → ‖y‖ ≤ 103/100 → ∀ i : ℕ, i < L →
      ‖F ((shift N).t i y)‖ ≤ d) {y : Register N} {m : ℝ} (hm : 0 < m)
    (hy : Within 0 3 y) (ny : ‖y‖ ≤ m*(103/100)) (i : ℕ) (hi : i < L) :
    ‖F ((shift N).t i y)‖ ≤ m*d := by
  have v : ‖m⁻¹ • y‖ ≤ 103/100 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hm).mpr ny
  have a := e _ (fun j g hg hj => (hy j g hg hj).smul_right _) v i hi
  rwa [Shift.t_real,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ hm] at a

theorem narrow_estimate (hL : 800 ≤ L) (hv : v ∈ Icc 0 (1/96)) (hd : 0 ≤ d)
    (e : ∀ y : Register N, Within 0 3 y → ‖y‖ ≤ 103/100 → ∀ i : ℕ, i < L →
      ‖F ((shift N).t i y)‖ ≤ d) :
    ‖F (density N v L)‖ ≤ 101/100*d := by
  obtain ⟨p,_,t⟩ := bounds (show 2 ≤ L by omega)
  obtain ⟨a,b⟩ := tilt_bound hL hv
  have u := blend_bound (rescale e (by norm_num) (single_inside _) (single_norm a b))
    (c:=diagWt L) (fun i _ => sq_nonneg _)
  have z := blend_bound (rescale e (by norm_num) (link_inside _) (link_norm a b))
    (c:=pairWt L) (fun i hi => mul_nonneg (nn (by omega)) (nn (by omega)))
  have u' : ‖F (test N (tilt L v) L)‖ ≤ A L*(7/8*d) + Bsum L*(9/8*d) := by
    rw [test,map_add]
    exact (norm_add_le ..).trans (add_le_add u z)
  have h : A L ≤ (1001/1000)*Bsum L := by
    have r := (rho_bound hL).2.1
    unfold rho at r
    linarith [mul_le_mul_of_nonneg_right r p.le]
  have y : ‖F (1:Register N)‖ ≤ d := by
    have w := e 1 (fun _ _ _ _ => Commute.one_right _) (by rw [norm_one];norm_num) 0 (by omega)
    rwa [map_one] at w
  obtain ⟨k,j⟩ := budget hL hv
  have small : correction L (tilt L v) ≤ 1/1000 := by
    have h' : (800:ℝ) ≤ L := by exact_mod_cast hL
    apply j.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [density,map_sub,map_smul,map_smul]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg k]
  apply (add_le_add (mul_le_mul_of_nonneg_left u' (by positivity)) (mul_le_mul small y (norm_nonneg _)
    (by norm_num))).trans
  rw [← le_sub_iff_add_le,inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hd,mul_nonneg hd p.le]

theorem estimate (hL : 800 ≤ L) (hv : v ∈ Icc 0 (1/96)) (hd : 0 ≤ d)
    (e : ∀ y : Register N, Off 0 2 y → ‖y‖ ≤ 103/100 → ∀ i : ℕ, i < L →
      ‖F ((shift N).t i y)‖ ≤ d) :
    ‖F (density N v L)‖ ≤ 101/100*d :=
  narrow_estimate hL hv hd fun y h => e y (h.off (by omega) (by omega))

end Midpoint

end
end Theory.KitaevStrict.JW.Stages
