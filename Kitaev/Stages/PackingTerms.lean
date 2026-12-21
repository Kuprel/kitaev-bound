import Kitaev.Stages.Samples
import Kitaev.Stages.HalfTerms
import Kitaev.Upper.CutRate

/-!
# Seventeen translates of the perturbation

The residual equals a multiple of the range-three term. Terms at
separation one and two anticommute. All others commute on this block.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open HardCore Finset

variable {N : ℕ} [NeZero N] {i j : ℤ}

theorem residual_term (i : ℤ) :
    (shift N).t i (residual N) = (-(1/2:ℝ)) • term N i := by
  have e : residual N = (-(1/2:ℝ)) • (Z N 0 * X N 1) := by
    have r : (p N).e 0 = (1/2:ℝ) • (1+Z N 0) := rfl
    have u : (q N).e 1 = (1/2:ℝ) • (1+X N 1) := rfl
    rw [residual,V,r,u,local_split,onsite,bond,triple,zero_add]
    module
  rw [e,Shift.t_real,map_mul,tZ,tX,add_zero,term]

theorem term_far (hN : 18 < N) (h : i+3 ≤ j) (k : j ≤ i+16) :
    term N j * term N i = term N i * term N j := by
  have a : Commute (Z N j) (X N (i+1)) :=
    ZX_far (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm)
      (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm)
  have b : Commute (Z N i) (X N (j+1)) :=
    ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have c : Commute (X N (j+1)) (X N (i+1)) := tt_comm ..
  have d : Commute (Z N j) (Z N i) := tt_comm ..
  exact ((d.mul_right a).mul_left (b.symm.mul_right c)).eq


def skewTerm (N : ℕ) [NeZero N] (i : ℕ) :=
  Complex.I • (HardCore.profile i • term N (i-9))

theorem skew_product (i j : ℕ) : skewTerm N i * skewTerm N j =
    -((HardCore.profile i * HardCore.profile j) • (term N (i-9) * term N (j-9))) := by
  rw [skewTerm,skewTerm,smul_mul_smul_comm,smul_mul_smul_comm,Complex.I_mul_I,neg_smul,one_smul]

theorem band_chain (hn : 18 < N) : Chain (skewTerm N) HardCore.profile 17 := by
  constructor
  · intro i _
    have a : Commute (X N ((i:ℤ)-9+1)) (Z N (i-9)) :=
      (ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))).symm
    rw [skewTerm,star_smul,Complex.star_def,Complex.conj_I,star_smul,star_trivial (HardCore.profile i),
      term,star_mul,Xs,Zs,a.eq,neg_smul]
  · intro i _
    rw [skew_product,term_sq (by omega),sq,neg_smul]
  · intro i j h g _
    rw [skew_product,skew_product,term_anti (by omega) (by omega),smul_neg,mul_comm]
  · intro i j h hj
    rw [commute_iff_eq,skew_product,skew_product,
      term_far hn (show (i:ℤ)-9+3 ≤ j-9 by omega) (by omega),mul_comm]

def group (N : ℕ) [NeZero N] :=
  (1/324:ℝ) • (∑ i ∈ range 17, HardCore.profile i • (shift N).t (i-9) (residual N))

theorem group_sum : (shift N).S (group N) = (shift N).S (residual N) := by
  have p (f : ℕ → Register N) :
      (shift N).S (∑ i ∈ range 17, f i) = ∑ i ∈ range 17, (shift N).S (f i) :=
    map_sum (shift N).sumL _ _
  rw [group,Shift.S_real,p]
  simp only [Shift.S_real,Shift.S_t]
  rw [← sum_smul,HardCore.mass,smul_smul]
  norm_num

theorem group_sa (hN : 2 < N) : IsSelfAdjoint (group N) := by
  have h (i : ℕ) : IsSelfAdjoint (HardCore.profile i • (shift N).t (i-9) (residual N)) :=
    (IsSelfAdjoint.all _).smul ((residual_sa hN).map _)
  rw [group]
  apply (IsSelfAdjoint.all _).smul
  rw [isSelfAdjoint_iff,star_sum]
  exact sum_congr rfl (fun i _ => (h i).star_eq)

theorem group_even : EvenOp (group N) := by
  unfold EvenOp group
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ (fun i _ =>
    ((show EvenOp (residual N) from residual_even).shift (i-9)).smul_right _)

theorem group_norm (hN : 18 < N) : ‖group N‖ ≤ 203/800 := by
  have h := profile_bound (band_chain hN)
  have e : ∑ j ∈ range 17, skewTerm N j = Complex.I • ((-648:ℝ) • group N) := by
    rw [group,smul_smul,Finset.smul_sum,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [skewTerm,residual_term]
    module
  rw [e,norm_smul,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_neg (by norm_num : (-648:ℝ) < 0)] at h
  linarith

end
end Theory.KitaevStrict.JW.Stages
