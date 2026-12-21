import Kitaev.Stages.Stencil

/-!
# A translation invariant change of frame

The two parts of the skew generator anticommute. This controls the
norm of each translate by √2/8 after rescaling.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

variable {i : ℤ} {x y : Register N}

def part (N : ℕ) [NeZero N] (i : ℤ) :=
  Z N i * (X N i - Z N (i+1)) * X N (i+1)

def W (N : ℕ) [NeZero N] := (1/8:ℝ) • (shift N).S (part N 0)
def D (x : Register N) := x*W N-W N*x

theorem part_shift (k j : ℤ) : (shift N).t k (part N j) = part N (k+j) := by
  simp only [part,map_mul,map_sub,tX,tZ,add_assoc]

theorem part_even (i : ℤ) : EvenOp (part N i) :=
  ((PiZ _).mul_right ((x_even _).sub_right (PiZ _))).mul_right (x_even _)

theorem part_here (i : ℤ) : Within i (i+3) (part N i) := by
  have h : Within i (i+3) (X N i-Z N (i+1)) := fun k v hv hc =>
    ((x_here i).mono le_rfl (by omega) k v hv hc).sub_right
      ((z_here (i+1)).mono (by omega) (by omega) k v hv hc)
  exact (((z_here i).mono le_rfl (by omega)).mul h).mul
    ((x_here (i+1)).mono (by omega) (by omega))

theorem part_skew (hN : 2 < N) (i : ℤ) : star (part N i) = -part N i := by
  have a : Commute (Z N i) (X N (i+1)) :=
    ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have b : Commute (X N i) (X N (i+1)) := tt_comm ..
  have c : Commute (Z N i) (Z N (i+1)) := tt_comm ..
  rw [part,star_mul,star_mul,star_sub,Xs,Xs,Zs,Zs,mul_sub,sub_mul,mul_sub,sub_mul,
    ← mul_assoc,← b.eq,mul_assoc _ (X N (i+1)),← a.eq,← mul_assoc,
    XZ_same (by omega),neg_mul,← c.eq,← mul_assoc (X N (i+1)),← a.eq,
    mul_assoc (Z N i) (X N (i+1)),XZ_same (by omega),mul_neg,← mul_assoc (Z N i) (Z N (i+1))]
  abel

theorem part_size (hN : 1 < N) (i : ℤ) : ‖part N i‖ ≤ 177/125 := by
  let u := X N i - Z N (i+1)
  have e : star u * u = (1:Register N)+1 := by
    simp only [u,star_sub,Xs,Zs,sub_mul,mul_sub,Xsq,Zsq,ZX_right hN]
    abel
  have h := CStarRing.norm_star_mul_self (x:=u)
  rw [e] at h
  have b := norm_add_le (1:Register N) 1
  rw [h,norm_one] at b
  have g : ‖u‖ ≤ 177/125 := by nlinarith
  refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (norm_mul_le ..)
    (norm_nonneg _)).trans ?_)
  rw [Formula.norm_unit (Zs _) (Zsq _),Formula.norm_unit (Xs _) (Xsq _),mul_one,one_mul]
  exact g

theorem W_fixed (i : ℤ) : (shift N).t i (W N) = W N := by
  rw [W,Shift.t_real,Shift.t_S]

theorem W_skew (hN : 2 < N) : star (W N) = - W N := by
  rw [W,star_smul,star_trivial,Shift.S_star,part_skew hN]
  simp only [Shift.S,map_neg,sum_neg_distrib,smul_neg]

theorem D_sa (hN : 2 < N) (a : IsSelfAdjoint x) : IsSelfAdjoint (D x) := by
  simp only [isSelfAdjoint_iff,D,star_sub,star_mul,W_skew hN,a.star_eq,neg_mul,mul_neg]
  abel

theorem D_shift (i : ℤ) (x : Register N) : (shift N).t i (D x) = D ((shift N).t i x) := by
  rw [D,map_sub,map_mul,map_mul,W_fixed,D]

theorem D_sum (x : Register N) : (shift N).S (D x) = D ((shift N).S x) := by
  rw [D,Shift.S_sub,Shift.S_mul _ _ _ W_fixed,Shift.mul_S _ _ _ W_fixed,D]

theorem D_scale (r : ℝ) (x : Register N) : D (r • x) = r • D x := by
  rw [D,smul_mul_assoc,mul_smul_comm,← smul_sub,D]

theorem D_add (x y : Register N) : D (x+y) = D x + D y := by
  simp only [D,add_mul,mul_add]
  abel

theorem D_one : D (1:Register N) = 0 := by simp [D]

end Rotor

end
end Theory.KitaevStrict.JW.Stages
