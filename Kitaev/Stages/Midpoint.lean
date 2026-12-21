import Kitaev.Upper.BlendWeight

/-!
# Centering the linear Majorana term

The added difference sums to zero on the ring. With the quadratic
taper it moves half the linear coefficient to the adjacent cell.
This reduces the boundary correction in the square.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Midpoint

variable {N : ℕ} [NeZero N] {i j : ℤ} 

/-- The average of the unshifted and shifted Majorana in the linear part. -/
def mixed (N : ℕ) [NeZero N] (c : ℝ) (i : ℤ) :=
  r N (c-1/2) i + (c/2) • (B N i - B N (i+1))

@[simp] theorem moved (c : ℝ) (i j : ℤ) :
    (shift N).t i (mixed N c j) = mixed N c (i+j) := by
  rw [mixed,map_add,tr,Shift.t_real,map_sub,tB,tB,mixed,add_assoc]

@[simp] theorem symm (hn : 1 < N) (c : ℝ) (i : ℤ) :
    star (mixed N c i) = mixed N c i := by
  simp [mixed,rself hn]

section
omit [NeZero N]

def ac (x y : Register N) := x*y+y*x

theorem flip (x y : Register N) : ac x y = ac y x := add_comm _ _

theorem subL (x y z : Register N) : ac (x-y) z = ac x z - ac y z := by
  rw [ac,sub_mul,mul_sub,ac,ac]; abel

theorem subR (x y z : Register N) : ac x (y-z) = ac x y - ac x z := by
  rw [flip,subL,flip y,flip z]

theorem expand (x y z u : Register N) (c : ℝ) :
    ac (x+c • y) (z+c • u) = ac x z + c • (ac x u + ac y z) + c^2 • ac y u := by
  simp only [ac,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  module

end

theorem bb (h : ¬ Int.ModEq N i j) : ac (B N i) (B N j) = 0 := by
  rw [ac,BB h,neg_add_cancel]

theorem br_far (h : ¬ Int.ModEq N j i) (k : ¬ Int.ModEq N j (i+1)) (s : ℝ) :
    ac (r N s i) (B N j) = 0 := by
  rw [ac,r,← mul_assoc (B N j),(Ba h s).eq,mul_assoc _ (B N j),BB k,
    mul_neg,← mul_assoc,add_neg_cancel]

theorem br_right (hn : 1 < N) (s : ℝ) (i : ℤ) :
    ac (r N s i) (B N (i+1)) = (2:ℝ) • a N s i := by
  have h := Ba (N:=N) (i:=i+1) (j:=i) (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) s
  rw [ac,r,← mul_assoc (B N (i+1)),h.eq,mul_assoc,Bsq,mul_one,two_smul]

theorem br_left (hn : 1 < N) (s : ℝ) (i : ℤ) :
    ac (r N s i) (B N i) = -X N i := by
  have h : B N (i+1)*B N i = -(B N i * B N (i+1)) :=
    BB (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm)
  rw [ac,r,mul_assoc,h,mul_neg,← mul_assoc,← mul_assoc,add_comm,← sub_eq_add_neg,← sub_mul,
    a_step]

theorem apart (c : ℝ) (hi : i+1 < j) (hj : j+1 < i+N) :
    ac (mixed N c i) (mixed N c j) = 0 := by
  have ij : ¬ Int.ModEq N i j := mod_ne (by omega) (by omega)
  have ik : ¬ Int.ModEq N i (j+1) := mod_ne (by omega) (by omega)
  have kj : ¬ Int.ModEq N (i+1) j := mod_ne (by omega) (by omega)
  have kl : ¬ Int.ModEq N (i+1) (j+1) := mod_ne (by omega) (by omega)
  have v (s : ℝ) : ac (r N s i) (r N s j) = 0 := by
    let d := (j-i).toNat
    have e : i + (d:ℤ) = j := by dsimp [d];omega
    have f := congrArg ((shift N).t i) (r_far s d (by omega) (by omega : d+1 < N))
    simpa only [ac,map_add,map_mul,tr,add_zero,e,map_zero] using f
  rw [mixed,mixed,expand,subR,subL,subR,subL,subL,v,br_far (ij ∘ Int.ModEq.symm)
    (kj ∘ Int.ModEq.symm),br_far (ik ∘ Int.ModEq.symm) (kl ∘ Int.ModEq.symm),
    flip (B N i) (r N _ j),flip (B N (i+1)) (r N _ j),br_far ij ik,br_far kj kl,bb ij,bb kj,bb ik,bb kl]
  simp

end Midpoint

end
end Theory.KitaevStrict.JW.Stages
