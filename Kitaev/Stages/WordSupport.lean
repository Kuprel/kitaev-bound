import Kitaev.Stages.RowCheck
import Kitaev.Upper.Interaction

/-!
# Support, norm and translation of local expressions

The grading requirement is used only for support. Odd monomials
anticommute with the test generators outside the interval.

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

namespace Formula

def degree : Formula → ℤ
  | one | z _ => 1
  | b _ => -1
  | scale _ x | move _ x => x.degree
  | add x _ => x.degree
  | mul x y => y.degree*x.degree

def homogeneous : Formula → Bool
  | one | b _ | z _ => true
  | scale _ x | move _ x => x.homogeneous
  | add x y => x.homogeneous && y.homogeneous && (x.degree == y.degree)
  | mul x y => x.homogeneous && y.homogeneous

variable {a n : ℕ} {i : ℤ} {g : Register N}

theorem outside (x : Formula) (hg : Site N i g) (ha : a+x.width ≤ n)
    (e : ∀ j : ℤ, 0 ≤ j → j < n → ¬Int.ModEq N i j)
    (p : x.homogeneous = true) :
    g*x.op N a = x.degree • (x.op N a*g) := by
  induction x generalizing a with
  | one => simp [degree,op]
  | z j =>
    rw [degree,one_smul,op]
    exact (z_here (N:=N) ↑(a+j) i g hg
      (fun r hr hr' => e _ (by omega) (by rw [width] at ha;omega))).eq
  | b j =>
    rw [degree,neg_smul,one_smul,op]
    rcases hg with rfl|rfl
    · exact BB (e _ (by omega) (by rw [width] at ha;omega))
    exact CB ..
  | add x y u v =>
    simp only [homogeneous,Bool.and_eq_true,beq_iff_eq] at p
    rw [width] at ha
    rw [op,mul_add,u (by omega) p.1.1,v (by omega) p.1.2,add_mul,degree,smul_add,p.2]
  | mul x y u v =>
    simp only [homogeneous,Bool.and_eq_true] at p
    rw [width] at ha
    rw [op,← mul_assoc,u (by omega) p.1,smul_mul_assoc,mul_assoc,v (by omega) p.2,mul_smul_comm,
      smul_smul,degree,mul_comm y.degree, mul_assoc]
  | scale k x u =>
    rw [width] at ha
    rw [op,mul_smul_comm,u ha p,smul_mul_assoc,degree,smul_comm k]
  | move l x u => rw [width] at ha;exact u (by omega) p

theorem here (x : Formula) (ha : a+x.width ≤ n) (p : x.homogeneous = true) (q : x.degree = 1) :
    Within 0 n (x.op N a) := by
  intro i y hy e
  have k := x.outside hy ha e p
  rw [q,one_smul] at k
  exact k

theorem moved (x : Formula) (i a : ℕ) :
    (shift N).t i (x.op N a) = x.op N (i+a) := by
  induction x generalizing a <;>
    simp only [op,map_one,map_add,map_mul,map_zsmul,tB,tZ, Nat.cast_add,add_assoc, *]

omit [NeZero N] in
theorem norm_unit {y : Register N} (a : star y = y) (h : y*y=1) : ‖y‖ = 1 := by
  have t := CStarRing.norm_star_mul_self (x:=y)
  rw [a,h,norm_one] at t
  nlinarith [norm_nonneg y]

theorem size (x : Formula) (a : ℕ) : ‖x.op N a‖ ≤ (x.mass:ℝ) := by
  induction x generalizing a with
  | one => simp [op,mass]
  | b j => simp [op,mass,norm_unit (Bs _) (Bsq _)]
  | z j => simp [op,mass,norm_unit (Zs _) (Zsq _)]
  | add x y u v =>
    rw [op,mass,Int.cast_add]
    exact (norm_add_le ..).trans (add_le_add (u a) (v a))
  | mul x y u v =>
    rw [op,mass,Int.cast_mul]
    exact (norm_mul_le ..).trans (mul_le_mul (u a) (v a) (norm_nonneg _)
      ((norm_nonneg _).trans (u a)))
  | scale k x u =>
    rw [op,mass,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,
      Int.cast_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (u a) (abs_nonneg _)
  | move l x u => exact u _

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
