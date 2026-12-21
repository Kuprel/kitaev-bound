import Kitaev.Stages.Adjustment
import Kitaev.Stages.RotTaylor

/-!
# Interpolating two local corrections

The required periodic sum is affine in the displaced parameter. Two
positive local representatives suffice for the full interval, and
the formula remains continuous outside that interval.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

variable {s : ℝ}

structure Certified (N : ℕ) [NeZero N] (s : ℝ) (y : Register N) : Prop where
  nonneg : 0 ≤ y
  size : ‖y‖ ≤ 270
  localOp : Off 0 6 y
  identity : (shift N).S y = target N s

structure Ends (N : ℕ) [NeZero N] where
  left : Register N
  right : Register N

structure Ends.Valid (p : Ends N) : Prop where
  left : Certified N 0 p.left
  right : Certified N (8/1000) p.right

variable {p : Ends N}

def Ends.mix (p : Ends N) (s : ℝ) :=
  (1-125*s) • p.left + (125*s) • p.right

theorem Ends.cont (p : Ends N) : Continuous p.mix := by
  unfold mix;fun_prop

theorem Ends.Valid.sa (h : p.Valid) (s : ℝ) : IsSelfAdjoint (p.mix s) :=
  ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.of_nonneg h.left.nonneg)).add
    ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.of_nonneg h.right.nonneg))

theorem Ends.Valid.identity (h : p.Valid) (s : ℝ) :
    (shift N).S (p.mix s) = target N s := by
  rw [Ends.mix,Shift.S_add,Shift.S_real,Shift.S_real,h.left.identity,h.right.identity]
  unfold target
  module

theorem Ends.Valid.inside (h : p.Valid) (hs : s ∈ Icc 0 (1/125)) :
    Certified N s (p.mix s) := by
  have a : 0 ≤ 1-125*s := by linarith [hs.2]
  have b : 0 ≤ 125*s := by linarith [hs.1]
  refine ⟨add_nonneg (smul_nonneg a h.left.nonneg) (smul_nonneg b h.right.nonneg),?_,?_,h.identity _⟩
  · refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg a,Real.norm_of_nonneg b]
    linarith [mul_le_mul_of_nonneg_left h.left.size a, mul_le_mul_of_nonneg_left h.right.size b]
  intro i g hg hi
  exact ((h.left.localOp i g hg hi).smul_right _).add_right
    ((h.right.localOp i g hg hi).smul_right _)

theorem certificate {x : Formula} {e : ℕ} (hn : 7 ≤ N)
    (hw : (Formula.panel e 9344000 x).width ≤ 7)
    (hm : (Formula.panel e 9344000 x).mass ≤ 34560000000)
    (he : (Formula.panel e 9344000 x).homogeneous = true ∧ (Formula.panel e 9344000 x).degree = 1)
    (pos : 0 ≤ (Formula.panel e 9344000 x).op N 0) :
    Certified N (e/1000) (Formula.localCorrection N e x) := by
  refine ⟨smul_nonneg (by norm_num : (0:ℝ) ≤ 1/128000000) pos,?_,?_,Formula.correction_total hn e x⟩
  · rw [Formula.localCorrection,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have m : ((Formula.panel e 9344000 x).mass:ℝ) ≤ 34560000000 := by exact_mod_cast hm
    linarith [((Formula.panel e 9344000 x).size (N:=N) 0).trans m]
  exact (((Formula.panel e 9344000 x).here (n:=7) (a:=0) (N:=N) (by omega) he.1 he.2).real _).off
    (by omega) (by omega)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
