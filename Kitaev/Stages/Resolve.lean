import Kitaev.Stages.Collect
import Kitaev.Stages.Skew

/-!
# Replacing a local expression by one with the same coefficients

Equality of the collected signed permutations suffices to prove equality
of the operators on every ring containing the two expressions.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevBound KitaevLimit Real MeasureTheory Finset Words

set_option autoImplicit false
noncomputable section
variable {N : ℕ} [NeZero N]

def equivalent (x y : Formula) :=
  (collect (expand x 0)).matchesTree (collect (expand y 0))

theorem equivalent_op {x y : Formula} (hN : 9 ≤ N) (hx : x.width ≤ 9) (hy : y.width ≤ 9)
    (same : equivalent x y = true) : x.op N 0 = y.op N 0 := by
  have b : collect (expand x 0) = collect (expand y 0) := Tree.matches_eq same
  have f (i : ℕ) (hi : i < 2^9) :
      vec N 9 i * x.op N 0 = vec N 9 i * y.op N 0 := by
    rw [x.vec_op hN (by omega) hi,y.vec_op hN (by omega) hi]
    refine sum_congr rfl fun j _ => ?_
    have e : x.matrix 9 0 i j = y.matrix 9 0 i j := by
      rw [matrix,matrix,← expand_eq _ (by omega) _ hi,← expand_eq y (by omega) _ hi,
        ← collect_eval,b,collect_eval]
    rw [e]
  have g (z : Formula) : z.op N 0 =
      ∑ i ∈ range (2^9), star (vec N 9 i)*(vec N 9 i*z.op N 0) := by
    simp_rw [← mul_assoc]
    rw [← sum_mul,parse,one_mul]
  rw [g x,g y]
  exact sum_congr rfl fun i hi => by rw [f i (mem_range.mp hi)]

end
end Theory.KitaevStrict.JW.Stages.Rotor.Formula
