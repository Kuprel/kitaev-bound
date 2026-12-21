import Kitaev.Stages.FastTail

/-!
# Centering a positive factor before estimating its tail

For 0 ≤ x ≤ cI the operator 2x − cI still has norm at most c.
Subtracting a scalar has no effect on a tail, even after evolution.
Thus estimates for the centered operator give half the error at the
factor level and a quarter of the error after completing the square.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {N n : ℕ} [NeZero N] {x y u : Register N} {c : ℝ}

def centered (x : A) (c : ℝ) := (2:ℝ) • x - c • (1:A)

theorem centered_norm {z : A} (hz : 0 ≤ z) (nz : ‖z‖ ≤ c) : ‖centered z c‖ ≤ c := by
  have h := (norm_nonneg z).trans nz
  have sa := IsSelfAdjoint.of_nonneg hz
  have v := leR sa nz
  have k : Commute z (c • (1:A) - z) :=
    ((Commute.one_right _).smul_right _).sub_right (.refl _)
  have e : star (centered z c) * centered z c ≤ c^2 • (1:A) := by
    rw [← sub_nonneg]
    apply (smul_nonneg (show (0:ℝ) ≤ 4 by norm_num)
      (k.mul_nonneg hz (sub_nonneg.mpr v))).trans_eq
    simp only [centered,star_sub,star_smul,star_trivial,sa.star_eq,star_one,
      sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    module
  have b := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c)
    (star_mul_self_nonneg (centered z c))).mpr
      (by rw [Algebra.algebraMap_eq_smul_one];exact e)
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

theorem centered_off (h : Off 0 n x) (c : ℝ) : Off 0 n (centered x c) := by
  intro i g hg hi
  exact ((h i g hg hi).smul_right _).sub_right ((Commute.one_right _).smul_right _)

omit [PartialOrder A] [StarOrderedRing A] in
theorem adj_centered {v z : A} (h : v ∈ unitary A) (c : ℝ) :
    adj v (centered z c) = centered (adj v z) c := by
  rw [centered,adj_sub,adj_smul,adj_smul,adj_fixed h (Commute.one_left _),centered]

theorem tail_centered (n : ℕ) (x : Register N) (c : ℝ) :
    tail n (centered x c) = 2 * tail n x := by
  have a : (insideSpace N n).mkQL (c • (1:Register N)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (fun _ _ _ _ => (Commute.one_right _).smul_right _)
  rw [centered,← tail_smul (by norm_num : (0:ℝ) ≤ 2),tail,map_sub,a,sub_zero,tail]

theorem centered_motion (p : u ∈ unitary (Register N)) (h : IsSelfAdjoint y) (v c : ℝ) :
    tail n (adj u (evolve y v (centered x c))) = 2 * tail n (adj u (evolve y v x)) := by
  rw [evolve,adj_centered (adj_star_mem (wave_unit h v)),adj_centered p,tail_centered,evolve]

end
end Theory.KitaevStrict.JW.Stages
