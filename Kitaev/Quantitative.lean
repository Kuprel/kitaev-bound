import Kitaev.SpinEstimate
import Kitaev.Verify

/-!
# From a local spin margin to a quantitative density bound

A block here has n+1 sites. An admissible witness of norm at most V and
a local margin μ give e ≥ μ² / (2 (2n+1) V²). The factor 2n+1 counts
overlapping placements, including the witness itself. Only the boundary
operators are interpolated between the two endpoint tests.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σz)
noncomputable section

variable {n : ℕ} {A : Register (n+1)} {B : Register n} {α μ V : ℝ}

/-- Count the two orders of each product only once in the square. -/
theorem total_bound (ha : Admissible A) (hv : ‖A‖ ≤ V) (d : ℕ) :
    total A d * total A d ≤
      (((d+1 : ℕ) : ℝ) * (((2*n+1 : ℕ) : ℝ) * V^2)) • (1 : Register (n+d+1)) := by
  have he : ‖A*A‖ ≤ V^2 := by
    rw [sq]
    exact (norm_mul_le A A).trans (mul_self_le_mul_self (norm_nonneg _) hv)
  have hsum : (2 : ℝ) • (total A d * total A d) =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        bracket (move σz A d i) (move σz A d j) := by
    simp only [two_smul, bracket, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, total]
  apply le_of_smul_le_smul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [hsum]
  calc
    _ ≤ ∑ _i ∈ Finset.range (d+1), rate A • (1 : Register (n+d+1)) :=
      Finset.sum_le_sum fun _ hi => row_le ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, smul_smul, rate]
      apply smul_le_smul_of_nonneg_right _ PosSemidef.one.nonneg
      have h := mul_le_mul_of_nonneg_left (add_le_add he he)
        (show 0 ≤ ((d+1 : ℕ) : ℝ) * ((2*n+1 : ℕ) : ℝ) by positivity)
      linarith only [h]

/-- The unit-margin test used by the finite integer checks. -/
theorem density_unit (ha : Admissible A) (hb : Bᴴ = B) (ht : Test α A B)
    (hα : α ∈ Icc 0 (1/2 : ℝ)) (hv : ‖A‖ ≤ V) (hv' : 0 < V) :
    1 / (2 * ((2*n+1 : ℕ) : ℝ) * V^2) ≤ densityE α := by
  let M := ((2*n+1 : ℕ) : ℝ) * V^2
  have hm : 0 < M := by unfold M; positivity
  let t := 1 / M
  have hp : 0 < t := by unfold t; positivity
  have hi : t * M = 1 := one_div_mul_cancel hm.ne'
  have lower (d : ℕ) :
      ((d+1 : ℕ) : ℝ) * (t/2) - t * ends B ≤ cutE α (n+d+1) := by
    have h := energy_lower (block_herm (n+d) α) (total_herm ha d)
      (cut_bottom _ _) hp.le (bracket_total ha hb ht d) (total_bound ha hv d)
    refine le_trans (le_of_eq ?_) h
    change _ = (t * (2 * (((d+1 : ℕ) : ℝ) - ends B)) -
      t*t*(((d+1 : ℕ) : ℝ)*M))/2
    linear_combination (t * ((d+1 : ℕ) : ℝ) / 2) * hi
  rw [mul_assoc, show 1 / (2*M) = t/2 by unfold t; ring]
  by_contra! hn
  obtain ⟨d, hd⟩ := exists_nat_gt
    ((((n:ℝ)+1) * densityE α + t * ends B + Real.sqrt 2 * α - α^2/2 - t/2) /
      (t/2 - densityE α))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hn)).mp hd
  have hu := (cut_bounds hα (n := n+d+1) (by omega)).1
  have hl := lower d
  push_cast at hl hu
  linarith only [hlarge, hu, hl]

/-- In the notation of the paper, [R,A]₊ is the half anticommutator. -/
def localMargin (α μ : ℝ) (A : Register (n+1)) (B : Register n) : Prop :=
  μ • (1 : Register (n+1)) ≤
    (1/2 : ℝ) • bracket (cut α n) A + (back B 1 - front 1 B)

private theorem scale_test (hm : 0 < μ) (h : localMargin α μ A B) :
    Test α (μ⁻¹ • A) (μ⁻¹ • B) := by
  rw [localMargin, cut_eq] at h
  have hs := smul_le_smul_of_nonneg_left h (show (0 : ℝ) ≤ 2 / μ by positivity)
  rw [smul_smul, div_mul_cancel₀ _ hm.ne', smul_add, smul_smul,
    show 2 / μ * (1/2) = μ⁻¹ by ring, div_eq_mul_inv] at hs
  simpa only [Test, bracket, back_smul, front_smul, mul_smul_comm,
    smul_mul_assoc, ← smul_add, ← smul_sub, smul_smul] using hs

private theorem scale_admissible (ha : Admissible A) (r : ℝ) : Admissible (r • A) := by
  constructor
  · rw [conjTranspose_smul, star_trivial, ha.herm]
  · rw [mul_smul_comm, ha.anti, smul_neg, smul_mul_assoc]
  · rw [mul_smul_comm, ha.incoming, smul_neg, smul_mul_assoc]
  · rw [mul_smul_comm, ha.outgoing, smul_neg, smul_mul_assoc]

/-- Quantitative bound for an entire closed interval. The endpoints can
use different boundary corrections but have the same witness and margin. -/
theorem density_margin {x y : ℝ} {X Y : Register n}
    (ha : Admissible A) (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hx : localMargin x μ A X) (hy : localMargin y μ A Y)
    (hm : 0 < μ) (hv : ‖A‖ ≤ V) (hv' : 0 < V)
    (hxy : x < y) (hα : α ∈ Icc 0 (1/2 : ℝ)) (h : α ∈ Icc x y) :
    μ^2 / (2 * ((2*n+1 : ℕ) : ℝ) * V^2) ≤ densityE α := by
  obtain ⟨_, hB, ht⟩ := KitaevCheck.interval_test
    (by rw [conjTranspose_smul, star_trivial, hX])
    (by rw [conjTranspose_smul, star_trivial, hY])
    (scale_test hm hx) (scale_test hm hy) hxy h
  have hf : ‖μ⁻¹ • A‖ ≤ μ⁻¹ * V := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ μ⁻¹)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hl := density_unit (scale_admissible ha _) hB ht hα hf (by positivity)
  refine le_trans (le_of_eq ?_) hl
  field_simp

end
end Theory.KitaevPauli
