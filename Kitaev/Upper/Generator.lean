import Kitaev.Upper.Spectral

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Volume-independent bounds on the generator of transport -/

namespace JW
variable {N : ℕ} [NeZero N]

def density (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (V N)
def generator (N : ℕ) [NeZero N] (s : ℝ) := drive (H N s) (totalV N)

theorem generator_sum (hN : 2 < N) (s : ℝ) :
    generator N s = (shift N).S (density N s) :=
  (drive_translate _ (Hself hN s) (fun _ => Shift.t_S ..) _).symm

theorem generator_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (generator N s) :=
  drive_sa (Hself hN _) vself

theorem generator_cont (hN : 2 < N) : Continuous (generator N) :=
  drive_cont continuous_H (Hself hN) _

theorem generator_t (hN : 2 < N) (s : ℝ) (j : ℤ) :
    (shift N).t j (generator N s) = generator N s := by rw [generator_sum hN, Shift.t_S]

theorem density_even (hN : 2 < N) (s : ℝ) : EvenOp (density N s) :=
  drive_comm (Hself hN _) (PiH hN s) PiV

theorem generator_even (hN : 2 < N) (s : ℝ) : EvenOp (generator N s) := by
  rw [generator_sum hN, Shift.S]
  apply Commute.sum_right
  exact fun j _ => (density_even hN s).shift j

theorem interval_length {u t : ℝ} (hu : u ∈ Ι 0 (timeScale*t)) : |u| ≤ timeScale * |t| := by
  rw [← abs_of_pos timeScale_pos,← abs_mul]
  rcases mem_uIoc.mp hu with h|h
  · rw [abs_of_pos h.1,abs_of_pos (h.1.trans_le h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2,abs_of_neg (h.1.trans_le h.2)]
    linarith

instance inside_closed (N : ℕ) [NeZero N] (m : ℕ) :
    IsClosed (insideSpace N m : Set (Register N)) :=
  (insideSpace N m).closed_of_finiteDimensional

theorem tail_int (m : ℕ) {y : ℝ → Register N} (h : Integrable y volume)
    {g : ℝ → ℝ} (a : Integrable g volume) (k : ∀ t, tail m (y t) ≤ g t) :
    tail m (∫ t, y t) ≤ ∫ t, g t := by
  rw [tail, ← (insideSpace N m).mkQL.integral_comp_comm h]
  exact norm_integral_le_of_norm_le a (ae_of_all _ k)

theorem tail_interval (m : ℕ) {y : ℝ → Register N} {a b C : ℝ}
    (h : IntervalIntegrable y volume a b) (k : ∀ t ∈ Ι a b, tail m (y t) ≤ C) :
    tail m (∫ t in a..b, y t) ≤ C*|b-a| := by
  rw [tail, ← (insideSpace N m).mkQL.intervalIntegral_comp_comm h]
  exact intervalIntegral.norm_integral_le_of_norm_le_const k

theorem tail_smul {x : Register N} {b : ℝ} (h : 0 ≤ b) (m : ℕ) :
    tail m (b • x) = b * tail m x := by
  rw [tail, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h, tail]

end JW

end
end Theory.KitaevStrict
