import Kitaev.Stages.DensitySupport

/-!
# Choosing the displacement and paying for the cubic remainder

Use a positive denominator on the whole real line so the resulting
path is continuous. Only the estimates on the indicated ranges enter
the lower bound.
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

def amp (r : ℝ) := 1+162*r^2
def tilt (s r : ℝ) := amp r*(s+r)
def delay (r : ℝ) := amp r*r
def reserve (r : ℝ) := 162*(amp r)⁻¹-160*amp r
def rebate (s r k : ℝ) := 3/25*amp r-162*(s+r)^2/2+k-1/2

theorem amp_one (r : ℝ) : 1 ≤ amp r := by unfold amp;linarith [sq_nonneg r]
theorem amp_pos (r : ℝ) : 0 < amp r := zero_lt_one.trans_le (amp_one r)

structure Allowed (s r k : ℝ) : Prop where
  start : 0 ≤ s
  stop : s ≤ 1/620
  lo : 0 ≤ r
  hi : r ≤ 1/200
  covers : 38024/100000+31/10*r ≤ k
  ceiling : k ≤ 1/2

variable {s r k : ℝ}

namespace Allowed
variable (h : Allowed s r k)
include h

theorem small : amp r ≤ 201/200 := by
  unfold amp
  linarith [pow_le_pow_left₀ h.lo h.hi 2]

theorem short : tilt s r ∈ Icc 0 (1/125) := by
  have a := h.lo
  have b := h.start
  have := amp_pos r
  refine ⟨mul_nonneg this.le (by positivity),?_⟩
  exact (mul_le_mul h.small (add_le_add h.stop h.hi) (by positivity) (by norm_num)).trans
    (by norm_num)

theorem param : tilt s r ∈ Icc 0 (1/96) := ⟨h.short.1,h.short.2.trans (by norm_num)⟩

theorem time : delay r ∈ Icc 0 (51/10000) :=
  ⟨mul_nonneg (amp_pos _).le h.lo,(mul_le_mul h.small h.hi h.lo (by norm_num)).trans (by norm_num)⟩

theorem ref : reserve r ∈ Icc 0 2 := by
  have a := amp_pos r
  have b : 200/201 ≤ (amp r)⁻¹ := (le_inv_comm₀ (by norm_num) a).mpr (by linarith [h.small])
  have g : (amp r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (amp_one _)
  unfold reserve
  constructor <;> linarith [amp_one r,h.small]

theorem beta : 162*r*s ∈ Icc 0 (2/1000) := by
  have a := h.start
  have b := h.lo
  exact ⟨by positivity,by linarith [mul_le_mul h.hi h.stop a (by norm_num)]⟩

theorem allowance : 162*r*s*(8/5) + 2*r*(amp r)^2 ≤ rebate s r k := by
  have a : s*r ≤ 1/620*r := mul_le_mul_of_nonneg_right h.stop h.lo
  have y : r^2 ≤ 1/200*r := by simpa only [sq] using mul_le_mul_of_nonneg_right h.hi h.lo
  have b := pow_le_pow_left₀ h.start h.stop 2
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (amp_pos _).le h.small 2) h.lo
  unfold rebate amp
  unfold amp at z
  linarith only [a,y,b,z,h.covers,h.lo]

theorem cash : rebate s r k ∈ Icc 0 1 := by
  constructor
  · exact le_trans (add_nonneg (mul_nonneg h.beta.1 (by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) h.lo) (sq_nonneg _))) h.allowance
  unfold rebate
  linarith [h.ceiling,h.small,sq_nonneg (s+r)]

theorem rim : (amp r)⁻¹*((delay r)^3/6*12) ≤ r^2*(rebate s r k-162*r*s*(8/5)) := by
  have a : (amp r)⁻¹*((delay r)^3/6*12) = r^2*(2*r*(amp r)^2) := by
    have := amp_pos r
    unfold delay
    field_simp
    ring
  rw [a]
  exact mul_le_mul_of_nonneg_left (by linarith [h.allowance]) (sq_nonneg _)

end Allowed
end Rotor

end
end Theory.KitaevStrict.JW.Stages
