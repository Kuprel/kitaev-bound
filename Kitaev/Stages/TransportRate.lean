import Kitaev.Stages.Offset

/-!
# Transport rates with the change in radius included

Keep the factor a − 411/1000 in the improvement. On the shorter window
a part of its coefficient for the cubic power of the ratio can be paid
from the constant and linear terms, since the ratio is in [0,1].
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

def transportJ (a : ℝ) := 33228*a^2 + 2800*a
def transportK (a : ℝ) := 37080*a^3 + 2720*a^2
def transportU (a : ℝ) := 40000*a^5 + 2291*a^4
def transportV (a : ℝ) := 21907*a^17

def transportLong (a l : ℝ) := transportJ a + transportK a/l
def transportShort (a l : ℝ) := 979/1000*transportJ a + 87/100*transportK a/l +
  transportU a/l^3 + transportV a/l^15

namespace Window

variable {a q l : ℝ} (w : Window a q l)
include w

theorem long_price :
    9/10*(a*((42715+46545*(a/l))*a - (5797+5350*(a/l))*Rebate.shiftCost a)) ≤
      transportLong a l - (640*a+630*a^2/l) := by
  have h := w.ratio.1
  have m := w.pos.le
  unfold Rebate.shiftCost transportLong transportJ transportK
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [m, sq_nonneg a, mul_nonneg m h, mul_nonneg (sq_nonneg a) h]

theorem short_price :
    9/10*(a*((41774 + 38239*(a/l) + 50610*(a/l)^3 + 24341*(a/l)^15)*a -
      (5797 + 4338*(a/l) + 4080*(a/l)^3)*Rebate.shiftCost a)) ≤
      transportShort a l - (625*a+1470*a^2/l) := by
  obtain ⟨hp,hq⟩ := w.ratio
  have h : a/l ∈ Icc 0 1 := ⟨hp,hq⟩
  have m := w.pos.le
  have b := mul_nonneg m w.slack
  have c : (a/l)^3 ≤ a/l := pow_le_of_le_one h.1 h.2 (by decide)
  have e := mul_nonneg b (sub_nonneg.mpr (c.trans h.2))
  have f := mul_nonneg b (sub_nonneg.mpr c)
  unfold Rebate.shiftCost at b e f ⊢
  unfold transportShort transportJ transportK transportU transportV
  have n := h.1
  simp only [div_eq_mul_inv, ← inv_pow] at e f n ⊢
  linarith only [m, b, mul_nonneg m n, mul_nonneg b n, mul_nonneg m (pow_nonneg n 3),
    e, f, mul_nonneg (sq_nonneg a) (pow_nonneg n 15), mul_nonneg (sq_nonneg a) (pow_nonneg n 3)]

end Window

end
end Theory.KitaevStrict.JW.Stages
