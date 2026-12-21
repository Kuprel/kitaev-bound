import Kitaev.Stages.Panels
import Kitaev.Stages.Convex

/-!
Interpolate the powers in the exponential at orders one, two, four and sixteen.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Burst
open Finset

variable {r t : ℝ}

theorem remainder_le (hr : r ∈ Set.Icc 0 1) (ht : 0 ≤ t) (k : ℕ) :
    exp (r*t) - ∑ i ∈ Finset.range k, (r*t)^i / i.factorial ≤
      r^k * (exp t - ∑ i ∈ Finset.range k, t^i / i.factorial) := by
  have h (y : ℝ) := (hasSum_nat_add_iff' k).mpr (NormedSpace.expSeries_div_hasSum_exp y)
  rw [exp_eq_exp_ℝ]
  apply hasSum_le _ (h (r*t)) ((h t).mul_left (r^k))
  intro i
  rw [mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.1 hr.2 (by omega : k ≤ i+k))
      (by positivity)) (by positivity)

theorem power_line {i j k : ℕ} {a b : ℝ} (hr : 0 ≤ r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hw : a*i+b*j = k) :
    r^k ≤ a*r^i+b*r^j := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,zero_pow hi.ne',zero_pow hj.ne',zero_pow hk.ne']
  have p := convexOn_exp.2 (mem_univ ((i:ℝ)*log r)) (mem_univ ((j:ℝ)*log r)) ha hb hab
  simp only [smul_eq_mul,← mul_assoc,← add_mul,hw,exp_nat_mul,exp_log h] at p
  exact p

theorem chord_term (hr : 0 ≤ r) (ht : 0 ≤ t) (k : ℕ) (hl : 4 ≤ k) (hu : k ≤ 16) :
    (r*t)^k/k.factorial ≤
      (((16:ℝ)-k)/12*r^4+((k:ℝ)-4)/12*r^16) * t^k/k.factorial := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hl
  have g : (k:ℝ) ≤ 16 := by exact_mod_cast hu
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact power_line (i:=4) (j:=16) hr (by decide) (by decide) (by omega)
    (by linarith) (by linarith) (by ring) (by push_cast;ring)

def linear (r : ℝ) := 1-r
def quadratic (r : ℝ) := r-r^3
def lighter (r : ℝ) := r^3-r^15

theorem coeffs (h : r ∈ Set.Icc 0 1) :
    0 ≤ linear r ∧ 0 ≤ quadratic r ∧ 0 ≤ lighter r ∧ 0 ≤ r^15 := by
  have p := h.1
  exact ⟨sub_nonneg.mpr h.2, sub_nonneg.mpr (by
    simpa only [pow_one] using pow_le_pow_of_le_one p h.2 (by decide : 1 ≤ 3)),
    sub_nonneg.mpr (pow_le_pow_of_le_one p h.2 (by decide : 3 ≤ 15)),by positivity⟩

def pLow (y : ℝ) := y+y^2/2+y^3/12

def pHigh (y : ℝ) :=
  y^1/12*12 +
  y^2/24*12 +
  y^3/72*12 +
  y^4/288*12 +
  y^5/1440*11 +
  y^6/8640*10 +
  y^7/60480*9 +
  y^8/483840*8 +
  y^9/4354560*7 +
  y^10/43545600*6 +
  y^11/479001600*5 +
  y^12/5748019200*4 +
  y^13/74724249600*3 +
  y^14/1046139494400*2 +
  y^15/15692092416000*1

def slope (r y : ℝ) :=
  linear r*y + quadratic r*pLow y + lighter r*pHigh y + r^15*(exp y-1)

set_option maxHeartbeats 1200000 in
theorem slope_chord {x y : ℝ} (hx : x ≤ r*y) (hy : 0 ≤ y)
    (hr : r ∈ Set.Icc 0 1) : exp x - 1 ≤ r*slope r y := by
  have v := remainder_le hr hy 16
  have c3 := mul_le_mul_of_nonneg_right
    (power_line (i:=2) (j:=4) (k:=3) (a:=1/2) (b:=1/2) hr.1 (by decide)
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (show 0 ≤ y^3 by positivity)
  have c5 := chord_term hr.1 hy 5 (by decide) (by decide)
  have c6 := chord_term hr.1 hy 6 (by decide) (by decide)
  have c7 := chord_term hr.1 hy 7 (by decide) (by decide)
  have c8 := chord_term hr.1 hy 8 (by decide) (by decide)
  have c9 := chord_term hr.1 hy 9 (by decide) (by decide)
  have c10 := chord_term hr.1 hy 10 (by decide) (by decide)
  have c11 := chord_term hr.1 hy 11 (by decide) (by decide)
  have c12 := chord_term hr.1 hy 12 (by decide) (by decide)
  have c13 := chord_term hr.1 hy 13 (by decide) (by decide)
  have c14 := chord_term hr.1 hy 14 (by decide) (by decide)
  have c15 := chord_term hr.1 hy 15 (by decide) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at v c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  unfold slope pHigh pLow linear quadratic lighter
  linarith only [exp_le_exp.mpr hx,v,c3,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15]

end Burst

end
end Theory.KitaevStrict.JW.Stages
