import Kitaev.Stages.Harmonics

/-!
# Controlling the cosine series between sample points

At each point use the endpoint in the direction of the slope for
an upper bound, and the opposite endpoint for a lower bound.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse
open Finset

theorem cos_error (x h : ℝ) (hh : |h| ≤ 1) :
    |cos (x+h) - cos x + sin x*h| ≤ h^2 := by
  rw [cos_add,show cos x*cos h - sin x*sin h - cos x + sin x*h =
    cos x*(cos h-1)+sin x*(h-sin h) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have f : |cos h-1| ≤ h^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x:=h)]
  apply (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one x))).trans
  have w : |h|^3 ≤ h^2 := by
    rw [pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hh
  linarith [abs_sub_sin_le h,sq_nonneg h]

def tangent (t : ℝ) :=
  (∑ i ∈ range 16, (tone i:ℝ)*(-sin (i*(t/2))*(i/2)))/10^10

theorem signal_error (x h : ℝ) (hh : |h| ≤ 1/512) :
    |signal (x+h) - signal x - tangent x*h| ≤ 8/512^2 := by
  unfold signal cosSum tangent
  rw [div_mul_eq_mul_div,← sub_div,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 10^10),div_le_iff₀ (by norm_num),sum_mul,
    ← sum_sub_distrib,← sum_sub_distrib]
  let w : ℕ → ℕ := fun i => (tone i).natAbs * i^2
  have sw : (∑ i ∈ range 16,w i) ≤ 32*10^10 := by unfold w;decide +kernel
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ i ∈ range 16, (w i:ℝ) * (1/(4*512^2)))
  · refine sum_le_sum fun i hi => ?_
    have ui : (i:ℝ) ≤ 15 := by exact_mod_cast (show i≤15 by have := mem_range.mp hi;omega)
    have v : |(i:ℝ)/2*h| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity)]
      exact (mul_le_mul (by linarith : (i:ℝ)/2 ≤ 15/2) hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show ↑(tone i)*cos (i*((x+h)/2))-↑(tone i)*cos (i*(x/2))-
        ↑(tone i)*(-sin (i*(x/2))*(i/2))*h =
        ↑(tone i)*(cos (i*(x/2)+i/2*h)-cos (i*(x/2))+sin (i*(x/2))*(i/2*h))
        by rw [show (i:ℝ)*((x+h)/2) = i*(x/2)+i/2*h by ring];ring,abs_mul]
    apply (mul_le_mul_of_nonneg_left (cos_error _ _ v) (abs_nonneg _)).trans
    unfold w
    rw [Nat.cast_mul,Nat.cast_pow,← Int.cast_natCast (tone i).natAbs,Int.natCast_natAbs,Int.cast_abs]
    rw [mul_pow]
    have y := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at y
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y
      (by positivity : 0 ≤ ((i:ℝ)/2)^2)) (abs_nonneg _)).trans_eq (by ring)
  rw [← sum_mul,← Nat.cast_sum]
  have z : (↑(∑ i ∈ range 16,w i):ℝ) ≤ 32*10^10 := by exact_mod_cast sw
  linarith

theorem signal_cell {a b t : ℝ} (ht : t ∈ Icc a b) (h : b-a ≤ 1/512) :
    min (signal a) (signal b) - 8/512^2 ≤ signal t ∧
    signal t ≤ max (signal a) (signal b) + 8/512^2 := by
  have l := signal_error t (a-t) (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have r := signal_error t (b-t) (abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  rw [add_sub_cancel,abs_le] at l r
  rcases le_total 0 (tangent t) with z|z
  · have m := mul_nonpos_of_nonneg_of_nonpos z (sub_nonpos.mpr ht.1)
    have n := mul_nonneg z (sub_nonneg.mpr ht.2)
    constructor
    · linarith [min_le_left (signal a) (signal b)]
    · linarith [le_max_right (signal a) (signal b)]
  have m := mul_nonneg_of_nonpos_of_nonpos z (sub_nonpos.mpr ht.1)
  have n := mul_nonpos_of_nonpos_of_nonneg z (sub_nonneg.mpr ht.2)
  constructor
  · linarith [min_le_right (signal a) (signal b)]
  · linarith [le_max_left (signal a) (signal b)]

end Pulse

end
end Theory.KitaevStrict.JW.Stages
