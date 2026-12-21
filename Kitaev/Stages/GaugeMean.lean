import Kitaev.Stages.CutGauge
import Kitaev.Stages.SwiftAverage

/-!
# Averaging the extra term

The unintegrated exponential cost has a nonzero value at zero.
Use the same interval sums that enter the primitive estimates.
Completing a square bounds the first absolute moment.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

variable {r t x k d : ℝ}

theorem simple_first (t : ℝ) : t ≤ 81/800 + Pulse.simple t := by
  unfold Pulse.simple
  nlinarith [sq_nonneg (t-9/40)]

theorem mean_slope (hr : r ∈ Icc 0 1) (hx : 0 ≤ x) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (A : ℝ → ℝ) (ha : Continuous A)
    (eq : ∀ u, k*(A u+u) = exp (x+k*u)-exp x)
    (small : (∫ u in -t..t, f u * Pulse.simple |u|) ≤ 13/100)
    (big : (∫ u in -t..t, f u * A |u|) ≤ d) :
    (∫ u in -t..t, f u * slope r (x+k*|u|)) ≤
      x+k*(81/800+13/100)+r*(exp x-1-x+k*d) := by
  let c := x+k*(81/800)+r*(exp x-1-x)
  have cp : 0 ≤ c :=
    add_nonneg (by positivity) (mul_nonneg hr.1 (by linarith [add_one_le_exp x]))
  have ab : -t ≤ t := by linarith
  have h (u : ℝ) : f u * slope r (x+k*|u|) ≤
      c*f u + k*(f u*Pulse.simple |u|) + (r*k)*(f u*A |u|) := by
    have v : slope r (x+k*|u|) ≤ c+k*Pulse.simple |u|+r*k*A |u| := by
      unfold slope c
      linarith only [mul_le_mul_of_nonneg_left (simple_first |u|) hk,
        congrArg (fun y => r*y) (eq |u|)]
    exact (mul_le_mul_of_nonneg_left v (f_nn _)).trans_eq (by ring)
  have b : Continuous fun u => c*f u := continuous_const.mul f_cont
  have e : Continuous fun u => k*(f u*Pulse.simple |u|) :=
    continuous_const.mul (f_cont.mul (Pulse.simple_cont.comp continuous_id.abs))
  have g : Continuous fun u => r*k*(f u*A |u|) :=
    continuous_const.mul (f_cont.mul (ha.comp continuous_id.abs))
  have a : Continuous fun u => f u * slope r (x+k*|u|) :=
    f_cont.mul (by unfold slope;fun_prop)
  have be : Continuous fun u => c*f u + k*(f u*Pulse.simple |u|) := b.add e
  have beg : Continuous fun u => c*f u + k*(f u*Pulse.simple |u|) + r*k*(f u*A |u|) := be.add g
  apply (intervalIntegral.integral_mono_on ab (a.intervalIntegrable _ _)
    (beg.intervalIntegrable _ _) (fun u _ => h u)).trans
  rw [intervalIntegral.integral_add (be.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    intervalIntegral.integral_add (b.intervalIntegrable _ _) (e.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have m : (∫ u in -t..t, f u) ≤ 1 := by
    rw [intervalIntegral.integral_of_le ab]
    exact (setIntegral_le_integral f_int (ae_of_all _ f_nn)).trans_eq f_total
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left m cp)
    (mul_le_mul_of_nonneg_left small hk))
    (mul_le_mul_of_nonneg_left big (mul_nonneg hr.1 hk))).trans_eq
  unfold c
  ring

theorem long_slope (hr : r ∈ Icc 0 1) :
    (∫ u in (-9:ℝ)..9, f u * rise r |u|) ≤ 103/100+111/100*r := by
  apply (mean_slope (x:=1/10) (k:=4) (t:=9) hr (by norm_num) (by norm_num) (by norm_num)
    Pulse.area Pulse.area_cont (by intro u;unfold Pulse.area;ring)
    Pulse.integral_simple Pulse.integral_area).trans
  linarith [mul_le_mul_of_nonneg_left Pulse.exp_small hr.1,hr.1]

def quickRise (r u : ℝ) := slope r (2/15+16/3*u)

theorem short_slope (cert : Burst.Bounds) (hr : r ∈ Icc 0 1) :
    (∫ u in (-6:ℝ)..6, f u * quickRise r |u|) ≤ 137/100+345/100*r := by
  apply (mean_slope (x:=2/15) (k:=16/3) (t:=6) hr (by norm_num) (by norm_num) (by norm_num)
    Faster.area Faster.area_cont (by intro u;unfold Faster.area;ring)
    Burst.first_int cert.exp_cost).trans
  linarith [mul_le_mul_of_nonneg_left Faster.exp_small hr.1,hr.1]
end Rotor

end
end Theory.KitaevStrict.JW.Stages
