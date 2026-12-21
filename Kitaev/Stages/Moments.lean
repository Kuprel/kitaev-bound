import Kitaev.Stages.Quadrature

/-!
# Exponential and second-order moments for a shorter time interval

The first moment is exactly 5/4 times the one already bounded.
The second moment is the integral of (1/8 + 5 t)²/2.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Burst
open Pulse Finset

def area (t : ℝ) := (1/5)*(exp (1/8+5*t)-exp (1/8))-t

theorem area_deriv (t : ℝ) : HasDerivAt area (exp (1/8+5*t)-1) t := by
  have a := hasDerivAt_id' t
  convert (((((a.const_mul (5:ℝ)).const_add (1/8:ℝ)).exp.sub_const
    (exp (1/8))).const_mul (1/5:ℝ)).sub a) using 1 <;> first | rfl | ring

theorem area_mono : MonotoneOn area (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => exp (1/8+5*t)-1) (convex_Ici _)
    (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).hasDerivWithinAt)
  intro t ht
  have : 0 ≤ t := interior_subset ht
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

theorem area_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area t :=
  (show (0:ℝ) = area 0 by simp [area]).le.trans (area_mono (self_mem_Ici) ht ht)

theorem area_cont : Continuous area :=
  continuous_iff_continuousAt.mpr fun t => (area_deriv t).continuousAt

theorem exp_small : exp (1/8) ≤ 11331485/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_lower : 1133148/1000000 ≤ exp (1/8) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_step : exp (5/512) ≤ 10098135/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_big : exp (5/8) ≤ 18682460/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 11)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

def expNum (j : ℕ) := 11331485 * 18682460^(j/64) * 10098135^(j%64)
def expDen (j : ℕ) := 10000000^(1+j/64+j%64)
def expCeil (j : ℕ) := Pulse.unit * expNum j / expDen j + 1

theorem exp_at (j : ℕ) :
    exp (1/8+5*mesh j) ≤ (expCeil j:ℝ)/Pulse.unit := by
  have e : 1/8+5*mesh j = (1/8+(↑(j/64:ℕ):ℝ)*(5/8))+((j%64:ℕ):ℝ)*(5/512) := by
    have b : (64:ℝ)*↑(j/64:ℕ)+↑(j%64:ℕ) = j := by exact_mod_cast Nat.div_add_mod j 64
    unfold mesh;linarith
  rw [e,exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  apply le_trans _ (round_up _ (by unfold expDen;positivity))
  calc
    _ ≤ 11331485/10000000 * ((18682460:ℝ)/10000000)^(j/64) *
          ((10098135:ℝ)/10000000)^(j%64) := by
      gcongr
      · exact exp_small
      · exact exp_big
      · exact exp_step
    _ = _ := by
      unfold expNum expDen
      push_cast
      rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,pow_add,pow_add,pow_one]

def areaNum (j : ℕ) := 512*expCeil j-(512*1133148000000+5*j*Pulse.unit)

theorem area_at (j : ℕ) : area (mesh j) ≤ (areaNum j:ℝ)/(5*512*Pulse.unit) := by
  apply le_trans _ (div_le_div_of_nonneg_right (minus _ _) (by unfold Pulse.unit;positivity))
  have u := exp_at j
  unfold area
  push_cast
  unfold Pulse.unit mesh at *
  norm_num at *
  linarith [exp_lower]

def second (t : ℝ) := t/128+5/16*t^2+25/6*t^3

theorem second_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ second t := by unfold second;positivity
theorem second_cont : Continuous second := by unfold second;fun_prop
theorem second_mono : MonotoneOn second (Ici 0) := by
  intro t (h : 0 ≤ t) u _ p
  unfold second;gcongr

def secondNum (j : ℕ) := 3*2^12*j+960*j^2+25*j^3
theorem second_at (j : ℕ) : second (mesh j) ≤ (secondNum j:ℝ)/(6*512^3) := by
  unfold second secondNum mesh;push_cast;exact le_of_eq (by ring)

end Burst
end
end Theory.KitaevStrict.JW.Stages
