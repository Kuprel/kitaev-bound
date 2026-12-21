import Kitaev.Stages.Quadrature

/-!
# Exponential and second-order moments for a shorter time interval

The first moment is exactly 5/4 times the one already bounded.
The second moment is the integral of (2/15 + 5 t)²/2.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Faster
open Pulse Finset

def area (t : ℝ) := (3/16)*(exp (2/15+16/3*t)-exp (2/15))-t

theorem area_deriv (t : ℝ) : HasDerivAt area (exp (2/15+16/3*t)-1) t := by
  have a := hasDerivAt_id' t
  convert (((((a.const_mul (16/3:ℝ)).const_add (2/15:ℝ)).exp.sub_const
    (exp (2/15))).const_mul (3/16:ℝ)).sub a) using 1 <;> first | rfl | ring

theorem area_mono : MonotoneOn area (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => exp (2/15+16/3*t)-1) (convex_Ici _)
    (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).hasDerivWithinAt)
  intro t ht
  have : 0 ≤ t := interior_subset ht
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

theorem area_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area t :=
  (show (0:ℝ) = area 0 by simp [area]).le.trans (area_mono (self_mem_Ici) ht ht)

theorem area_cont : Continuous area :=
  continuous_iff_continuousAt.mpr fun t => (area_deriv t).continuousAt

theorem exp_small : exp (2/15) ≤ 11426310/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_lower : 1142630/1000000 ≤ exp (2/15) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_step : exp (1/96) ≤ 10104712/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_big : exp (2/3) ≤ 19477350/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 11)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

def expNum (j : ℕ) := 11426310 * 19477350^(j/64) * 10104712^(j%64)
def expDen (j : ℕ) := 10000000^(1+j/64+j%64)
def expCeil (j : ℕ) := Pulse.unit * expNum j / expDen j + 1

theorem exp_at (j : ℕ) :
    exp (2/15+16/3*mesh j) ≤ (expCeil j:ℝ)/Pulse.unit := by
  have e : 2/15+16/3*mesh j = (2/15+(↑(j/64:ℕ):ℝ)*(2/3))+((j%64:ℕ):ℝ)*(1/96) := by
    have b : (64:ℝ)*↑(j/64:ℕ)+↑(j%64:ℕ) = j := by exact_mod_cast Nat.div_add_mod j 64
    unfold mesh;linarith
  rw [e,exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  apply le_trans _ (round_up _ (by unfold expDen;positivity))
  calc
    _ ≤ 11426310/10000000 * ((19477350:ℝ)/10000000)^(j/64) *
          ((10104712:ℝ)/10000000)^(j%64) := by
      gcongr
      · exact exp_small
      · exact exp_big
      · exact exp_step
    _ = _ := by
      unfold expNum expDen
      push_cast
      rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,pow_add,pow_add,pow_one]

def areaNum (j : ℕ) := 3*512*expCeil j-(3*512*1142630000000+16*j*Pulse.unit)

theorem area_at (j : ℕ) : area (mesh j) ≤ (areaNum j:ℝ)/(16*512*Pulse.unit) := by
  apply le_trans _ (div_le_div_of_nonneg_right (minus _ _) (by unfold Pulse.unit;positivity))
  have u := exp_at j
  unfold area
  push_cast
  unfold Pulse.unit mesh at *
  norm_num at *
  linarith [exp_lower]

end Faster

end
end Theory.KitaevStrict.JW.Stages
