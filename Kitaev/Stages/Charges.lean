import Kitaev.Stages.Carrier

/-!
# Two bounds for the time integral

The first is the exponential envelope and the second its linear part
integrated over the same window.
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

def area (t : ℝ) := (1/4)*(exp (1/10+4*t)-exp (1/10))-t

theorem area_deriv (t : ℝ) : HasDerivAt area (exp (1/10+4*t)-1) t := by
  have a := hasDerivAt_id' t
  convert (((((a.const_mul (4:ℝ)).const_add (1/10:ℝ)).exp.sub_const
    (exp (1/10))).const_mul (1/4:ℝ)).sub a) using 1 <;> first | rfl | ring

theorem area_mono : MonotoneOn area (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => exp (1/10+4*t)-1) (convex_Ici _)
    (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).hasDerivWithinAt)
  intro t ht
  have : 0 ≤ t := interior_subset ht
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

theorem area_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area t :=
  (show (0:ℝ) = area 0 by simp [area]).le.trans (area_mono (self_mem_Ici) ht ht)

theorem area_cont : Continuous area :=
  continuous_iff_continuousAt.mpr fun t => (area_deriv t).continuousAt

def simple (t : ℝ) := t/10+2*t^2
theorem simple_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ simple t := by unfold simple;positivity
theorem simple_cont : Continuous simple := by unfold simple;fun_prop
theorem simple_mono : MonotoneOn simple (Ici 0) := by
  intro t (h : 0 ≤ t) u _ p
  unfold simple;gcongr

def unit : ℕ := 10^12

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem round_up (u : ℕ) {v : ℕ} (h : 0 < v) :
    (u:ℝ) / v ≤ ((unit*u/v+1:ℕ):ℝ) / unit := by
  rw [div_le_div_iff₀ (by exact_mod_cast h) unit_pos,mul_comm _ (unit:ℝ),mul_comm _ (v:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (unit*u) h).le

theorem minus (x y : ℕ) : (x:ℝ) - y ≤ ((x-y:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast Nat.sub_le_iff_le_add.mp (le_refl (x-y))

theorem exp_small : exp (1/10) ≤ 11051710/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_lower : 1105170/1000000 ≤ exp (1/10) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_step : exp (1/128) ≤ 10078431/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

def expNum (j : ℕ) := 11051710 * 27182819^(j/128) * 10078431^(j%128)
def expDen (j : ℕ) := 10000000^(1+j/128+j%128)
def expCeil (j : ℕ) := unit * expNum j / expDen j + 1

theorem exp_at (j : ℕ) :
    exp (1/10+4*mesh j) ≤ (expCeil j:ℝ)/unit := by
  have e : 1/10+4*mesh j = (1/10+(↑(j/128:ℕ):ℝ)*1)+((j%128:ℕ):ℝ)*(1/128) := by
    have b : (128:ℝ)*↑(j/128:ℕ)+↑(j%128:ℕ) = j := by exact_mod_cast Nat.div_add_mod j 128
    unfold mesh;linarith
  rw [e,exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  apply le_trans _ (round_up _ (by unfold expDen;positivity))
  calc
    _ ≤ 11051710/10000000 * ((27182819:ℝ)/10000000)^(j/128) *
          ((10078431:ℝ)/10000000)^(j%128) := by
      gcongr
      · exact exp_small
      · linarith [exp_one_lt_d9]
      · exact exp_step
    _ = _ := by
      unfold expNum expDen
      push_cast
      rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,pow_add,pow_add,pow_one]

def areaNum (j : ℕ) := 128*expCeil j-(128*1105170000000+j*unit)

theorem area_at (j : ℕ) : area (mesh j) ≤ (areaNum j:ℝ)/(512*unit) := by
  apply le_trans _ (div_le_div_of_nonneg_right (minus _ _) (by unfold unit;positivity))
  have u := exp_at j
  unfold area
  push_cast
  unfold unit mesh at *
  norm_num at *
  linarith [exp_lower]

def simpleNum (j : ℕ) := 512*j+20*j^2
theorem simple_at (j : ℕ) : simple (mesh j) ≤ (simpleNum j:ℝ)/(10*512^2) := by
  unfold simple simpleNum mesh;push_cast;exact le_of_eq (by ring)

theorem area_cap : area 9 ≤ 1200000000000000 := by
  have h := area_at 4608
  have e : areaNum 4608 ≤ 1200000000000000*(512*unit) := by decide +kernel
  rw [show mesh 4608 = 9 by norm_num [mesh] ] at h
  apply h.trans
  rw [div_le_iff₀ (by have := unit_pos;positivity)]
  exact_mod_cast e

end Pulse

end
end Theory.KitaevStrict.JW.Stages
