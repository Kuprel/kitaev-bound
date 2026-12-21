import Kitaev.Upper.Filter

/-!
# A rational upper sum for the transport rate

The quantity to integrate is the product of the filter and the
primitive of the exponential crossing bound. All grid data below are
computed from natural numbers. The only rounding rule is division
followed by adding one.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict

set_option autoImplicit false
noncomputable section

open MeasureTheory Real
open scoped Interval

namespace Band

/-- Integral of the exponential crossing weight, without its constant prefactor. -/
def area (t : ℝ) := (5/16)*(exp (2/25+16/5*t)-exp (2/25))-t

theorem area_deriv (t : ℝ) : HasDerivAt area (exp (2/25+16/5*t)-1) t := by
  have a := hasDerivAt_id' t
  convert (((((a.const_mul (16/5:ℝ)).const_add (2/25:ℝ)).exp.sub_const
    (exp (2/25))).const_mul (5/16:ℝ)).sub a) using 1 <;> first | rfl | ring

theorem area_mono : MonotoneOn area (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => exp (2/25+16/5*t)-1) (convex_Ici _)
    (fun t _ => (area_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (area_deriv t).hasDerivWithinAt)
  intro t ht
  have : 0 ≤ t := interior_subset ht
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

theorem area_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area t :=
  (show (0:ℝ) = area 0 by simp [area]).le.trans (area_mono (self_mem_Ici) ht ht)

namespace Grid

def unit : ℕ := 10000000000

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem round_up (u : ℕ) {v : ℕ} (h : 0 < v) :
    (u:ℝ) / v ≤ ((unit*u/v+1:ℕ):ℝ) / unit := by
  rw [div_le_div_iff₀ (by exact_mod_cast h) unit_pos, mul_comm _ (unit:ℝ),mul_comm _ (v:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (unit*u) h).le

theorem minus (x y : ℕ) : (x:ℝ) - y ≤ ((x-y:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast Nat.sub_le_iff_le_add.mp (le_refl (x-y))

def polyDen : ℕ := 362880*512^8
def polyNum (i : ℕ) := polyDen+3024*512^4*i^4+i^8-(60480*512^6*i^2+72*512^2*i^6)

theorem poly (i : ℕ) : major (i/512) ≤ (polyNum i:ℝ)/polyDen := by
  apply le_trans _ (div_le_div_of_nonneg_right (minus _ _) (by unfold polyDen;positivity))
  unfold major minor polyDen
  push_cast
  exact le_of_eq (by ring)

def period (i : ℕ) := (100000*i+314159*256)/(314159*512)
def span (i j k : ℕ) := min (100000*512)
  (max (100000*j-314159*512*k) (314160*512*k-100000*i))

theorem away (i j k : ℕ) (x : ℝ) (hx : i/512 ≤ x) (hy : x ≤ j/512) :
    |sin x| ≤ (span i j k:ℝ)/(100000*512) := by
  rw [span,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 100000*512)]
  refine le_min (by norm_num; exact abs_sin_le_one _) ?_
  have e := abs_sin_le_abs (x:=x - k*π)
  rw [sin_sub_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at e
  apply e.trans
  let c := max (100000*j-314159*512*k) (314160*512*k-100000*i)
  have a : (100000:ℝ)*j ≤ (c:ℝ) + 314159*512*k := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (show 100000*j-314159*512*k ≤ c from le_max_left ..)
  have b : (314160:ℝ)*512*k ≤ (c:ℝ) + 100000*i := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (show 314160*512*k-100000*i ≤ c from le_max_right ..)
  change |x - k*π| ≤ (c:ℝ)/(100000*512)
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show π ≤ 314160/100000 by linarith [pi_lt_d6])
      (Nat.cast_nonneg (α:=ℝ) k)]
  · linarith [mul_le_mul_of_nonneg_left (show 314159/100000 ≤ π by linarith [pi_gt_d6])
      (Nat.cast_nonneg (α:=ℝ) k)]

def cap (i j : ℕ) := if j ≤ 1536 then unit * polyNum i / polyDen + 1
  else unit * span i j (period i) / (100000*i) + 1

theorem cap_bound {i j : ℕ} (h : j ≤ i+6) {x : ℝ} (hx : i/512 ≤ x) (hy : x ≤ j/512) :
    |sinc x| ≤ (cap i j:ℝ)/unit := by
  have u : 0 ≤ (i:ℝ)/512 := by positivity
  rw [cap]
  split
  next e =>
    have a : (j:ℝ) ≤ 1536 := by exact_mod_cast e
    have b : x ≤ 3 := by linarith
    exact (sinc_between (u.trans hx) b).2.2.trans ((major_anti u hx b).trans
      ((poly i).trans (round_up _ (by decide))))
  next e =>
    have p : 0 < i := by omega
    have g := away i j (period i) x hx hy
    rw [sinc_of_ne_zero (lt_of_lt_of_le (by positivity : (0:ℝ) < i/512) hx).ne',
      abs_div,abs_of_nonneg (u.trans hx)]
    apply le_trans _ (round_up _ (by positivity))
    apply (div_le_div₀ (by positivity) g (by positivity : (0:ℝ) < i/512) hx).trans_eq
    push_cast
    field_simp

theorem exp_small : exp (2/25) ≤ 10832871/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_lower : 1083287/1000000 ≤ exp (2/25) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_step : exp (1/80) ≤ 10125785/10000000 := by
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

def expNum (j : ℕ) := 10832871 * 27182819^(j/80) * 10125785^(j%80)
def expDen (j : ℕ) := 10000000^(1+j/80+j%80)
def expCeil (j : ℕ) := unit * expNum j / expDen j + 1

theorem exp_grid (j : ℕ) :
    exp (2/25+16/5*grid j) ≤ (expCeil j:ℝ)/unit := by
  have e : 2/25+16/5*grid j = (2/25+(↑(j/80:ℕ):ℝ)*1)+((j%80:ℕ):ℝ)*(1/80) := by
    have b : (80:ℝ)*↑(j/80:ℕ)+↑(j%80:ℕ) = j := by exact_mod_cast Nat.div_add_mod j 80
    unfold grid;linarith
  rw [e,exp_add,exp_add,exp_nat_mul,exp_nat_mul]
  apply le_trans _ (round_up _ (by unfold expDen;positivity))
  calc
    _ ≤ 10832871/10000000 * ((27182819:ℝ)/10000000)^(j/80) *
          ((10125785:ℝ)/10000000)^(j%80) := by
      gcongr
      · exact exp_small
      · linarith [exp_one_lt_d9]
      · exact exp_step
    _ = _ := by
      unfold expNum expDen
      push_cast
      rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,pow_add,pow_add,pow_one]

def areaNum (j : ℕ) := 80*expCeil j-(80*10832870000+j*unit)

theorem area_grid (j : ℕ) : area (grid j) ≤ (areaNum j:ℝ)/(256*unit) := by
  apply le_trans _ (div_le_div_of_nonneg_right (minus _ _) (by unfold unit;positivity))
  have u := exp_grid j
  unfold area
  push_cast
  unfold unit grid at *
  norm_num at *
  linarith [exp_lower]

def row (i : ℕ) := cap (6*i) (6*(i+1))^4 * cap i (i+1)^16 * areaNum (i+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_sum : 400*tally row 2560 ≤ 33*256*256*unit^21 := by decide +kernel

theorem row_bound (i : ℕ) (t : ℝ) (ht : t ∈ Icc (grid i) (grid (i+1))) :
    profile t * area |t| ≤ (row i:ℝ) / (256*(unit:ℝ)^21) := by
  have h := ht.1
  have k := ht.2
  unfold grid at h k
  have v : 0 ≤ t := (by positivity : (0:ℝ) ≤ i/256).trans h
  have a := cap_bound (show 6*(i+1) ≤ 6*i+6 by omega)
    (x:=3*t) (by push_cast;linarith) (by push_cast at k ⊢;linarith)
  have b := cap_bound (show i+1 ≤ i+6 by omega)
    (x:=t/2) (by linarith) (by linarith)
  have c := (area_mono (a:=t) (b:=grid (i+1)) v (v.trans ht.2) ht.2).trans (area_grid _)
  rw [abs_of_nonneg v,profile_abs]
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a 4)
      (pow_le_pow_left₀ (abs_nonneg _) b 16) (by positivity) (by positivity))
      c (area_nn v) (by positivity)).trans_eq
  unfold row
  push_cast
  ring

theorem half_area :
    (∫ t in 0..10, profile t * area |t|) ≤ 33/400 := by
  have h : Continuous (fun t => profile t * area |t|) :=
    profile_cont.mul ((continuous_iff_continuousAt.mpr fun t =>
      (area_deriv t).continuousAt).comp continuous_id.abs)
  have b : (400:ℝ) * tally row 2560 ≤ 33*256*256*(unit:ℝ)^21 := by exact_mod_cast upper_sum
  have z : (∫ t in grid 0..grid 2560, profile t * area |t|) ≤
      ∑ i ∈ Finset.range 2560, (1/256:ℝ)*((row i:ℝ)/(256*(unit:ℝ)^21)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=grid)
      (fun i _ => h.intervalIntegrable _ _)]
    apply Finset.sum_le_sum
    intro i _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (grid_le i)
      (h.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (row_bound i)
    rwa [intervalIntegral.integral_const,smul_eq_mul,grid_diff] at e
  rw [← Finset.mul_sum,← Finset.sum_div,← tally_real,show grid 0=0 by norm_num [grid],
    show grid 2560=10 by norm_num [grid] ] at z
  apply z.trans
  have := unit_pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Grid

theorem area_cont : Continuous area :=
  continuous_iff_continuousAt.mpr fun t => (area_deriv t).continuousAt

theorem rate_integral :
    (∫ t in (-10:ℝ)..10, f t * area |t|) ≤ 1/4 := by
  rw [both_sides (F:=fun t => f t * area |t|) (f_cont.mul (area_cont.comp continuous_id.abs))
    (fun t => by simp only [f_neg,abs_neg])]
  simp only [f_mixed,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Grid.half_area
    (inv_nonneg.mpr mass_pos.le)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by linarith [inv_mass])

end Band
end
end Theory.KitaevStrict
