import Kitaev.Stages.Envelope

/-!
# Cost of the localized squares

On the central time interval the required exponential moment is bounded
by the two moments already certified by quadrature. On its complement
use only the norm and the polynomial decay of the filter.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

def shortCenter := Ioc (-6:ℝ) 6

theorem shortCenter_ms : MeasurableSet shortCenter := measurableSet_Ioc

def shortPiece := shortCenter.indicator (fun t => f t * Faster.area |t|)

theorem shortPiece_integrable : Integrable shortPiece volume :=
  integrable_indicator_iff shortCenter_ms |>.mpr
    ((f_cont.mul (Faster.area_cont.comp continuous_id.abs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

def polyPiece := shortCenter.indicator (fun t => f t * Pulse.simple |t|)

def squareMajor (L : Tier) (t : ℝ) :=
  L.m*L.δ^2 * (3/2*f t + 467/100*shortPiece t + 9/2*polyPiece t) + (L.m*(103/200)^2*6500^2)*shortCenterᶜ.indicator f t

theorem polyPiece_integrable : Integrable polyPiece volume :=
  integrable_indicator_iff shortCenter_ms |>.mpr
    ((f_cont.mul (Pulse.simple_cont.comp continuous_id.abs)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem combined_integrable :
    Integrable (fun t => 3/2*f t + 467/100*shortPiece t + 9/2*polyPiece t) volume :=
  ((f_int.const_mul _).add (shortPiece_integrable.const_mul _)).add (polyPiece_integrable.const_mul _)

theorem squareMajor_integrable (L : Tier) : Integrable (squareMajor L) volume :=
  (combined_integrable.const_mul _).add ((f_int.indicator shortCenter_ms.compl).const_mul _)

theorem squareMajor_total (L : Tier) (cert : Burst.Bounds) : (∫ t, squareMajor L t) ≤ L.χ*(171/400) := by
  have ip : (∫ t, shortPiece t) ≤ 643/1000 := by
    rw [shortPiece,integral_indicator shortCenter_ms,shortCenter,
      ← intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6)]
    exact cert.exp_cost
  have iq : (∫ t, polyPiece t) ≤ 13/100 := by
    rw [polyPiece,integral_indicator shortCenter_ms,shortCenter,
      ← intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6)]
    exact Burst.first_int
  have it : (∫ t, shortCenterᶜ.indicator f t) ≤ 27/10/6^19 := by
    rw [integral_indicator shortCenter_ms.compl]
    exact sharp_outer (by norm_num)
  have m : Integrable (fun t => 3/2*f t + 467/100*shortPiece t) volume :=
    (f_int.const_mul _).add (shortPiece_integrable.const_mul _)
  unfold squareMajor
  rw [integral_add (combined_integrable.const_mul _) ((f_int.indicator shortCenter_ms.compl).const_mul _),
    integral_const_mul,integral_const_mul,
    integral_add m
      (polyPiece_integrable.const_mul _),
    integral_add (f_int.const_mul _) (shortPiece_integrable.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,f_total]
  have hp : 0 ≤ L.m := by linarith [L.valid]
  apply le_trans _ L.price
  have hh : 3/2 + 467/100*(∫ t, shortPiece t) + 9/2*(∫ t, polyPiece t) ≤ 51/10 := by
    linarith only [ip,iq]
  have hk : (103/200)^2*6500^2*(∫ t, shortCenterᶜ.indicator f t) ≤ 5/10^8 := by
    linarith only [it]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ L.m*L.δ^2 by positivity),
    mul_le_mul_of_nonneg_left hk hp]

theorem squareMajor_shortCenter (L : Tier) (t : ℝ) (ht : t ∈ shortCenter) :
    f t * (L.m*(L.δ*exp (8/3*|t|))^2) ≤ squareMajor L t := by
  have h : exp (8/3*|t|)^2 ≤ 3/2 + 467/100*Faster.area |t| + 9/2*Pulse.simple |t| := by
    rw [sq,← exp_add,show 8/3*|t|+8/3*|t|=16/3*|t| by ring]
    have a := Faster.exp_lower
    have b : 1 ≤ exp (16/3*|t|) := one_le_exp_iff.mpr (by positivity)
    rw [Faster.area,Pulse.simple,exp_add]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),b,sq_nonneg (900*|t|-211)]
  unfold squareMajor shortPiece polyPiece
  rw [indicator_of_mem ht,indicator_of_mem ht,indicator_of_notMem (notMem_compl_iff.mpr ht)]
  have p := f_nn t
  have hp : 0 ≤ L.m := by linarith [L.valid]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ f t*L.m*L.δ^2 by positivity)]

theorem squareMajor_outside (L : Tier) {d : ℝ} (dd : 0 ≤ d) (hi : d ≤ 6500) (t : ℝ) (ht : t ∉ shortCenter) :
    f t * (L.m*(103/200)^2)*d^2 ≤ squareMajor L t := by
  unfold squareMajor shortPiece polyPiece
  rw [indicator_of_notMem ht,indicator_of_notMem ht,indicator_of_mem (mem_compl ht)]
  have p := f_nn t
  have hp : 0 ≤ L.m := by linarith [L.valid]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dd hi 2) (mul_nonneg p hp),
    show 0 ≤ f t*L.m*L.δ^2 by positivity]

variable {L : Tier}
variable {N : ℕ} [NeZero N] {u x : Register N} {a b J K U V d : ℝ} {R B : ℕ}

theorem Focus.localized_square (p : Focus L u a b J K U V d R B) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    (hx : Off 0 (B+2) x) (sx : IsSelfAdjoint x) (nx : ‖x‖ ≤ 103/100) (px : 0 ≤ x) (t : ℝ) :
    Approx L (R-65) (f t • adj u (evolve (scaled N a b) (timeScale*t) (x*x))) (squareMajor L t/d^2) := by
  have dp : 0 < d := by linarith [p.lo_d]
  have h := scaled_sa (show 2 < N by omega) a b
  have s := adj_sa u (evolve_sa sx (scaled N a b) (timeScale*t))
  have e : evolve (scaled N a b) (timeScale*t) (x*x) =
      evolve (scaled N a b) (timeScale*t) x * evolve (scaled N a b) (timeScale*t) x :=
    adj_mul (adj_star_mem (wave_unit h _)) _ _
  rw [e,adj_mul p.unit]
  by_cases ht : t ∈ shortCenter
  · apply ((Approx.square L s (p.factor cert hn hx nx px t)).scale (f_nn t)).mono
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (squareMajor_shortCenter L t ht)
    apply le_of_eq
    field_simp
  have w : tail (R-65) (adj u (evolve (scaled N a b) (timeScale*t) x)) ≤ 103/200 := by
    have k := tail_norm (R-65) (adj u (evolve (scaled N a b) (timeScale*t) (centered x (103/100))))
    rw [centered_motion p.unit h,adj_norm p.unit,evolve_norm h] at k
    linarith only [k,centered_norm px nx]
  apply ((Approx.square L s w).scale (f_nn t)).mono
  rw [le_div_iff₀ (by positivity)]
  exact squareMajor_outside L dp.le p.hi_d t ht

end
end Theory.KitaevStrict.JW.Stages
