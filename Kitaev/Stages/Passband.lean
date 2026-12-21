import Kitaev.Stages.Harmonics

/-!
The frequency support follows by twice multiplying by the cosine series.
Each product shifts the edge by at most 15/2.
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

def Narrow (g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, r ≤ |w| → (∫ t, cos (w*t) * g t) = 0

def core (t : ℝ) := sinc (t/4)^20

theorem core_int : Integrable core volume := by
  have h := (integrable_comp_mul_left_iff (fun t => sinc t^20)
    (by norm_num : (1/4:ℝ) ≠ 0)).2 (sinc_int 20 (by decide))
  change Integrable (fun t : ℝ => sinc (t/4)^20) volume
  simpa only [show ∀ t : ℝ, 1/4*t=t/4 by intro t;ring] using h

theorem core_band : Narrow core 5 := by
  intro w hw
  have z := Measure.integral_comp_mul_left (fun t => cos (4*w*t)*sinc t^20) (1/4:ℝ)
  simp_rw [show ∀ t : ℝ, 4*w*(1/4*t)=w*t by intro t; ring,
    show ∀ t : ℝ, 1/4*t=t/4 by intro t; ring] at z
  unfold core
  rw [z,band 20 (by decide) _ (by rw [abs_mul];norm_num;linarith),smul_zero]

theorem signal_int {g : ℝ → ℝ} (h : Integrable g volume) :
    Integrable (fun t => signal t * g t) volume :=
  h.bdd_mul (c := 1) (by unfold signal cosSum;fun_prop) (ae_of_all _ signal_bound)

theorem signal_band {g : ℝ → ℝ} {r : ℝ} (h : Integrable g volume) (hn : Narrow g r) :
    Narrow (fun t => signal t*g t) (r+15/2) := by
  intro w hw
  have hi (v : ℝ) : Integrable (fun t => cos (v*t)*g t) volume :=
    h.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  have hh (i : ℕ) : Integrable (fun t => cos (w*t)*(tone i*cos (i*(t/2))*g t)) volume := by
    have b : Integrable (fun t => cos (i*(t/2))*g t) volume :=
      h.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
    simp only [mul_assoc]
    exact (b.const_mul _).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  have hk (i : ℕ) (bi : i ∈ range 16) :
      (∫ t, cos (w*t)*(tone i*cos (i*(t/2))*g t)) = 0 := by
    have a : (i:ℝ) ≤ 15 := by exact_mod_cast (show i ≤ 15 by have := mem_range.mp bi;omega)
    have m (t : ℝ) : cos (w*t)*(tone i*cos (i*(t/2))*g t) =
        (tone i/2)*((cos ((w+i/2)*t)*g t)+(cos ((w-i/2)*t)*g t)) := by
      rw [add_mul w,sub_mul w,cos_add,cos_sub,show (i:ℝ)/2*t=i*(t/2) by ring]
      ring
    simp_rw [m]
    have l : r ≤ |w+i/2| := by
      rcases le_abs.mp hw with hw|hw
      · exact le_abs.mpr (Or.inl (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
      · exact le_abs.mpr (Or.inr (by linarith))
    have u : r ≤ |w-i/2| := by
      rcases le_abs.mp hw with hw|hw
      · exact le_abs.mpr (Or.inl (by linarith))
      · exact le_abs.mpr (Or.inr (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
    rw [integral_const_mul,integral_add (hi _) (hi _),hn _ l,hn _ u,zero_add,mul_zero]
  have e (t : ℝ) : cos (w*t)*(signal t*g t) =
      (∑ i ∈ range 16,cos (w*t)*(tone i*cos (i*(t/2))*g t))/10^10 := by
    rw [signal,cosSum,← mul_sum,← sum_mul]
    ring
  simp_rw [e]
  rw [integral_div,integral_finsetSum _ (fun i _ => hh i),sum_eq_zero hk,zero_div]

theorem shape_eq (t : ℝ) : shape t = signal t * (signal t * core t) := by
  unfold shape amplitude core
  ring

theorem shape_int : Integrable shape volume := by
  rw [funext shape_eq]
  exact signal_int (signal_int core_int)

theorem shape_support : Narrow shape 20 := by
  rw [funext shape_eq,show (20:ℝ) = (5+15/2)+15/2 by norm_num]
  exact signal_band (signal_int core_int) (signal_band core_int core_band)

end Pulse

end
end Theory.KitaevStrict.JW.Stages
