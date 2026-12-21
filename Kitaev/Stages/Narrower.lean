import Kitaev.Stages.Drive
import Kitaev.Stages.ThreeCosts

/-!
# A shorter time cutoff and a steeper spatial weight
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Burst

variable {l a s t D : ℝ} {m : ℕ}

def narrow (l : ℝ) := 9/20*l

theorem allowed (w : Window a 1 l) : 1/8 ≤ narrow l := by
  unfold narrow
  linarith [w.lo,w.lower]

theorem main (w : Window a 1 l) (u : ℝ) :
    crossCost (narrow l) (reach (a*u)) ≤ (588*a)*rise (a/l) (|u|/400) := by
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have e : 1300 * narrow l = 585*l := by unfold narrow; ring
  have h : 2*(reach (a*u):ℝ)/(585*l) ≤ (a/l)*(2/15+16/3*(|u|/400)) := by
    field_simp
    linarith [w.bound u,mul_nonneg ha.le (abs_nonneg u)]
  have z := slope_chord h (by positivity) w.ratio
  have v : 585*l+1 ≤ 588*l := by linarith [w.lower,w.lo]
  unfold crossCost rise
  rw [e]
  have b : 0 ≤ exp (2*(reach (a*u):ℝ)/(585*l))-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul v z b (by positivity)).trans_eq
  field_simp

theorem late (w : Window a 1 l) (hm : (m:ℝ) ≤ 1800000)
    (ht : 6 ≤ t) {u : ℝ} (hu : |u| ≤ 400*t) :
    fullCost (narrow l) m (reach (a*u)) ≤ 320000*t := by
  have h := reach_hi (a*u)
  rw [abs_mul,abs_of_pos w.pos] at h
  unfold fullCost narrow
  linarith [mul_le_mul_of_nonneg_right w.hi (abs_nonneg u),w.upper]

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {L : Register N →L[ℝ] E}

theorem central (w : Window a 1 l) (p : Probe L D (crossCost (narrow l)))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (t : ℝ) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤
      241000*(a*D)*primitive (a/l) |t| -
        31960*(Rebate.shiftCost a*D)*Rebate.area (a/l) ((a/l)^3) (16/3) |t| := by
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply Rebate.window_le (rise_cont _) (primitive_deriv _) (primitive_zero _)
  intro u
  rw [evolve_scaled]
  apply (block_test (Rotor.Feed.packet_off s) (Rotor.Feed.packet_norm s) (Rotor.Feed.packet_sa s)
      (Rotor.Feed.packet_even s) p (Fine.cross (allowed w)) hN hs _).trans
  let X := rise (a/l) (|u|/400)
  let Y := Rebate.value (a/l) ((a/l)^3) (16/3) (|u|/400)
  have nn : 0 ≤ Y := Rebate.value_nn w.ratio.1 (pow_nonneg w.ratio.1 3) (by norm_num) (by positivity)
  have f : crossCost (narrow l) (reach (a*u)) +
      78*(Rebate.shiftCost a*Y) ≤ 588*(a*X) := by
    simp only [X,Y,narrow]
    linarith only [w.short_offset u]
  have h := mul_nonneg w.slack nn
  have x : 0 ≤ a*X := by linarith only [h,f,cross_nn (allowed w) (reach (a*u))]
  exact (Rebate.compare (S:=241000) (by norm_num) h p.pos x f).trans_eq (by unfold X Y;ring)

theorem outside (w : Window a 1 l) (p : Probe L D (fullCost (narrow l) m))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (hm : (m:ℝ) ≤ 1800000)
    (ht : 6 ≤ |t|) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤ 140000000*D*t^2 := by
  have hd := p.pos
  have b (u : ℝ) (hu : u ∈ Ι 0 (timeScale*t)) :
      ‖L (evolve (a • H N s) u (Rotor.Feed.packet N s))‖ ≤ 5123/5000*D*(320000* |t|) := by
    rw [evolve_scaled]
    exact (block_test (Rotor.Feed.packet_off s) (Rotor.Feed.packet_norm s) (Rotor.Feed.packet_sa s)
      (Rotor.Feed.packet_even s) p (Fine.full (allowed w) _) hN hs _).trans (mul_le_mul_of_nonneg_left
      (late w hm ht (interval_length hu)) (by positivity))
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const b).trans
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos,timeScale,← sq_abs t]
  linarith [show 0 ≤ D* |t|^2 by positivity]


end Burst

end
end Theory.KitaevStrict.JW.Stages
