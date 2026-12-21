import Kitaev.Stages.GroupBound
import Kitaev.Stages.Discount

/-!
# The cost of an entire time window

For |t| above 9 the change of variable d = |t|/9 retains the gain
from integrating the exponential envelope.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {q l a d s t D : ℝ} {m : ℕ}

omit [NeZero N] in
theorem evolve_scaled (a t : ℝ) (H x : Register N) :
    evolve (a • H) t x = evolve H (a*t) x := by
  rw [evolve,evolve,wave,wave,smul_comm Complex.I a,smul_smul,mul_comm t]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {L : Register N →L[ℝ] E}

theorem window_bound (w : Window a q l) (p : Probe L D (crossCost (width l q)))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (hd : 1 ≤ d) (hq : d ≤ q) (t : ℝ) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤
      321000*(a*D)*d^2*primitive (a/l) (|t|/d) := by
  have h := p.pos
  have hp := one_pos.trans_le hd
  let C := 5123/5000*D*(783*a*d)
  have b (u : ℝ) : ‖L (evolve (a • H N s) u (Rotor.Feed.packet N s))‖ ≤
      C * rise (a/l) (|u|/(400*d)) := by
    rw [evolve_scaled]
    apply (block_test (Rotor.Feed.packet_off s) (Rotor.Feed.packet_norm s) (Rotor.Feed.packet_sa s)
      (Rotor.Feed.packet_even s) p (Fine.cross w.allowed) hN hs _).trans
    unfold C
    rw [mul_assoc (5123/5000*D)]
    exact mul_le_mul_of_nonneg_left (w.main hd hq u) (by positivity)
  have c : Continuous (fun u => rise (a/l) (u/(400*d))) :=
    (rise_cont _).comp (continuous_id.div_const _)
  have v (u : ℝ) : HasDerivAt (fun x => (400*d)*primitive (a/l) (x/(400*d)))
      (rise (a/l) (u/(400*d))) u := by
    have e := (hasDerivAt_id' u).div_const (400*d)
    convert ((primitive_deriv (a/l) (u/(400*d))).comp u e).const_mul (400*d) using 1 <;>
      first | rfl | field_simp
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (norm_symmetric (continuous_const.mul c) b _).trans
  change (∫ u in 0..|timeScale*t|, C*rise (a/l) (u/(400*d))) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => v u) (c.intervalIntegrable _ _),abs_mul,abs_of_pos timeScale_pos,
    timeScale,show (400:ℝ)* |t|/(400*d) = |t|/d by field_simp,zero_div,
    primitive_zero,mul_zero,sub_zero]
  have z := primitive_nn w.ratio (div_nonneg (abs_nonneg t) hp.le)
  have ha := w.pos
  unfold C
  linarith [show 0 ≤ a*D*d^2*primitive (a/l) (|t|/d) by positivity]

theorem central (w : Window a q l) (p : Probe L D (crossCost (width l q)))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (t : ℝ) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤
      321000*(a*D)*primitive (a/l) |t| -
        31960*(Rebate.shiftCost a*D)*Rebate.area (a/l) (a/l) 4 |t| := by
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply Rebate.window_le (rise_cont _) (primitive_deriv _) (primitive_zero _)
  intro u
  rw [evolve_scaled]
  apply (block_test (Rotor.Feed.packet_off s) (Rotor.Feed.packet_norm s) (Rotor.Feed.packet_sa s)
      (Rotor.Feed.packet_even s) p (Fine.cross w.allowed) hN hs _).trans
  let X := rise (a/l) (|u|/400)
  let Y := Rebate.value (a/l) (a/l) 4 (|u|/400)
  have nn : 0 ≤ Y := Rebate.value_nn w.ratio.1 w.ratio.1 (by norm_num) (by positivity)
  have f : crossCost (width l q) (reach (a*u)) +
      78*(Rebate.shiftCost a*Y) ≤ 783*(a*X) := by
    simp only [X,Y]
    linarith only [w.long_offset u]
  have h := mul_nonneg w.slack nn
  have x : 0 ≤ a*X := by linarith only [h,f,cross_nn w.allowed (reach (a*u))]
  exact (Rebate.compare (S:=321000) (by norm_num) h p.pos x f).trans_eq (by unfold X Y;ring)

theorem distant (w : Window a q l) (p : Probe L D (crossCost (width l q)))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (ht : 9 ≤ |t|) (g : |t| ≤ 9*q) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤ 558*10^16*(a*D)*t^2 := by
  have hd := p.pos
  have ha := w.pos
  apply (window_bound w p hN hs (by linarith : 1 ≤ |t|/9) (by linarith) t).trans
  have v : 0 < |t| := by linarith
  rw [show |t|/(|t|/9) = 9 by field_simp,div_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_left (primitive_cap w.ratio) (by positivity)).trans
  linarith [show 0 ≤ a*D*t^2 by positivity]

theorem outside (w : Window a q l) (p : Probe L D (fullCost (width l q) m))
    (hN : 18 < N) (hs : s ∈ Icc 0 (1/620)) (hm : (m:ℝ) ≤ 1800000*q^2)
    (ht : 9*q ≤ |t|) :
    ‖L (window (a • H N s) (Rotor.Feed.packet N s) t)‖ ≤ 96000000*q*D*t^2 := by
  have hd := p.pos
  have hp : 0 < q := one_pos.trans_le w.unit
  have b (u : ℝ) (hu : u ∈ Ι 0 (timeScale*t)) :
      ‖L (evolve (a • H N s) u (Rotor.Feed.packet N s))‖ ≤ 5123/5000*D*(220000*q* |t|) := by
    rw [evolve_scaled]
    exact (block_test (Rotor.Feed.packet_off s) (Rotor.Feed.packet_norm s) (Rotor.Feed.packet_sa s)
      (Rotor.Feed.packet_even s) p (Fine.full w.allowed _) hN hs _).trans (mul_le_mul_of_nonneg_left
      (w.late hm ht (interval_length hu)) (by positivity))
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const b).trans
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos,timeScale,← sq_abs t]
  linarith [show 0 ≤ q*D* |t|^2 by positivity]


end
end Theory.KitaevStrict.JW.Stages
