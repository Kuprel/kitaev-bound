import Kitaev.Upper.CutRate

/-!
# Integrating the crossing bound in physical time

On the central interval we use the exact primitive of the exponential.
Beyond that interval, convexity controls the endpoint of each retained
window. For discarded windows only the full commutator estimate is needed.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW
open Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {q t : ℝ} {m : ℕ}

theorem chord {x y b : ℝ} (hx : x ≤ b*y) (hp : 0 ≤ b) (hu : b ≤ 1) :
    exp x - 1 ≤ b*(exp y - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ (0:ℝ)) hp
    (sub_nonneg.mpr hu) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,smul_eq_mul,smul_eq_mul,exp_zero] at h
  linarith [exp_le_exp.mpr hx]

def envelope (u : ℝ) := exp (2/25+16/5*(u/400))-1

theorem cross_cost_main (hq : 1 ≤ q) (u : ℝ) :
    crossCost q (front u) ≤ 1301 * envelope |u| := by
  have p : 0 < q := one_pos.trans_le hq
  have h : 2*(front u:ℝ)/(1300*q) ≤ (1/q)*(2/25+16/5*(|u|/400)) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith [front_hi u]
  unfold crossCost envelope
  have z := chord h (by positivity) ((div_le_one p).mpr hq)
  have a : 0 ≤ exp (2*(front u:ℝ)/(1300*q))-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul (by linarith : 1300*q+1 ≤ 1301*q) z a (by positivity)).trans_eq
  field_simp

theorem exp_ceiling : exp (802/25) ≤ 90000000000000 := by
  rw [show (802/25:ℝ)=2/25+↑(32:ℕ)*1 by norm_num,exp_add,exp_nat_mul]
  apply (mul_le_mul Grid.exp_small
    (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 32) (by positivity) (by norm_num)).trans
  norm_num

theorem cross_cost_far (hq : 1 ≤ q) (ht : 10 ≤ t) (htq : t ≤ 10*q)
    {u : ℝ} (hu : |u| ≤ 400*t) :
    crossCost q (front u) ≤ 1301 * (t/10) * 90000000000000 := by
  have p : 0 < q := one_pos.trans_le hq
  have a : 0 ≤ t := by linarith
  have h : 2*(front u:ℝ)/(1300*q) ≤ (t/(10*q))*(802/25) := by
    field_simp
    linarith [front_hi u]
  have z := chord h (by positivity) ((div_le_one (by positivity)).mpr htq)
  unfold crossCost
  have b : 0 ≤ exp (2*(front u:ℝ)/(1300*q))-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul (by linarith : 1300*q+1 ≤ 1301*q) z b (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith [exp_ceiling] : exp (802/25)-1 ≤ 90000000000000)
    (by positivity : 0 ≤ t/(10*q))) (by positivity : 0 ≤ 1301*q)).trans_eq
  field_simp

theorem full_cost_far (hq : 1 ≤ q) (hm : (m:ℝ) = 140000*q^2)
    (ht : 10*q ≤ t) {u : ℝ} (hu : |u| ≤ 400*t) :
    fullCost q m (front u) ≤ 18000*q*t := by
  rw [fullCost,hm]
  have hp : 0 ≤ t := by linarith
  nlinarith [front_hi u,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ q),
    mul_le_mul_of_nonneg_right hq hp,one_le_pow₀ hq (n:=2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_symmetric {F : ℝ → E} {g : ℝ → ℝ} (cg : Continuous g)
    (b : ∀ u, ‖F u‖ ≤ g |u|) (a : ℝ) :
    ‖∫ u in 0..a, F u‖ ≤ ∫ u in 0..|a|, g u := by
  have h (G : ℝ → E) (k : ∀ u, ‖G u‖ ≤ g |u|) :
      ‖∫ u in 0..|a|, G u‖ ≤ ∫ u in 0..|a|, g u := by
    apply intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg a)
      (ae_of_all _ (fun u hu => ?_)) (cg.intervalIntegrable _ _)
    simpa only [abs_of_pos hu.1] using k u
  rcases le_total 0 a with p|p
  · simpa only [abs_of_nonneg p] using h F b
  have z := h (fun u => F (-u)) (fun u => by simpa only [abs_neg] using b (-u))
  rw [intervalIntegral.integral_comp_neg,neg_zero,abs_of_nonpos p,neg_neg,
    intervalIntegral.integral_symm,norm_neg] at z
  rwa [abs_of_nonpos p]

variable {N : ℕ} [NeZero N] [CompleteSpace E] {s D : ℝ} {L : Register N →L[ℝ] E}

theorem window_main (hq : 1 ≤ q) (p : Probe L D (crossCost q))
    (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (t : ℝ) :
    ‖L (window (H N s) (residual N) t)‖ ≤ 1044000*D*area |t| := by
  have hd := p.pos
  have b (u : ℝ) : ‖L (evolve (H N s) u (residual N))‖ ≤
      (2004/1000*D*1301)*envelope |u| := by
    apply (p.physical hN hs u).trans
    rw [mul_assoc (2004/1000*D)]
    exact mul_le_mul_of_nonneg_left (cross_cost_main hq u) (by positivity)
  have c : Continuous envelope := by unfold envelope;fun_prop
  have a (u : ℝ) : HasDerivAt (fun x => 400*area (x/400)) (envelope u) u := by
    have v := (hasDerivAt_id' u).div_const (400:ℝ)
    convert ((area_deriv (u/400)).comp u v).const_mul (400:ℝ) using 1 <;>
      first | rfl | unfold envelope; ring
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (norm_symmetric (continuous_const.mul c) b _).trans
  change (∫ u in 0..|timeScale*t|, (2004/1000*D*1301)*envelope u) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => a u) (c.intervalIntegrable _ _),abs_mul,abs_of_pos timeScale_pos,
    timeScale,show (400:ℝ)* |t|/400 = |t| by ring,zero_div,
    show area 0=0 by simp [area] ]
  linarith [mul_nonneg hd (area_nn (abs_nonneg t))]

theorem window_far (hq : 1 ≤ q) (p : Probe L D (crossCost q))
    (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (ht : 10 ≤ |t|) (g : |t| ≤ 10*q) :
    ‖L (window (H N s) (residual N) t)‖ ≤ 10^19*D*t^2 := by
  have hd := p.pos
  have b (u : ℝ) (hu : u ∈ Ι 0 (timeScale*t)) :
      ‖L (evolve (H N s) u (residual N))‖ ≤
      2004/1000*D*(1301*(|t|/10)*90000000000000) :=
    (p.physical hN hs u).trans (mul_le_mul_of_nonneg_left
      (cross_cost_far hq ht g (interval_length hu)) (by positivity))
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const b).trans
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos,timeScale,← sq_abs t]
  linarith [show 0 ≤ D* |t|^2 by positivity]

theorem window_late (hq : 1 ≤ q) (p : Probe L D (fullCost q m))
    (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : (m:ℝ) = 140000*q^2)
    (ht : 10*q ≤ |t|) :
    ‖L (window (H N s) (residual N) t)‖ ≤ 15000000*q*D*t^2 := by
  have hd := p.pos
  have hp : 0 < q := one_pos.trans_le hq
  have b (u : ℝ) (hu : u ∈ Ι 0 (timeScale*t)) :
      ‖L (evolve (H N s) u (residual N))‖ ≤ 2004/1000*D*(18000*q* |t|) :=
    (p.physical hN hs u).trans (mul_le_mul_of_nonneg_left
      (full_cost_far hq hm ht (interval_length hu)) (by positivity))
  rw [window,← L.intervalIntegral_comp_comm (evol_int ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const b).trans
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos,timeScale,← sq_abs t]
  linarith [show 0 ≤ q*D* |t|^2 by positivity]

end
end Theory.KitaevStrict.JW
