import Kitaev.Stages.Radii

/-!
# Localization at an intermediate radius

Use the symmetric estimate to discard long times. On the truncated
flow we have separate estimates for the two ends of the support.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u x : Register N} {a b J K U V D : ℝ} {m n : ℕ}

theorem end_estimate {q : ℝ} (z : Register N) (hq : 1/8 ≤ q) (hm : 1 ≤ m)
    (hd : 0 ≤ D) {S : ℝ} (ht : 3/4 ≤ (m:ℝ)/(1300*q))
    (h : (n:ℝ)/(1300*q) + S/2 ≤ (m:ℝ)/(1300*q))
    (hx : Side.Has q (12*m) z (D*(expWeight hq).w n*exp (S/2))
      (D*(expWeight hq).w n*exp (2*S))) :
    tail (m-1) z ≤ 201/100*D*exp ((n:ℝ)/(1300*q) + S/2 - (m:ℝ)/(1300*q)) := by
  have hp : 0 < q := by linarith
  have c := hx.shifted (m-1) (by omega) 0
  rw [Shift.t0] at c
  apply c.trans
  have e : Side.edge q (m-1) 0 = exp (-(m:ℝ)/(1300*q)) := by
    unfold Side.edge
    rw [Nat.cast_sub hm]
    push_cast;congr 1;ring
  have f : Side.fence q (12*m) ≤ exp (-12*(m:ℝ)/(1300*q)) := by
    unfold Side.fence Side.edge
    rw [exp_le_exp]
    push_cast
    gcongr
    linarith
  have g : exp (-6) ≤ 1/200 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),show (6:ℝ)=↑(6:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6) (by norm_num))
    norm_num
  have k : exp (2*S)*Side.fence q (12*m) ≤ 1/200*(exp (S/2)*exp (-(m:ℝ)/(1300*q))) := by
    apply (mul_le_mul_of_nonneg_left f (exp_pos _).le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right g (by positivity))
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
    have p : 0 ≤ (n:ℝ)/(1300*q) := by positivity
    rw [mul_div_assoc,neg_div]
    linarith
  simp only [Side.barrier,Side.spread,neg_zero,e,expWeight,exp_sub,exp_add,
    neg_div,exp_neg] at k ⊢
  have z' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ D*exp (n/(1300*q)))
  simp only [div_eq_mul_inv] at z' ⊢
  linarith only [z']

theorem Travel.quick (p : Travel u a b J K U V) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    (hm : 2000 ≤ m) (ma : 480*a ≤ m) (hu : m ≤ 900000) (hx : Off 0 n x) (dx : ‖x‖ ≤ D) :
    JW.tail (m-1) (adj u x) ≤ 25/10^6*D*exposure b J +
      201/100*D*exp ((n:ℝ)/(585*a) + (979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2 - (m:ℝ)/(585*a)) := by
  have w : Window a 1 a := ⟨p.toScale,le_rfl,le_rfl,p.hi⟩
  let W := expWeight (Burst.allowed w)
  have hd := (norm_nonneg _).trans dx
  have hp := p.pos
  have u' : 3/4 ≤ (m:ℝ)/(585*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ma]
  by_cases H : (n:ℝ)/(585*a) + (979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2 ≤ (m:ℝ)/(585*a)
  · rw [show 585*a=1300*Burst.narrow a by unfold Burst.narrow;ring] at u' H ⊢
    have h : D*W.w n*exp (979/1000*J+(87/100*K)/a+U/a^3+V/a^15) ≤ D*W.w (2*m) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hd
      simp only [W,expWeight,← exp_add,exp_le_exp]
      have v := (Burst.allowed w)
      have z : 0 ≤ (n:ℝ)/(1300*Burst.narrow a) := by unfold Burst.narrow;positivity
      push_cast
      rw [mul_div_assoc 2]
      linarith
    have lim : (↑(2*m:ℕ):ℝ) ≤ 1800000*(1:ℝ)^2 := by
      norm_num
      exact_mod_cast (by omega : 2*m ≤ 1800000)
    obtain ⟨z,_,_,hz,he⟩ := p.estimates (.short cert) w rfl lim dx (Weight.of_off W hx dx) h
      (by omega : 12*(12*m) ≤ N) (Side.Has.of_off (Burst.allowed w) hx dx (12*m))
    exact (sub_le_iff_le_add.mp (tail_compare (m-1) _ z)).trans (add_le_add he
      (end_estimate z (Burst.allowed w) (by omega) hd u' H hz))
  have v := (one_le_exp_iff.mpr (sub_nonneg.mpr (le_of_not_ge H)))
  have h := p.start
  have nn : 0 ≤ exposure b J := by have := p.spent;unfold exposure;positivity
  apply (tail_norm ..).trans
  rw [adj_norm p.unit]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact dx.trans ((le_mul_of_one_le_left hd (by norm_num : (1:ℝ) ≤ 201/100)).trans
    (le_mul_of_one_le_right (by positivity) v))

end
end Theory.KitaevStrict.JW.Stages
