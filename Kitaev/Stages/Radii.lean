import Kitaev.Stages.History

/-!
# Spatial decay from the accumulated cost

At distance m write m = R q². The selected radius R absorbs the cost
of all previous steps. The variable part in |t| will be integrated
against the actual frequency filter.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u x : Register N} {a b q t D J K U V : ℝ} {m n R B : ℕ}

structure Reachable (u : Register N) (a b J K U V : ℝ) (R B : ℕ) : Prop extends Travel u a b J K U V where
  stop : b ≤ 1/640
  reserve : exposure b J ≤ 47/20000
  small : 8000 ≤ R
  large : R ≤ 2700000
  contains : 100 + B + 975*(a*(29+J)+K) ≤ R

theorem radius_factor (hr : 8000 ≤ R) (hm : R ≤ m) :
    ∃ q : ℝ, 1 ≤ q ∧ (m:ℝ) = R*q^2 := by
  have h : (R:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine ⟨√((m:ℝ)/R),Real.one_le_sqrt.mpr ((one_le_div hp).mpr h),?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem radius_power (hr : 8000 ≤ R) (hm : (m:ℝ) = R*q^2) (D : ℝ) :
    D/q^16 = D*(R:ℝ)^8/(m:ℝ)^8 := by
  have hp : (R:ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  rw [hm,mul_pow,← pow_mul,show 2*8=16 by decide]
  rw [mul_comm D, mul_div_mul_left _ _ (pow_ne_zero 8 hp)]

theorem exp_spatial (hq : 1 ≤ q) :
    exp (-29-16*(q-1)) ≤ 3/10^13/q^16 := by
  have hp : 0 < q := one_pos.trans_le hq
  have e : exp (-29) ≤ 3/10^13 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),
      show (29:ℝ)=↑(29:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 29) (by norm_num))
    norm_num
  rw [exp_sub,show (16:ℝ)=↑(16:ℕ) by norm_num,exp_nat_mul]
  apply div_le_div₀ (by norm_num) e (by positivity)
  exact pow_le_pow_left₀ hp.le (by linarith [add_one_le_exp (q-1)]) _

def timeWeight (q t : ℝ) := exp (2*|t|/q)

theorem Reachable.exponent (p : Reachable u a b J K U V R B) (hq : 1 ≤ q)
    (hm : (m:ℝ) = R*q^2) (hn : (n:ℝ) ≤ (100+B)*q + 1560*a*|t|) :
    (n:ℝ)/(975*(a*q)) + (J+K/a) - (m:ℝ)/(975*(a*q)) ≤
      -29-16*(q-1) + 2*|t|/q := by
  have hp := one_pos.trans_le hq
  have ha := p.pos
  have hh : 100 + (B:ℝ) + 975*a*(29+(J+K/a)) ≤ R := by
    rw [show 975*a*(29+(J+K/a)) = 975*(a*(29+J)+K) by field_simp;ring]
    exact p.contains
  have h : 975*a*(16+(J+K/a)) ≤ (R:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) B]
  have d := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq)
  have hj := add_nonneg p.spent (div_nonneg p.extra ha.le)
  have e : 100 + (B:ℝ) + 975*a*(29+(J+K/a)+16*(q-1)) ≤ (R:ℝ)*q := by
    linarith [mul_nonneg (mul_nonneg ha.le hj) (sub_nonneg.mpr hq)]
  rw [hm]
  field_simp
  rw [show 975*a*(29+(J+K/a)+16*(q-1)) = 975*(a*(29+J+16*(q-1))+K) by field_simp;ring] at e
  linarith [mul_le_mul_of_nonneg_right e hp.le,mul_nonneg ha.le (abs_nonneg t)]

theorem Reachable.spatial (p : Reachable u a b J K U V R B) (hq : 1 ≤ q)
    (hm : (m:ℝ) = R*q^2) (hn : (n:ℝ) ≤ (100+B)*q + 1560*a*|t|) (hx : Off 0 n x)
    (dx : ‖x‖ ≤ 104/100) :
    tail (m-1) (adj u x) ≤ (16/10^13 + 33/10^14*timeWeight q t)/q^16 := by
  have hp := one_pos.trans_le hq
  have hr : (8000:ℝ) ≤ R := by exact_mod_cast p.small
  have hu : (R:ℝ) ≤ 2700000 := by exact_mod_cast p.large
  have hw : (1:ℝ) ≤ m := by
    rw [hm]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq)
  have mp : 1 ≤ m := by exact_mod_cast hw
  have ml : (m:ℝ) ≤ 1800000*(5/4*q)^2 := by
    rw [hm]
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg q),sq_nonneg q]
  apply (p.tail (by linarith) ml mp hx dx).trans
  rw [show 780*(a*(5/4*q))=975*(a*q) by ring]
  have h := exp_le_exp.mpr (p.exponent hq hm hn)
  rw [exp_add] at h
  have v := h.trans (mul_le_mul_of_nonneg_right (exp_spatial hq) (exp_pos _).le)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 104/100))).trans
  unfold loss Choice.lossRate timeWeight
  field_simp
  linarith [p.reserve,exp_pos (2*|t|/q)]

theorem Reachable.edge (p : Reachable u a b J K U V R B) (hm : R ≤ m)
    (hx : Off 0 2 x) (dx : ‖x‖ ≤ 104/100) :
    tail (m-1) (adj u x) ≤ 61/10^12*(R:ℝ)^8/(m:ℝ)^8 := by
  obtain ⟨q,hq,eq⟩ := radius_factor p.small hm
  have hn : (↑(2:ℕ):ℝ) ≤ (100+B)*q + 1560*a*|(0:ℝ)| := by
    norm_num
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (zero_le_one.trans hq)]
  rw [← radius_power p.small eq]
  apply (p.spatial hq eq hn hx dx).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [timeWeight]

end
end Theory.KitaevStrict.JW.Stages
