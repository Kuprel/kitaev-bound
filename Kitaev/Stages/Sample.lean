import Kitaev.Stages.Harmonics

/-!
# Sampling the trigonometric polynomial

Evaluate the polynomial at a rational approximation to the cosine.
The lower bound for sinc controls the error at the largest sample.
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

theorem power_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (i : ℕ) :
    |x^i-y^i| ≤ i*|x-y| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,show x^i*x-y^i*y = (x^i-y^i)*x+y^i*(x-y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy))

theorem poly_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |poly x-poly y| ≤ 1290 * |x-y| := by
  have h : (∑ i ∈ range 16, (coeff i).natAbs*i) ≤ 1290*10^10 := by decide +kernel
  rw [poly,poly,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10^10),
    div_le_iff₀ (by norm_num),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ i ∈ range 16, (↑((coeff i).natAbs*i):ℝ)*|x-y|)
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_sub,abs_mul,Nat.cast_mul,← Int.cast_natCast (coeff i).natAbs,
      Int.natCast_natAbs,Int.cast_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_diff hx hy i) (abs_nonneg _)
  rw [← sum_mul,← Nat.cast_sum]
  apply le_trans _ (show 1290*10^10*|x-y|=1290*|x-y| *10^10 by ring).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)

def mesh (i : ℕ) := (i:ℝ)/512
def node (x : ℝ) := 1-2*(x*minor x)^2

theorem node_close {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5/8) :
    |node x| ≤ 1 ∧ |cos (2*x) - node x| ≤ 1/7500000 := by
  obtain ⟨hn,hl,hg⟩ := sinc_between hx (by linarith)
  have hm : minor x ≤ 1 := hl.trans ((le_abs_self _).trans (abs_sinc_le_one _))
  have hs : sinc x ≤ 1 := (le_abs_self _).trans (abs_sinc_le_one _)
  have k : sinc x - minor x ≤ x^8/362880 := by
    have z := (le_abs_self _).trans hg
    rw [major] at z
    linarith
  have p : 0 ≤ x*minor x := mul_nonneg hx hn
  have q : x*minor x ≤ 1 := mul_le_one₀ (by linarith) hn hm
  constructor
  · rw [node,abs_le]
    constructor <;> linarith [sq_nonneg (x*minor x),pow_le_one₀ p q (n:=2)]
  have a : cos (2*x) - node x = -(2*x^2*((sinc x-minor x)*(sinc x+minor x))) := by
    rw [node,cos_two_mul',← sinc_mul]
    have u := sin_sq_add_cos_sq x
    rw [← sinc_mul] at u
    linarith
  rw [a,abs_neg,abs_of_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hl) (by linarith)))]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul k (by linarith : sinc x+minor x ≤ 2) (by linarith) (by positivity))
    (by positivity : 0 ≤ 2*x^2)).trans
  linarith [pow_le_pow_left₀ hx hu 10]

theorem sample_error {i : ℕ} (hi : i ≤ 1280) :
    |signal (mesh i) - poly (node (mesh i/4))| ≤ 1/5000 := by
  have hu : mesh i/4 ≤ 5/8 := by
    have z : (i:ℝ) ≤ 1280 := by exact_mod_cast hi
    unfold mesh; linarith
  obtain ⟨a,b⟩ := node_close (by unfold mesh;positivity) hu
  rw [signal_eq,show mesh i/2=2*(mesh i/4) by ring]
  exact (poly_diff (abs_cos_le_one _) a).trans (by linarith)

end Pulse

end
end Theory.KitaevStrict.JW.Stages
