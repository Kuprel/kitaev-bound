import Kitaev.Stages.Rational

/-!
# Upper and lower bounds on each cell

Use the trigonometric polynomial near the origin. From 5/2 on, the bound
on the product with the tenth power of time gives a simpler upper sum.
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

def precision : ℕ := 10^24
def scaleD : ℕ := 4000*sampleD

theorem scale_real : (scaleD:ℝ) = 4000*sampleD := by rw [scaleD,Nat.cast_mul,Nat.cast_ofNat]
theorem precision_pos : 0 < (precision:ℝ) := by unfold precision;positivity
theorem scale_pos : 0 < (scaleD:ℝ) := by rw [scale_real];have := sampleD_pos;positivity

def lower (i : ℕ) :=
  precision * (minorN (i+1)^10 * floorSignal i)^2 / (minorD^10*scaleD)^2

def upper (i : ℕ) :=
  if i < 1280 then
    precision * (majorN i^10 * ceilSignal i)^2 / (majorD^10*scaleD)^2 + 1
  else
    precision * (271*512^10)^2 / (50*i^10)^2 + 1

theorem rounded_down (u : ℕ) {v : ℕ} (h : 0 < (v:ℝ)) :
    ((precision*u/v:ℕ):ℝ) / precision ≤ (u:ℝ)/v := by
  rw [div_le_div_iff₀ precision_pos h,mul_comm _ (precision:ℝ)]
  exact_mod_cast Nat.div_mul_le_self (precision*u) v

theorem rounded_up (u : ℕ) {v : ℕ} (h : 0 < (v:ℝ)) :
    (u:ℝ) / v ≤ ((precision*u/v+1:ℕ):ℝ) / precision := by
  rw [div_le_div_iff₀ h precision_pos,mul_comm _ (precision:ℝ),mul_comm _ (v:ℝ)]
  have a : 0 < v := by exact_mod_cast h
  exact_mod_cast (Nat.lt_mul_div_succ (precision*u) a).le

theorem cell_nn {i : ℕ} {t : ℝ} (ht : t ∈ Icc (mesh i) (mesh (i+1))) :
    0 ≤ t := le_trans (by unfold mesh;positivity) ht.1

theorem small_cell {i : ℕ} (hi : i < 1280) :
    mesh (i+1)/4 ≤ 3 := by
  have a : (i:ℝ) < 1280 := by exact_mod_cast hi
  unfold mesh;push_cast;linarith

theorem lower_le {i : ℕ} {t : ℝ} (hi : i < 1280)
    (ht : t ∈ Icc (mesh i) (mesh (i+1))) :
    (lower i:ℝ)/precision ≤ shape t := by
  have h : 0 ≤ t/4 := by have := cell_nn ht;positivity
  have k : t/4 ≤ mesh (i+1)/4 := by gcongr;exact ht.2
  have l := small_cell hi
  have a : (minorN (i+1):ℝ)/minorD ≤ |sinc (t/4)| := by
    rw [minor_eq _ hi]
    exact (minor_anti h k l).trans ((sinc_between h (k.trans l)).2.1.trans (le_abs_self _))
  have b := (signal_bounds hi ht).1
  have z := scale_pos
  unfold lower
  apply le_trans (rounded_down _ (by push_cast;unfold minorD;positivity))
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    ← div_pow,← div_mul_div_comm,← div_pow,scale_real,shape,amplitude,← sq_abs (sinc _ ^ 10 * _),
    abs_mul,abs_pow]
  gcongr

theorem upper_le {i : ℕ} {t : ℝ} (ht : t ∈ Icc (mesh i) (mesh (i+1))) :
    shape t ≤ (upper i:ℝ)/precision := by
  unfold upper
  split_ifs with hi
  · have h : 0 ≤ mesh i/4 := by unfold mesh;positivity
    have k : mesh i/4 ≤ t/4 := by gcongr;exact ht.1
    have l : t/4 ≤ 3 := (div_le_div_of_nonneg_right ht.2 (by norm_num)).trans (small_cell hi)
    have a : |sinc (t/4)| ≤ (majorN i:ℝ)/majorD := by
      rw [major_eq _ hi.le]
      exact (sinc_between (h.trans k) l).2.2.trans (major_anti h k l)
    have b := (signal_bounds hi ht).2
    have z := scale_pos
    apply le_trans _ (rounded_up _ (by push_cast;unfold majorD minorD;positivity))
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      ← div_pow,← div_mul_div_comm,← div_pow,scale_real,shape,amplitude,← sq_abs (sinc _ ^ 10 * _),
      abs_mul,abs_pow]
    gcongr
  · have u : 0 < i := by omega
    have v : 0 < mesh i := by unfold mesh;positivity
    have a : |amplitude t| ≤ (271/50)/(mesh i)^10 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ v.le (ht.1.trans (le_abs_self _)) 10) (abs_nonneg _)).trans (amp_decay t)
    apply le_trans _ (rounded_up _ (by positivity))
    rw [shape,← sq_abs (amplitude t)]
    apply (pow_le_pow_left₀ (abs_nonneg _) a 2).trans_eq
    unfold mesh
    push_cast
    field_simp
    norm_num

end Pulse

end
end Theory.KitaevStrict.JW.Stages
