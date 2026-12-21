import Kitaev.Stages.Grouping
import Kitaev.Stages.Convex

/-!
# Propagation measured at a later scale

For the weight at scale l the characteristic length is 800 l q.
The scale a of the current stage can be smaller than l. The parameter
d rescales the physical-time window when its endpoint exceeds 9.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {q l a d t : ℝ} {m : ℕ}

structure Scale (a : ℝ) : Prop where
  lo : 411/1000 ≤ a
  hi : a ≤ 10

theorem Scale.pos (ha : Scale a) : 0 < a := by linarith [ha.lo]

def width (l q : ℝ) := 3/5*l*q

structure Window (a q l : ℝ) : Prop extends Scale a where
  unit : 1 ≤ q
  lower : a ≤ l
  upper : l ≤ 10

namespace Window

variable (w : Window a q l)
include w

theorem allowed : 1/8 ≤ width l q := by
  unfold width
  have h := w.pos.trans_le w.lower
  linarith [w.lower,w.lo,le_mul_of_one_le_right h.le w.unit]

theorem ratio : a/l ∈ Icc 0 1 :=
  ⟨div_nonneg w.pos.le (w.pos.le.trans w.lower),
    (div_le_one (w.pos.trans_le w.lower)).mpr w.lower⟩

theorem bound (u : ℝ) : (reach (a*u):ℝ) ≤ a*(39+39/10*|u|) := by
  have h := reach_hi (a*u)
  rw [abs_mul,abs_of_pos w.pos] at h
  linarith [w.lo]

theorem main (hd : 1 ≤ d) (hq : d ≤ q) (u : ℝ) :
    crossCost (width l q) (reach (a*u)) ≤ (783*a*d)*rise (a/l) (|u|/(400*d)) := by
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have v := one_pos.trans_le hd
  have p := v.trans_le hq
  have e : 1300 * width l q = 780*l*q := by unfold width;ring
  have h : 2*(reach (a*u):ℝ)/(780*l*q) ≤
      (a*d/(l*q))*(1/10+4*(|u|/(400*d))) := by
    field_simp
    linarith [w.bound u,le_mul_of_one_le_right ha.le hd]
  have k : a*d/(l*q) ≤ a/l := by
    field_simp
    exact hq
  have z := slope_chord h (by positivity) (by positivity) k w.ratio.2
  have m : 780*l*q+1 ≤ 783*l*q := by
    linarith [le_mul_of_one_le_right hl.le w.unit,w.lower,w.lo]
  unfold crossCost rise
  rw [e]
  have b : 0 ≤ exp (2*(reach (a*u):ℝ)/(780*l*q))-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul m z b (by positivity)).trans_eq
  field_simp

theorem late (hm : (m:ℝ) ≤ 1800000*q^2)
    (ht : 9*q ≤ t) {u : ℝ} (hu : |u| ≤ 400*t) :
    fullCost (width l q) m (reach (a*u)) ≤ 220000*q*t := by
  have hq := w.unit
  have hp : 0 ≤ t := by linarith
  have h := reach_hi (a*u)
  rw [abs_mul,abs_of_pos w.pos] at h
  unfold fullCost width
  linarith [mul_le_mul_of_nonneg_right w.hi (abs_nonneg u),
    mul_le_mul_of_nonneg_right w.upper (by linarith : 0 ≤ q),
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ q),mul_le_mul_of_nonneg_right hq hp]

end Window

end
end Theory.KitaevStrict.JW.Stages
