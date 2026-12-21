import Kitaev.Stages.Carrier
import Kitaev.Stages.Charges
import Kitaev.Upper.WindowBounds

/-!
# The spectral weight for varying scales

Only this namespace switches to the squared trigonometric filter.
The fixed-scale argument continues to use the mixed sinc filter.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

scoped instance pulseWeight : SpectralWeight where
  val := Pulse.weight
  nn := Pulse.weight_nn
  even := Pulse.weight_even
  cont := Pulse.weight_cont
  int := Pulse.weight_int
  total := Pulse.weight_total
  band := Pulse.weight_band
  bound := Pulse.weight_moment

theorem pulse_decay (t : ℝ) : f t * |t|^20 ≤ 50 := Pulse.weight_decay t

theorem pulse_outer {a : ℝ} (ha : 0 < a) :
    (∫ t in (Ioc (-a) a)ᶜ, f t) ≤ 6/a^19 := by
  have h := outer (Y:=f) (b:=50) ha (by decide : 0 < 19) f_int (fun t _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    exact pulse_decay t)
  apply (le_abs_self _).trans (h.trans _)
  push_cast
  field_simp
  norm_num

theorem pulse_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t b : ℝ} {x : E} (ht0 : 0 < |t|) (h : ‖x‖ ≤ b*t^2) :
    ‖f t • x‖ * |t|^(17+1:ℕ) ≤ 50*b := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
  have : 0 ≤ b*t^2 := (norm_nonneg _).trans h
  have ht := abs_pos.mp ht0
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left this (sq_pos_of_ne_zero ht)
  calc
    _ ≤ f t * (b*t^2) * |t|^(17+1:ℕ) := by have := f_nn t; gcongr
    _ = f t * |t|^20 * b := by rw [← sq_abs t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pulse_decay t) hb

end
end Theory.KitaevStrict.JW.Stages
