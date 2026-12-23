import Kitaev.SpinBase
import Kitaev.SpinTen

/-! Optional ten-site proof on part of the eleven-site interval. -/

set_option autoImplicit false
namespace Theory.KitaevSpin
open KitaevSpinTen KitaevLimit

theorem ten : DensityBound 0.4584 0.4586 :=
  small (x := 0.4584) (y := 0.4586) (by decide) (by decide)
    KitaevSpinTen.witness_ok KitaevSpinTen.lo_data KitaevSpinTen.lo_gram
    KitaevSpinTen.hi_data KitaevSpinTen.hi_gram
    (by norm_num) (by norm_num) (by norm_num)

/-- The least zero of the energy density lies above 0.4586. -/
theorem ten_first_zero :
    ∃ p : ℝ, p > 0.4586 ∧ IsLeast {α : ℝ | α ∈ Set.Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p :=
  (start.join ten).least

end Theory.KitaevSpin

#print axioms Theory.KitaevSpin.ten_first_zero
#check Theory.KitaevSpin.ten_first_zero
