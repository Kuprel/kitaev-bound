import Kitaev.Stages.DensityBounds

/-!
# Spatial support of the rotated density

In the second commutator the individual terms still fit within eight
sites of the corresponding translate of the original density.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

variable {v : ℝ}

theorem move_source (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock)
    (L : Register N →ₗ[ℝ] Register N)
    (e : ∀ (i : ℤ) (y : Register N), (shift N).t i (L y) = L ((shift N).t i y))
    (u : ∀ y : Register N, Within 0 3 y → Off 0 8 (L y)) :
    Off 0 (B.half+8) (L (source N B v)) := by
  let r := B.half+8
  let M := (insideSpace N r).mkQL.toLinearMap.comp
    (L.comp (autoL ((shift N).t (-(B.half:ℤ)))).toLinearMap)
  have h (y : Register N) (hy : Within 0 3 y) (_ : ‖y‖ ≤ 103/100)
      (i : ℕ) (hi : i < size B) : ‖M ((shift N).t i y)‖ ≤ 0 := by
    change tail r (L ((shift N).t _ ((shift N).t i y))) ≤ _
    rw [Shift.add,← e]
    have a : rd N (-(B.half:ℤ)+i)+8 ≤ r := by
      unfold size at hi
      have := rd_abs N (-(B.half:ℤ)+i)
      unfold r
      omega
    simpa only [sub_self,norm_zero] using tail_le
      (x:=(shift N).t (-(B.half:ℤ)+i) (L y)) (interior ((u y hy).shift _) a)
  have a := Midpoint.narrow_estimate (v:=v) (size_min B) hv le_rfl h
  rw [mul_zero,norm_le_zero_iff] at a
  exact (Submodule.Quotient.mk_eq_zero (insideSpace N r)).mp a

theorem once_off (hN : 12 ≤ N) (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    Off 0 (B.half+8) (D (source N B v)) := by
  apply move_source hv B (DL N) D_shift
  intro y hy
  exact (D_here (a:=0) (n:=3) (x:=y) (by decide) (by norm_num;exact hy)
    (by omega)).off (by omega) (by omega)

theorem twice_off (hN : 12 ≤ N) (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    Off 0 (B.half+8) (D (D (source N B v))) := by
  apply move_source hv B ((DL N).comp (DL N))
  · intro i y
    change (shift N).t i (D (D y)) = D (D _)
    rw [D_shift,D_shift]
  intro y hy
  have one := D_here (a:=0) (n:=3) (x:=y) (by decide)
    (by norm_num;exact hy) (by omega : 6 ≤ N)
  exact (D_here (n:=3+6) (by decide) one (by omega)).off (by omega) (by omega)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
