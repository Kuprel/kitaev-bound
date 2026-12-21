import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.Collect
import Kitaev.Stages.Stencil

/-! The two commutators of the linear density, collected one overlap at a time. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
noncomputable section

private def linearFirst0 : Series :=
  by_elab return quoteSeries (expand (stencil 3 linear) 0)

private theorem linearFirst0_ok :
    Refines (expand (stencil 3 linear) 0) (fromSeries linearFirst0) :=
  (Refines.direct (expand (stencil 3 linear) 0)).compress linearFirst0 (by decide +kernel)

private def linearFirst1 : Series :=
  by_elab return quoteSeries (expand (stencil 3 linear) 1)

private theorem linearFirst1_ok :
    Refines (expand (stencil 3 linear) 1) (fromSeries linearFirst1) :=
  (Refines.direct (expand (stencil 3 linear) 1)).compress linearFirst1 (by decide +kernel)

private def linearFirst2 : Series :=
  by_elab return quoteSeries (expand (stencil 3 linear) 2)

private theorem linearFirst2_ok :
    Refines (expand (stencil 3 linear) 2) (fromSeries linearFirst2) :=
  (Refines.direct (expand (stencil 3 linear) 2)).compress linearFirst2 (by decide +kernel)

private def linearFirst3 : Series :=
  by_elab return quoteSeries (expand (stencil 3 linear) 3)

private theorem linearFirst3_ok :
    Refines (expand (stencil 3 linear) 3) (fromSeries linearFirst3) :=
  (Refines.direct (expand (stencil 3 linear) 3)).compress linearFirst3 (by decide +kernel)

private def linearSecond0 : Series :=
  by_elab return quoteSeries (expand (bracket (move 3 (stencil 3 linear)) (move 0 generator)) 0)

private theorem linearSecond0_ok :
    Refines (expand (bracket (move 3 (stencil 3 linear)) (move 0 generator)) 0)
      (fromSeries linearSecond0) := by
  have a := linearFirst3_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond0 (by decide +kernel)

private def linearSecond1 : Series :=
  by_elab return quoteSeries (expand (bracket (move 2 (stencil 3 linear)) (move 0 generator)) 0)

private theorem linearSecond1_ok :
    Refines (expand (bracket (move 2 (stencil 3 linear)) (move 0 generator)) 0)
      (fromSeries linearSecond1) := by
  have a := linearFirst2_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond1 (by decide +kernel)

private def linearSecond2 : Series :=
  by_elab return quoteSeries (expand (bracket (move 1 (stencil 3 linear)) (move 0 generator)) 0)

private theorem linearSecond2_ok :
    Refines (expand (bracket (move 1 (stencil 3 linear)) (move 0 generator)) 0)
      (fromSeries linearSecond2) := by
  have a := linearFirst1_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond2 (by decide +kernel)

private def linearSecond3 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 0 generator)) 0)

private theorem linearSecond3_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 0 generator)) 0)
      (fromSeries linearSecond3) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond3 (by decide +kernel)

private def linearSecond4 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 1 generator)) 0)

private theorem linearSecond4_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 1 generator)) 0)
      (fromSeries linearSecond4) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 1)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond4 (by decide +kernel)

private def linearSecond5 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 2 generator)) 0)

private theorem linearSecond5_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 2 generator)) 0)
      (fromSeries linearSecond5) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 2)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond5 (by decide +kernel)

private def linearSecond6 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 3 generator)) 0)

private theorem linearSecond6_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 3 generator)) 0)
      (fromSeries linearSecond6) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 3)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond6 (by decide +kernel)

private def linearSecond7 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 4 generator)) 0)

private theorem linearSecond7_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 4 generator)) 0)
      (fromSeries linearSecond7) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 4)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond7 (by decide +kernel)

private def linearSecond8 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 linear)) (move 5 generator)) 0)

private theorem linearSecond8_ok :
    Refines (expand (bracket (move 0 (stencil 3 linear)) (move 5 generator)) 0)
      (fromSeries linearSecond8) := by
  have a := linearFirst0_ok
  have b := Refines.direct (expand generator 5)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress linearSecond8 (by decide +kernel)

def linearSecond : Series :=
  by_elab return quoteSeries (expand (stencil 6 (stencil 3 linear)) 0)

theorem linearSecond_ok :
    Refines (expand (stencil 6 (stencil 3 linear)) 0) (fromSeries linearSecond) :=
  ((((((((((Refines.direct (expand (scale 0 one) 0)).add
    linearSecond0_ok).add
    linearSecond1_ok).add
    linearSecond2_ok).add
    linearSecond3_ok).add
    linearSecond4_ok).add
    linearSecond5_ok).add
    linearSecond6_ok).add
    linearSecond7_ok).add
    linearSecond8_ok).compress linearSecond (by decide +kernel)

end

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
