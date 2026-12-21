import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.Collect
import Kitaev.Stages.Stencil

/-! The two commutators of the fixed density, collected one overlap at a time. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
noncomputable section

private def fixedFirst0 : Series :=
  by_elab return quoteSeries (expand (stencil 3 fixed) 0)

private theorem fixedFirst0_ok :
    Refines (expand (stencil 3 fixed) 0) (fromSeries fixedFirst0) :=
  (Refines.direct (expand (stencil 3 fixed) 0)).compress fixedFirst0 (by decide +kernel)

private def fixedFirst1 : Series :=
  by_elab return quoteSeries (expand (stencil 3 fixed) 1)

private theorem fixedFirst1_ok :
    Refines (expand (stencil 3 fixed) 1) (fromSeries fixedFirst1) :=
  (Refines.direct (expand (stencil 3 fixed) 1)).compress fixedFirst1 (by decide +kernel)

private def fixedFirst2 : Series :=
  by_elab return quoteSeries (expand (stencil 3 fixed) 2)

private theorem fixedFirst2_ok :
    Refines (expand (stencil 3 fixed) 2) (fromSeries fixedFirst2) :=
  (Refines.direct (expand (stencil 3 fixed) 2)).compress fixedFirst2 (by decide +kernel)

private def fixedFirst3 : Series :=
  by_elab return quoteSeries (expand (stencil 3 fixed) 3)

private theorem fixedFirst3_ok :
    Refines (expand (stencil 3 fixed) 3) (fromSeries fixedFirst3) :=
  (Refines.direct (expand (stencil 3 fixed) 3)).compress fixedFirst3 (by decide +kernel)

private def fixedSecond0 : Series :=
  by_elab return quoteSeries (expand (bracket (move 3 (stencil 3 fixed)) (move 0 generator)) 0)

private theorem fixedSecond0_ok :
    Refines (expand (bracket (move 3 (stencil 3 fixed)) (move 0 generator)) 0)
      (fromSeries fixedSecond0) := by
  have a := fixedFirst3_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond0 (by decide +kernel)

private def fixedSecond1 : Series :=
  by_elab return quoteSeries (expand (bracket (move 2 (stencil 3 fixed)) (move 0 generator)) 0)

private theorem fixedSecond1_ok :
    Refines (expand (bracket (move 2 (stencil 3 fixed)) (move 0 generator)) 0)
      (fromSeries fixedSecond1) := by
  have a := fixedFirst2_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond1 (by decide +kernel)

private def fixedSecond2 : Series :=
  by_elab return quoteSeries (expand (bracket (move 1 (stencil 3 fixed)) (move 0 generator)) 0)

private theorem fixedSecond2_ok :
    Refines (expand (bracket (move 1 (stencil 3 fixed)) (move 0 generator)) 0)
      (fromSeries fixedSecond2) := by
  have a := fixedFirst1_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond2 (by decide +kernel)

private def fixedSecond3 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 0 generator)) 0)

private theorem fixedSecond3_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 0 generator)) 0)
      (fromSeries fixedSecond3) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 0)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond3 (by decide +kernel)

private def fixedSecond4 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 1 generator)) 0)

private theorem fixedSecond4_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 1 generator)) 0)
      (fromSeries fixedSecond4) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 1)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond4 (by decide +kernel)

private def fixedSecond5 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 2 generator)) 0)

private theorem fixedSecond5_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 2 generator)) 0)
      (fromSeries fixedSecond5) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 2)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond5 (by decide +kernel)

private def fixedSecond6 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 3 generator)) 0)

private theorem fixedSecond6_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 3 generator)) 0)
      (fromSeries fixedSecond6) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 3)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond6 (by decide +kernel)

private def fixedSecond7 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 4 generator)) 0)

private theorem fixedSecond7_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 4 generator)) 0)
      (fromSeries fixedSecond7) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 4)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond7 (by decide +kernel)

private def fixedSecond8 : Series :=
  by_elab return quoteSeries (expand (bracket (move 0 (stencil 3 fixed)) (move 5 generator)) 0)

private theorem fixedSecond8_ok :
    Refines (expand (bracket (move 0 (stencil 3 fixed)) (move 5 generator)) 0)
      (fromSeries fixedSecond8) := by
  have a := fixedFirst0_ok
  have b := Refines.direct (expand generator 5)
  exact ((a.mul b).add (Refines.scale (-1) (b.mul a))).compress fixedSecond8 (by decide +kernel)

def fixedSecond : Series :=
  by_elab return quoteSeries (expand (stencil 6 (stencil 3 fixed)) 0)

theorem fixedSecond_ok :
    Refines (expand (stencil 6 (stencil 3 fixed)) 0) (fromSeries fixedSecond) :=
  ((((((((((Refines.direct (expand (scale 0 one) 0)).add
    fixedSecond0_ok).add
    fixedSecond1_ok).add
    fixedSecond2_ok).add
    fixedSecond3_ok).add
    fixedSecond4_ok).add
    fixedSecond5_ok).add
    fixedSecond6_ok).add
    fixedSecond7_ok).add
    fixedSecond8_ok).compress fixedSecond (by decide +kernel)

end

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
