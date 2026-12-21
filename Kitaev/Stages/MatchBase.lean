import Kitaev.Stages.ExpandLinear
import Kitaev.Stages.ExpandFixed
import Kitaev.Stages.WordsBase
import Kitaev.Stages.RotorBaseData

/-! Exact comparison with the commutator stencil. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
noncomputable section

theorem matchBase : Refines (expand testBase 0) (fromSeries termsBase) := by
  have edge_result :=
    (Refines.direct (expand (scale 5242880000 (add one fixed)) 0)).add
      ((Refines.direct (expand (scale (-512000) (stencil 3 linear)) 0)).add
        ((Refines.scale (-1000) fixedSecond_ok).add
          (Refines.scale (-2 * (0:ℕ)) linearSecond_ok)))
  have full_result :=
    (edge_result.add (Refines.direct (expand (scale (-15728640) one) 0))).add
      (Refines.direct (expand (balance adjustBase) 0))
  exact full_result.compress termsBase (by decide +kernel)

end

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
