import Kitaev.Stages.WordsHiFeed
import Kitaev.Stages.RotorHiFeedData

/-! Collect the transport term before evaluating its matrix. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

theorem matchHiFeed : Refines (expand testHiFeed 0) (fromSeries termsHiFeed) :=
  (Refines.direct (expand testHiFeed 0)).compress termsHiFeed (by decide +kernel)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
