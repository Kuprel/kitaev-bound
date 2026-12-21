import Kitaev.Stages.WordsLoFeed
import Kitaev.Stages.RotorLoFeedData

/-! Collect the transport term before evaluating its matrix. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

theorem matchLoFeed : Refines (expand testLoFeed 0) (fromSeries termsLoFeed) :=
  (Refines.direct (expand testLoFeed 0)).compress termsLoFeed (by decide +kernel)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
