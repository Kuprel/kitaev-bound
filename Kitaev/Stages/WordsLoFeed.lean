import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.RotorLoFeedData

/-! Signed terms of a bound for the transport term. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
def termsLoFeed : Series :=
  by_elab return quoteSeries (expand testLoFeed 0)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
