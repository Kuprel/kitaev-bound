import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.RotorHiFeedData

/-! Signed terms of a bound for the transport term. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
def termsHiFeed : Series :=
  by_elab return quoteSeries (expand testHiFeed 0)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
