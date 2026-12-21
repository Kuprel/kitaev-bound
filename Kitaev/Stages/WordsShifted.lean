import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.RotorShiftedData

/-! Signed bit permutations for the shifted matrix. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder
def termsShifted : Series :=
  by_elab return quoteSeries (expand testShifted 0)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
