import Kitaev.Stages.MatchBase
import Kitaev.Stages.RowsBase
import Kitaev.Stages.GramBase

/-! The certified local operator at the base endpoint. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem rBase :
    every (testBase.agrees 9 tableBase) 512 = true :=
  agreement widthBase matchBase rowsBase boundBase

theorem positiveBase {N : ℕ} [NeZero N] (hu : 9 ≤ N) : 0 ≤ testBase.op N 0 :=
  positive hu widthBase (massBase.trans (by decide)) (by decide) rBase gBase

theorem normBase {N : ℕ} [NeZero N] (hu : 9 ≤ N) : ‖testBase.op N 0‖ ≤ 23592960000 := by
  simpa only [Nat.cast_ofNat] using
    (local_norm hu widthBase (massBase.trans (by decide)) (by decide) rBase gBase boundBase)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
