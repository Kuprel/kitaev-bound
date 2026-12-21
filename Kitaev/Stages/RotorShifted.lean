import Kitaev.Stages.MatchShifted
import Kitaev.Stages.RowsShifted
import Kitaev.Stages.GramShifted

/-! The certified local operator at the shifted endpoint. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem rShifted :
    every (testShifted.agrees 9 tableShifted) 512 = true :=
  agreement widthShifted matchShifted rowsShifted boundShifted

theorem positiveShifted {N : ℕ} [NeZero N] (hu : 9 ≤ N) : 0 ≤ testShifted.op N 0 :=
  positive hu widthShifted (massShifted.trans (by decide)) (by decide) rShifted gShifted

theorem normShifted {N : ℕ} [NeZero N] (hu : 9 ≤ N) : ‖testShifted.op N 0‖ ≤ 23592960000 := by
  simpa only [Nat.cast_ofNat] using
    (local_norm hu widthShifted (massShifted.trans (by decide)) (by decide) rShifted gShifted boundShifted)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
