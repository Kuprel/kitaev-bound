import Kitaev.Stages.MatchHiFeed
import Kitaev.Stages.RowsHiFeed
import Kitaev.Stages.GramHiFeed

/-! The certified local operator at the local transport bound. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem rHiFeed :
    every (testHiFeed.agrees 9 tableHiFeed) 512 = true :=
  agreement widthHiFeed matchHiFeed rowsHiFeed boundHiFeed

theorem positiveHiFeed {N : ℕ} [NeZero N] (hu : 9 ≤ N) : 0 ≤ testHiFeed.op N 0 :=
  positive hu widthHiFeed massHiFeed (by decide) rHiFeed gHiFeed

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
