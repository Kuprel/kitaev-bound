import Kitaev.Stages.MatchLoFeed
import Kitaev.Stages.RowsLoFeed
import Kitaev.Stages.GramLoFeed

/-! The certified local operator at the local transport bound. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem rLoFeed :
    every (testLoFeed.agrees 9 tableLoFeed) 512 = true :=
  agreement widthLoFeed matchLoFeed rowsLoFeed boundLoFeed

theorem positiveLoFeed {N : ℕ} [NeZero N] (hu : 9 ≤ N) : 0 ≤ testLoFeed.op N 0 :=
  positive hu widthLoFeed massLoFeed (by decide) rLoFeed gLoFeed

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
