import Kitaev.Stages.Direct
import Kitaev.Stages.AngleData
import Kitaev.Stages.WordsBase
import Kitaev.Stages.RotorBaseData
import Kitaev.Stages.WordsShifted
import Kitaev.Stages.RotorShiftedData
import Kitaev.Stages.WordsLoFeed
import Kitaev.Stages.RotorLoFeedData
import Kitaev.Stages.WordsHiFeed
import Kitaev.Stages.RotorHiFeedData
import Kitaev.Stages.Schedule
import Kitaev.Upper.PinData
import Kitaev.Seven
open Theory.KitaevPacking Theory.KitaevCheck Theory.KitaevSeven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
-- A single entry in the forward representation no longer matches the reverse.
private def corruptA : Rows := { witness with
  fwd := fun i => if i = 127 then witness.fwd i + radix^127 else witness.fwd i }
example : testA 6 corruptA = false := by decide +kernel
-- A different coupling gives a different charge.
example : testData 6 45701 hi = false := by decide +kernel
-- Replace the Gram factor by the zero matrix, leaving A, B and the charge unchanged.
private def emptyRow : ℕ := bias * ((radix^128-1)/(radix-1))
example : every (fun j => value emptyRow j == 0) 128 = true := by decide +kernel
private def noGram : Endpoint := { hi with gram := ⟨fun _ => emptyRow, fun _ => emptyRow⟩ }
example : testGram 6 witness noGram = false := by decide +kernel

-- A change to the seven-bond table must fail even with the old Gram factor.
open Theory.KitaevStrict.Pin in
example : Theory.KitaevStrict.Pin.check 128 (fun i j => credit i j - if i = 127 ∧ j = 127 then 1 else 0)
    creditGram = false := by decide +kernel

-- The first stage is valid. Moving one tick, dropping one unit of budget,
-- overstating the retained coefficient or shrinking the radius must fail.
namespace StageTests
open Theory.KitaevStrict.JW.Stages.Cert

private def one : Row := ⟨⟨604,41100,4086,1833,323,3606,99974917⟩,210,604,2869,400,196⟩
example : accepts first one = true := by decide +kernel
example : accepts first {one with t := 605} = false := by decide +kernel
example : accepts first {one with out.j := 4085} = false := by decide +kernel
example : accepts first {one with out.k := 99974918} = false := by decide +kernel
example : accepts first {one with r := 2868} = false := by decide +kernel
example : accepts first {one with out.l := 1832} = false := by decide +kernel
example : accepts first {one with out.u := 322} = false := by decide +kernel
example : accepts first {one with out.v := 3605} = false := by decide +kernel
example : accepts first {one with c := 195} = false := by decide +kernel
example : accepts first {one with b := 398} = false := by decide +kernel
example : check first one.out [] = false := by decide +kernel
example : accepts first {one with d := 209} = false := by decide +kernel
example : accepts first {one with t := 1001} = false := by decide +kernel

-- Cross-check the compact record against the independently specified first row.
private def input : Input := ⟨604, 41100, 210, 400, 196⟩
example : (expandRow first input).out = one.out := by decide +kernel
example : check first one.out (expandRows first [input]) = true := by decide +kernel
example : check first one.out (expandRows first [{input with ticks := 605}]) = false := by
  decide +kernel
example : check first one.out (expandRows first [{input with reserve := 195}]) = false := by
  decide +kernel
example : check first one.out (expandRows first [input, input]) = false := by decide +kernel
end StageTests

-- Each local matrix must have the certified row and Gram entry.
-- Perturbing a single coefficient must fail each test.
namespace RotationTests
open Theory.KitaevStrict Theory.KitaevStrict.JW.Stages.Rotor.Formula
open Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words

example : validRow termsBase tableBase 0 = true := by decide +kernel
example : validRow termsBase
    (fun k j => tableBase k j + if j = 511 then 1 else 0) 0 = false := by decide +kernel
example : Pin.Direct.cell 512 tableBase gramBase 511 511 = true := by decide +kernel
example : Pin.Direct.cell 512 (fun i j => tableBase i j +
    if i = 511 ∧ j = 511 then 1 else 0) gramBase 511 511 = false := by decide +kernel

example : validRow termsShifted tableShifted 511 = true := by decide +kernel
example : validRow termsShifted
    (fun k j => tableShifted k j + if j = 511 then 1 else 0) 511 = false := by decide +kernel
example : Pin.Direct.cell 512 tableShifted gramShifted 511 511 = true := by decide +kernel
example : Pin.Direct.cell 512 (fun i j => tableShifted i j +
    if i = 511 ∧ j = 511 then 1 else 0) gramShifted 511 511 = false := by decide +kernel

example : validRow termsLoFeed tableLoFeed 0 = true := by decide +kernel
example : validRow termsLoFeed
    (fun k j => tableLoFeed k j + if j = 511 then 1 else 0) 0 = false := by decide +kernel
example : Pin.Direct.cell 512 tableLoFeed gramLoFeed 511 511 = true := by decide +kernel
example : Pin.Direct.cell 512 (fun i j => tableLoFeed i j +
    if i = 511 ∧ j = 511 then 1 else 0) gramLoFeed 511 511 = false := by decide +kernel

example : validRow termsHiFeed tableHiFeed 511 = true := by decide +kernel
example : validRow termsHiFeed
    (fun k j => tableHiFeed k j + if j = 511 then 1 else 0) 511 = false := by decide +kernel
example : Pin.Direct.cell 512 tableHiFeed gramHiFeed 511 511 = true := by decide +kernel
example : Pin.Direct.cell 512 (fun i j => tableHiFeed i j +
    if i = 511 ∧ j = 511 then 1 else 0) gramHiFeed 511 511 = false := by decide +kernel

example : squareAngle.agrees 6 angleTable.entry 63 = true := by decide +kernel
example : squareAngle.agrees 6
    (fun k j => angleTable.entry k j + if j = 63 then 1 else 0) 63 = false := by decide +kernel

end RotationTests
