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

private def one : Row := ⟨⟨604,41100,4508,2017,359,4006,99973510⟩,210,604,2927,400,201⟩
example : accepts first one = true := by decide +kernel
example : accepts first {one with t := 605} = false := by decide +kernel
example : accepts first {one with out.j := 4507} = false := by decide +kernel
example : accepts first {one with out.k := 99973511} = false := by decide +kernel
example : accepts first {one with r := 2926} = false := by decide +kernel
example : accepts first {one with out.l := 2016} = false := by decide +kernel
example : accepts first {one with out.u := 358} = false := by decide +kernel
example : accepts first {one with out.v := 4005} = false := by decide +kernel
example : accepts first {one with c := 196} = false := by decide +kernel
example : accepts first {one with b := 398} = false := by decide +kernel
example : check first one.out [] = false := by decide +kernel
example : accepts first {one with d := 209} = false := by decide +kernel
example : accepts first {one with t := 50001} = false := by decide +kernel

-- Cross-check the compact record against the independently specified first row.
private def input : Input := ⟨604, 41100, 210, 400, 201⟩
example : (expandRow first input).out = one.out := by decide +kernel
example : check first one.out (expandRows first [input]) = true := by decide +kernel
example : check first one.out (expandRows first [{input with ticks := 605}]) = false := by
  decide +kernel
example : check first one.out (expandRows first [{input with reserve := 196}]) = false := by
  decide +kernel
example : check first one.out (expandRows first [input, input]) = false := by decide +kernel
end StageTests

-- An independent spot check at each endpoint. Changing just the last
-- entry of the specified row must invalidate its packed identity.
-- We also check the last coordinate of each 129-row Gram factor.
namespace RotationTests
open Theory.KitaevStrict Theory.KitaevStrict.JW.Stages.Rotor

example : Formula.testBase.agrees 7 Formula.tableBase 0 = true := by decide +kernel
example : Formula.testBase.agrees 7
    (fun k j => Formula.tableBase k j + if j = 127 then 1 else 0) 0 = false := by decide +kernel

example : Pin.cell 129 (Formula.pad Formula.tableBase) Formula.gramBase 128 128 = true := by decide +kernel
example : Pin.cell 129 (fun i j => Formula.pad Formula.tableBase i j +
    if i = 128 ∧ j = 128 then 1 else 0) Formula.gramBase 128 128 = false := by decide +kernel

example : Formula.testShifted.agrees 7 Formula.tableShifted 127 = true := by decide +kernel
example : Formula.testShifted.agrees 7
    (fun k j => Formula.tableShifted k j + if j = 127 then 1 else 0) 127 = false := by decide +kernel

example : Pin.cell 129 (Formula.pad Formula.tableShifted) Formula.gramShifted 128 128 = true := by decide +kernel
example : Pin.cell 129 (fun i j => Formula.pad Formula.tableShifted i j +
    if i = 128 ∧ j = 128 then 1 else 0) Formula.gramShifted 128 128 = false := by decide +kernel

end RotationTests
