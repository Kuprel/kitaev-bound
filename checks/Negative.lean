import Kitaev.Seven
open Theory.KitaevPacking Theory.KitaevCheck Theory.KitaevSeven
set_option maxRecDepth 65536
set_option maxHeartbeats 0
-- A single entry in the forward representation no longer matches the reverse.
private def corruptA : Rows := { witness with
  fwd := fun i => if i = 127 then witness.fwd i + (1 <<< (127*112)) else witness.fwd i }
example : testA 6 corruptA = false := by decide +kernel
-- A different coupling gives a different charge.
example : testData 6 45701 hi = false := by decide +kernel
-- Replace the Gram factor by the zero matrix, leaving A, B and the charge unchanged.
private def emptyRow : ℕ := bias * ((radix^128-1)/(radix-1))
example : every (fun j => value emptyRow j == 0) 128 = true := by decide +kernel
private def noGram : Endpoint := { hi with gram := ⟨fun _ => emptyRow, fun _ => emptyRow⟩ }
example : testGram 6 witness noGram = false := by decide +kernel
