import Kitaev.Stages.RotorShiftedData
import Kitaev.Stages.RowBound

/-! Exact Gram and row sum tests for the right endpoint. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck
open scoped MatrixOrder

private theorem gramShiftedRows0 :
    Pin.Direct.strip 512 tableShifted gramShifted 0 = true := by decide +kernel

private theorem normShiftedRows0 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*0+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows1 :
    Pin.Direct.strip 512 tableShifted gramShifted 1 = true := by decide +kernel

private theorem normShiftedRows1 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*1+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows2 :
    Pin.Direct.strip 512 tableShifted gramShifted 2 = true := by decide +kernel

private theorem normShiftedRows2 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*2+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows3 :
    Pin.Direct.strip 512 tableShifted gramShifted 3 = true := by decide +kernel

private theorem normShiftedRows3 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*3+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows4 :
    Pin.Direct.strip 512 tableShifted gramShifted 4 = true := by decide +kernel

private theorem normShiftedRows4 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*4+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows5 :
    Pin.Direct.strip 512 tableShifted gramShifted 5 = true := by decide +kernel

private theorem normShiftedRows5 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*5+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows6 :
    Pin.Direct.strip 512 tableShifted gramShifted 6 = true := by decide +kernel

private theorem normShiftedRows6 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*6+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows7 :
    Pin.Direct.strip 512 tableShifted gramShifted 7 = true := by decide +kernel

private theorem normShiftedRows7 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*7+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows8 :
    Pin.Direct.strip 512 tableShifted gramShifted 8 = true := by decide +kernel

private theorem normShiftedRows8 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*8+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows9 :
    Pin.Direct.strip 512 tableShifted gramShifted 9 = true := by decide +kernel

private theorem normShiftedRows9 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*9+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows10 :
    Pin.Direct.strip 512 tableShifted gramShifted 10 = true := by decide +kernel

private theorem normShiftedRows10 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*10+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows11 :
    Pin.Direct.strip 512 tableShifted gramShifted 11 = true := by decide +kernel

private theorem normShiftedRows11 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*11+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows12 :
    Pin.Direct.strip 512 tableShifted gramShifted 12 = true := by decide +kernel

private theorem normShiftedRows12 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*12+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows13 :
    Pin.Direct.strip 512 tableShifted gramShifted 13 = true := by decide +kernel

private theorem normShiftedRows13 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*13+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows14 :
    Pin.Direct.strip 512 tableShifted gramShifted 14 = true := by decide +kernel

private theorem normShiftedRows14 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*14+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows15 :
    Pin.Direct.strip 512 tableShifted gramShifted 15 = true := by decide +kernel

private theorem normShiftedRows15 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*15+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows16 :
    Pin.Direct.strip 512 tableShifted gramShifted 16 = true := by decide +kernel

private theorem normShiftedRows16 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*16+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows17 :
    Pin.Direct.strip 512 tableShifted gramShifted 17 = true := by decide +kernel

private theorem normShiftedRows17 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*17+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows18 :
    Pin.Direct.strip 512 tableShifted gramShifted 18 = true := by decide +kernel

private theorem normShiftedRows18 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*18+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows19 :
    Pin.Direct.strip 512 tableShifted gramShifted 19 = true := by decide +kernel

private theorem normShiftedRows19 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*19+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows20 :
    Pin.Direct.strip 512 tableShifted gramShifted 20 = true := by decide +kernel

private theorem normShiftedRows20 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*20+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows21 :
    Pin.Direct.strip 512 tableShifted gramShifted 21 = true := by decide +kernel

private theorem normShiftedRows21 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*21+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows22 :
    Pin.Direct.strip 512 tableShifted gramShifted 22 = true := by decide +kernel

private theorem normShiftedRows22 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*22+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows23 :
    Pin.Direct.strip 512 tableShifted gramShifted 23 = true := by decide +kernel

private theorem normShiftedRows23 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*23+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows24 :
    Pin.Direct.strip 512 tableShifted gramShifted 24 = true := by decide +kernel

private theorem normShiftedRows24 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*24+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows25 :
    Pin.Direct.strip 512 tableShifted gramShifted 25 = true := by decide +kernel

private theorem normShiftedRows25 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*25+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows26 :
    Pin.Direct.strip 512 tableShifted gramShifted 26 = true := by decide +kernel

private theorem normShiftedRows26 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*26+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows27 :
    Pin.Direct.strip 512 tableShifted gramShifted 27 = true := by decide +kernel

private theorem normShiftedRows27 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*27+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows28 :
    Pin.Direct.strip 512 tableShifted gramShifted 28 = true := by decide +kernel

private theorem normShiftedRows28 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*28+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows29 :
    Pin.Direct.strip 512 tableShifted gramShifted 29 = true := by decide +kernel

private theorem normShiftedRows29 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*29+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows30 :
    Pin.Direct.strip 512 tableShifted gramShifted 30 = true := by decide +kernel

private theorem normShiftedRows30 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*30+i)) 16 = true := by
  decide +kernel

private theorem gramShiftedRows31 :
    Pin.Direct.strip 512 tableShifted gramShifted 31 = true := by decide +kernel

private theorem normShiftedRows31 :
    every (fun i => boundedRow 512 23592960000 tableShifted (16*31+i)) 16 = true := by
  decide +kernel

theorem gShifted :
    Pin.Direct.check 512 tableShifted gramShifted = true := by
  apply Pin.Direct.of_strips
  intro j hj
  interval_cases j
  · exact gramShiftedRows0
  · exact gramShiftedRows1
  · exact gramShiftedRows2
  · exact gramShiftedRows3
  · exact gramShiftedRows4
  · exact gramShiftedRows5
  · exact gramShiftedRows6
  · exact gramShiftedRows7
  · exact gramShiftedRows8
  · exact gramShiftedRows9
  · exact gramShiftedRows10
  · exact gramShiftedRows11
  · exact gramShiftedRows12
  · exact gramShiftedRows13
  · exact gramShiftedRows14
  · exact gramShiftedRows15
  · exact gramShiftedRows16
  · exact gramShiftedRows17
  · exact gramShiftedRows18
  · exact gramShiftedRows19
  · exact gramShiftedRows20
  · exact gramShiftedRows21
  · exact gramShiftedRows22
  · exact gramShiftedRows23
  · exact gramShiftedRows24
  · exact gramShiftedRows25
  · exact gramShiftedRows26
  · exact gramShiftedRows27
  · exact gramShiftedRows28
  · exact gramShiftedRows29
  · exact gramShiftedRows30
  · exact gramShiftedRows31

theorem boundShifted : every (boundedRow 512 23592960000 tableShifted) 512 = true := by
  have h (k : ℕ) (hk : k < 32) :
      every (fun i => boundedRow 512 23592960000 tableShifted (16*k+i)) 16 = true := by
    interval_cases k
    · exact normShiftedRows0
    · exact normShiftedRows1
    · exact normShiftedRows2
    · exact normShiftedRows3
    · exact normShiftedRows4
    · exact normShiftedRows5
    · exact normShiftedRows6
    · exact normShiftedRows7
    · exact normShiftedRows8
    · exact normShiftedRows9
    · exact normShiftedRows10
    · exact normShiftedRows11
    · exact normShiftedRows12
    · exact normShiftedRows13
    · exact normShiftedRows14
    · exact normShiftedRows15
    · exact normShiftedRows16
    · exact normShiftedRows17
    · exact normShiftedRows18
    · exact normShiftedRows19
    · exact normShiftedRows20
    · exact normShiftedRows21
    · exact normShiftedRows22
    · exact normShiftedRows23
    · exact normShiftedRows24
    · exact normShiftedRows25
    · exact normShiftedRows26
    · exact normShiftedRows27
    · exact normShiftedRows28
    · exact normShiftedRows29
    · exact normShiftedRows30
    · exact normShiftedRows31
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
