import Kitaev.Stages.RotorHiFeedData
import Kitaev.Stages.RowBound

/-! Exact Gram and row sum tests for the transport term. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck
open scoped MatrixOrder

private theorem gramHiFeedRows0 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 0 = true := by decide +kernel

private theorem normHiFeedRows0 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*0+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows1 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 1 = true := by decide +kernel

private theorem normHiFeedRows1 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*1+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows2 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 2 = true := by decide +kernel

private theorem normHiFeedRows2 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*2+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows3 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 3 = true := by decide +kernel

private theorem normHiFeedRows3 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*3+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows4 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 4 = true := by decide +kernel

private theorem normHiFeedRows4 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*4+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows5 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 5 = true := by decide +kernel

private theorem normHiFeedRows5 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*5+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows6 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 6 = true := by decide +kernel

private theorem normHiFeedRows6 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*6+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows7 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 7 = true := by decide +kernel

private theorem normHiFeedRows7 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*7+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows8 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 8 = true := by decide +kernel

private theorem normHiFeedRows8 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*8+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows9 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 9 = true := by decide +kernel

private theorem normHiFeedRows9 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*9+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows10 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 10 = true := by decide +kernel

private theorem normHiFeedRows10 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*10+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows11 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 11 = true := by decide +kernel

private theorem normHiFeedRows11 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*11+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows12 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 12 = true := by decide +kernel

private theorem normHiFeedRows12 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*12+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows13 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 13 = true := by decide +kernel

private theorem normHiFeedRows13 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*13+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows14 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 14 = true := by decide +kernel

private theorem normHiFeedRows14 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*14+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows15 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 15 = true := by decide +kernel

private theorem normHiFeedRows15 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*15+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows16 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 16 = true := by decide +kernel

private theorem normHiFeedRows16 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*16+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows17 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 17 = true := by decide +kernel

private theorem normHiFeedRows17 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*17+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows18 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 18 = true := by decide +kernel

private theorem normHiFeedRows18 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*18+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows19 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 19 = true := by decide +kernel

private theorem normHiFeedRows19 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*19+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows20 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 20 = true := by decide +kernel

private theorem normHiFeedRows20 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*20+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows21 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 21 = true := by decide +kernel

private theorem normHiFeedRows21 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*21+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows22 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 22 = true := by decide +kernel

private theorem normHiFeedRows22 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*22+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows23 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 23 = true := by decide +kernel

private theorem normHiFeedRows23 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*23+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows24 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 24 = true := by decide +kernel

private theorem normHiFeedRows24 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*24+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows25 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 25 = true := by decide +kernel

private theorem normHiFeedRows25 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*25+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows26 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 26 = true := by decide +kernel

private theorem normHiFeedRows26 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*26+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows27 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 27 = true := by decide +kernel

private theorem normHiFeedRows27 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*27+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows28 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 28 = true := by decide +kernel

private theorem normHiFeedRows28 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*28+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows29 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 29 = true := by decide +kernel

private theorem normHiFeedRows29 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*29+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows30 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 30 = true := by decide +kernel

private theorem normHiFeedRows30 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*30+i)) 16 = true := by
  decide +kernel

private theorem gramHiFeedRows31 :
    Pin.Direct.strip 512 tableHiFeed gramHiFeed 31 = true := by decide +kernel

private theorem normHiFeedRows31 :
    every (fun i => boundedRow 512 23592960000 tableHiFeed (16*31+i)) 16 = true := by
  decide +kernel

theorem gHiFeed :
    Pin.Direct.check 512 tableHiFeed gramHiFeed = true := by
  apply Pin.Direct.of_strips
  intro j hj
  interval_cases j
  · exact gramHiFeedRows0
  · exact gramHiFeedRows1
  · exact gramHiFeedRows2
  · exact gramHiFeedRows3
  · exact gramHiFeedRows4
  · exact gramHiFeedRows5
  · exact gramHiFeedRows6
  · exact gramHiFeedRows7
  · exact gramHiFeedRows8
  · exact gramHiFeedRows9
  · exact gramHiFeedRows10
  · exact gramHiFeedRows11
  · exact gramHiFeedRows12
  · exact gramHiFeedRows13
  · exact gramHiFeedRows14
  · exact gramHiFeedRows15
  · exact gramHiFeedRows16
  · exact gramHiFeedRows17
  · exact gramHiFeedRows18
  · exact gramHiFeedRows19
  · exact gramHiFeedRows20
  · exact gramHiFeedRows21
  · exact gramHiFeedRows22
  · exact gramHiFeedRows23
  · exact gramHiFeedRows24
  · exact gramHiFeedRows25
  · exact gramHiFeedRows26
  · exact gramHiFeedRows27
  · exact gramHiFeedRows28
  · exact gramHiFeedRows29
  · exact gramHiFeedRows30
  · exact gramHiFeedRows31

theorem boundHiFeed : every (boundedRow 512 23592960000 tableHiFeed) 512 = true := by
  have h (k : ℕ) (hk : k < 32) :
      every (fun i => boundedRow 512 23592960000 tableHiFeed (16*k+i)) 16 = true := by
    interval_cases k
    · exact normHiFeedRows0
    · exact normHiFeedRows1
    · exact normHiFeedRows2
    · exact normHiFeedRows3
    · exact normHiFeedRows4
    · exact normHiFeedRows5
    · exact normHiFeedRows6
    · exact normHiFeedRows7
    · exact normHiFeedRows8
    · exact normHiFeedRows9
    · exact normHiFeedRows10
    · exact normHiFeedRows11
    · exact normHiFeedRows12
    · exact normHiFeedRows13
    · exact normHiFeedRows14
    · exact normHiFeedRows15
    · exact normHiFeedRows16
    · exact normHiFeedRows17
    · exact normHiFeedRows18
    · exact normHiFeedRows19
    · exact normHiFeedRows20
    · exact normHiFeedRows21
    · exact normHiFeedRows22
    · exact normHiFeedRows23
    · exact normHiFeedRows24
    · exact normHiFeedRows25
    · exact normHiFeedRows26
    · exact normHiFeedRows27
    · exact normHiFeedRows28
    · exact normHiFeedRows29
    · exact normHiFeedRows30
    · exact normHiFeedRows31
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
