import Kitaev.Stages.RotorLoFeedData
import Kitaev.Stages.RowBound

/-! Exact Gram and row sum tests for the transport term. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck
open scoped MatrixOrder

private theorem gramLoFeedRows0 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 0 = true := by decide +kernel

private theorem normLoFeedRows0 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*0+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows1 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 1 = true := by decide +kernel

private theorem normLoFeedRows1 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*1+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows2 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 2 = true := by decide +kernel

private theorem normLoFeedRows2 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*2+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows3 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 3 = true := by decide +kernel

private theorem normLoFeedRows3 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*3+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows4 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 4 = true := by decide +kernel

private theorem normLoFeedRows4 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*4+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows5 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 5 = true := by decide +kernel

private theorem normLoFeedRows5 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*5+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows6 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 6 = true := by decide +kernel

private theorem normLoFeedRows6 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*6+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows7 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 7 = true := by decide +kernel

private theorem normLoFeedRows7 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*7+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows8 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 8 = true := by decide +kernel

private theorem normLoFeedRows8 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*8+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows9 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 9 = true := by decide +kernel

private theorem normLoFeedRows9 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*9+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows10 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 10 = true := by decide +kernel

private theorem normLoFeedRows10 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*10+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows11 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 11 = true := by decide +kernel

private theorem normLoFeedRows11 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*11+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows12 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 12 = true := by decide +kernel

private theorem normLoFeedRows12 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*12+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows13 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 13 = true := by decide +kernel

private theorem normLoFeedRows13 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*13+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows14 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 14 = true := by decide +kernel

private theorem normLoFeedRows14 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*14+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows15 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 15 = true := by decide +kernel

private theorem normLoFeedRows15 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*15+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows16 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 16 = true := by decide +kernel

private theorem normLoFeedRows16 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*16+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows17 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 17 = true := by decide +kernel

private theorem normLoFeedRows17 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*17+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows18 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 18 = true := by decide +kernel

private theorem normLoFeedRows18 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*18+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows19 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 19 = true := by decide +kernel

private theorem normLoFeedRows19 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*19+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows20 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 20 = true := by decide +kernel

private theorem normLoFeedRows20 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*20+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows21 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 21 = true := by decide +kernel

private theorem normLoFeedRows21 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*21+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows22 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 22 = true := by decide +kernel

private theorem normLoFeedRows22 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*22+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows23 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 23 = true := by decide +kernel

private theorem normLoFeedRows23 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*23+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows24 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 24 = true := by decide +kernel

private theorem normLoFeedRows24 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*24+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows25 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 25 = true := by decide +kernel

private theorem normLoFeedRows25 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*25+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows26 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 26 = true := by decide +kernel

private theorem normLoFeedRows26 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*26+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows27 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 27 = true := by decide +kernel

private theorem normLoFeedRows27 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*27+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows28 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 28 = true := by decide +kernel

private theorem normLoFeedRows28 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*28+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows29 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 29 = true := by decide +kernel

private theorem normLoFeedRows29 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*29+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows30 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 30 = true := by decide +kernel

private theorem normLoFeedRows30 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*30+i)) 16 = true := by
  decide +kernel

private theorem gramLoFeedRows31 :
    Pin.Direct.strip 512 tableLoFeed gramLoFeed 31 = true := by decide +kernel

private theorem normLoFeedRows31 :
    every (fun i => boundedRow 512 23592960000 tableLoFeed (16*31+i)) 16 = true := by
  decide +kernel

theorem gLoFeed :
    Pin.Direct.check 512 tableLoFeed gramLoFeed = true := by
  apply Pin.Direct.of_strips
  intro j hj
  interval_cases j
  · exact gramLoFeedRows0
  · exact gramLoFeedRows1
  · exact gramLoFeedRows2
  · exact gramLoFeedRows3
  · exact gramLoFeedRows4
  · exact gramLoFeedRows5
  · exact gramLoFeedRows6
  · exact gramLoFeedRows7
  · exact gramLoFeedRows8
  · exact gramLoFeedRows9
  · exact gramLoFeedRows10
  · exact gramLoFeedRows11
  · exact gramLoFeedRows12
  · exact gramLoFeedRows13
  · exact gramLoFeedRows14
  · exact gramLoFeedRows15
  · exact gramLoFeedRows16
  · exact gramLoFeedRows17
  · exact gramLoFeedRows18
  · exact gramLoFeedRows19
  · exact gramLoFeedRows20
  · exact gramLoFeedRows21
  · exact gramLoFeedRows22
  · exact gramLoFeedRows23
  · exact gramLoFeedRows24
  · exact gramLoFeedRows25
  · exact gramLoFeedRows26
  · exact gramLoFeedRows27
  · exact gramLoFeedRows28
  · exact gramLoFeedRows29
  · exact gramLoFeedRows30
  · exact gramLoFeedRows31

theorem boundLoFeed : every (boundedRow 512 23592960000 tableLoFeed) 512 = true := by
  have h (k : ℕ) (hk : k < 32) :
      every (fun i => boundedRow 512 23592960000 tableLoFeed (16*k+i)) 16 = true := by
    interval_cases k
    · exact normLoFeedRows0
    · exact normLoFeedRows1
    · exact normLoFeedRows2
    · exact normLoFeedRows3
    · exact normLoFeedRows4
    · exact normLoFeedRows5
    · exact normLoFeedRows6
    · exact normLoFeedRows7
    · exact normLoFeedRows8
    · exact normLoFeedRows9
    · exact normLoFeedRows10
    · exact normLoFeedRows11
    · exact normLoFeedRows12
    · exact normLoFeedRows13
    · exact normLoFeedRows14
    · exact normLoFeedRows15
    · exact normLoFeedRows16
    · exact normLoFeedRows17
    · exact normLoFeedRows18
    · exact normLoFeedRows19
    · exact normLoFeedRows20
    · exact normLoFeedRows21
    · exact normLoFeedRows22
    · exact normLoFeedRows23
    · exact normLoFeedRows24
    · exact normLoFeedRows25
    · exact normLoFeedRows26
    · exact normLoFeedRows27
    · exact normLoFeedRows28
    · exact normLoFeedRows29
    · exact normLoFeedRows30
    · exact normLoFeedRows31
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
