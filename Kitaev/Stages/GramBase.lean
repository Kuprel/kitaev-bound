import Kitaev.Stages.RotorBaseData
import Kitaev.Stages.RowBound

/-! Exact Gram and row sum tests for the left endpoint. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck
open scoped MatrixOrder

private theorem gramBaseRows0 :
    Pin.Direct.strip 512 tableBase gramBase 0 = true := by decide +kernel

private theorem normBaseRows0 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*0+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows1 :
    Pin.Direct.strip 512 tableBase gramBase 1 = true := by decide +kernel

private theorem normBaseRows1 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*1+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows2 :
    Pin.Direct.strip 512 tableBase gramBase 2 = true := by decide +kernel

private theorem normBaseRows2 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*2+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows3 :
    Pin.Direct.strip 512 tableBase gramBase 3 = true := by decide +kernel

private theorem normBaseRows3 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*3+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows4 :
    Pin.Direct.strip 512 tableBase gramBase 4 = true := by decide +kernel

private theorem normBaseRows4 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*4+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows5 :
    Pin.Direct.strip 512 tableBase gramBase 5 = true := by decide +kernel

private theorem normBaseRows5 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*5+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows6 :
    Pin.Direct.strip 512 tableBase gramBase 6 = true := by decide +kernel

private theorem normBaseRows6 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*6+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows7 :
    Pin.Direct.strip 512 tableBase gramBase 7 = true := by decide +kernel

private theorem normBaseRows7 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*7+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows8 :
    Pin.Direct.strip 512 tableBase gramBase 8 = true := by decide +kernel

private theorem normBaseRows8 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*8+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows9 :
    Pin.Direct.strip 512 tableBase gramBase 9 = true := by decide +kernel

private theorem normBaseRows9 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*9+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows10 :
    Pin.Direct.strip 512 tableBase gramBase 10 = true := by decide +kernel

private theorem normBaseRows10 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*10+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows11 :
    Pin.Direct.strip 512 tableBase gramBase 11 = true := by decide +kernel

private theorem normBaseRows11 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*11+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows12 :
    Pin.Direct.strip 512 tableBase gramBase 12 = true := by decide +kernel

private theorem normBaseRows12 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*12+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows13 :
    Pin.Direct.strip 512 tableBase gramBase 13 = true := by decide +kernel

private theorem normBaseRows13 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*13+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows14 :
    Pin.Direct.strip 512 tableBase gramBase 14 = true := by decide +kernel

private theorem normBaseRows14 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*14+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows15 :
    Pin.Direct.strip 512 tableBase gramBase 15 = true := by decide +kernel

private theorem normBaseRows15 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*15+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows16 :
    Pin.Direct.strip 512 tableBase gramBase 16 = true := by decide +kernel

private theorem normBaseRows16 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*16+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows17 :
    Pin.Direct.strip 512 tableBase gramBase 17 = true := by decide +kernel

private theorem normBaseRows17 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*17+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows18 :
    Pin.Direct.strip 512 tableBase gramBase 18 = true := by decide +kernel

private theorem normBaseRows18 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*18+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows19 :
    Pin.Direct.strip 512 tableBase gramBase 19 = true := by decide +kernel

private theorem normBaseRows19 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*19+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows20 :
    Pin.Direct.strip 512 tableBase gramBase 20 = true := by decide +kernel

private theorem normBaseRows20 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*20+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows21 :
    Pin.Direct.strip 512 tableBase gramBase 21 = true := by decide +kernel

private theorem normBaseRows21 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*21+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows22 :
    Pin.Direct.strip 512 tableBase gramBase 22 = true := by decide +kernel

private theorem normBaseRows22 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*22+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows23 :
    Pin.Direct.strip 512 tableBase gramBase 23 = true := by decide +kernel

private theorem normBaseRows23 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*23+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows24 :
    Pin.Direct.strip 512 tableBase gramBase 24 = true := by decide +kernel

private theorem normBaseRows24 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*24+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows25 :
    Pin.Direct.strip 512 tableBase gramBase 25 = true := by decide +kernel

private theorem normBaseRows25 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*25+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows26 :
    Pin.Direct.strip 512 tableBase gramBase 26 = true := by decide +kernel

private theorem normBaseRows26 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*26+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows27 :
    Pin.Direct.strip 512 tableBase gramBase 27 = true := by decide +kernel

private theorem normBaseRows27 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*27+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows28 :
    Pin.Direct.strip 512 tableBase gramBase 28 = true := by decide +kernel

private theorem normBaseRows28 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*28+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows29 :
    Pin.Direct.strip 512 tableBase gramBase 29 = true := by decide +kernel

private theorem normBaseRows29 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*29+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows30 :
    Pin.Direct.strip 512 tableBase gramBase 30 = true := by decide +kernel

private theorem normBaseRows30 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*30+i)) 16 = true := by
  decide +kernel

private theorem gramBaseRows31 :
    Pin.Direct.strip 512 tableBase gramBase 31 = true := by decide +kernel

private theorem normBaseRows31 :
    every (fun i => boundedRow 512 23592960000 tableBase (16*31+i)) 16 = true := by
  decide +kernel

theorem gBase :
    Pin.Direct.check 512 tableBase gramBase = true := by
  apply Pin.Direct.of_strips
  intro j hj
  interval_cases j
  · exact gramBaseRows0
  · exact gramBaseRows1
  · exact gramBaseRows2
  · exact gramBaseRows3
  · exact gramBaseRows4
  · exact gramBaseRows5
  · exact gramBaseRows6
  · exact gramBaseRows7
  · exact gramBaseRows8
  · exact gramBaseRows9
  · exact gramBaseRows10
  · exact gramBaseRows11
  · exact gramBaseRows12
  · exact gramBaseRows13
  · exact gramBaseRows14
  · exact gramBaseRows15
  · exact gramBaseRows16
  · exact gramBaseRows17
  · exact gramBaseRows18
  · exact gramBaseRows19
  · exact gramBaseRows20
  · exact gramBaseRows21
  · exact gramBaseRows22
  · exact gramBaseRows23
  · exact gramBaseRows24
  · exact gramBaseRows25
  · exact gramBaseRows26
  · exact gramBaseRows27
  · exact gramBaseRows28
  · exact gramBaseRows29
  · exact gramBaseRows30
  · exact gramBaseRows31

theorem boundBase : every (boundedRow 512 23592960000 tableBase) 512 = true := by
  have h (k : ℕ) (hk : k < 32) :
      every (fun i => boundedRow 512 23592960000 tableBase (16*k+i)) 16 = true := by
    interval_cases k
    · exact normBaseRows0
    · exact normBaseRows1
    · exact normBaseRows2
    · exact normBaseRows3
    · exact normBaseRows4
    · exact normBaseRows5
    · exact normBaseRows6
    · exact normBaseRows7
    · exact normBaseRows8
    · exact normBaseRows9
    · exact normBaseRows10
    · exact normBaseRows11
    · exact normBaseRows12
    · exact normBaseRows13
    · exact normBaseRows14
    · exact normBaseRows15
    · exact normBaseRows16
    · exact normBaseRows17
    · exact normBaseRows18
    · exact normBaseRows19
    · exact normBaseRows20
    · exact normBaseRows21
    · exact normBaseRows22
    · exact normBaseRows23
    · exact normBaseRows24
    · exact normBaseRows25
    · exact normBaseRows26
    · exact normBaseRows27
    · exact normBaseRows28
    · exact normBaseRows29
    · exact normBaseRows30
    · exact normBaseRows31
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
