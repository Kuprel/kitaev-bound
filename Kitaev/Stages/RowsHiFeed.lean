import Kitaev.Stages.WordsHiFeed
import Kitaev.Stages.RotorHiFeedData

/-! Checking all 512 rows of the local operator. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem readHiFeed0 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*0+i)) 8 = true := by decide +kernel

private theorem readHiFeed1 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*1+i)) 8 = true := by decide +kernel

private theorem readHiFeed2 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*2+i)) 8 = true := by decide +kernel

private theorem readHiFeed3 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*3+i)) 8 = true := by decide +kernel

private theorem readHiFeed4 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*4+i)) 8 = true := by decide +kernel

private theorem readHiFeed5 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*5+i)) 8 = true := by decide +kernel

private theorem readHiFeed6 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*6+i)) 8 = true := by decide +kernel

private theorem readHiFeed7 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*7+i)) 8 = true := by decide +kernel

private theorem readHiFeed8 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*8+i)) 8 = true := by decide +kernel

private theorem readHiFeed9 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*9+i)) 8 = true := by decide +kernel

private theorem readHiFeed10 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*10+i)) 8 = true := by decide +kernel

private theorem readHiFeed11 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*11+i)) 8 = true := by decide +kernel

private theorem readHiFeed12 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*12+i)) 8 = true := by decide +kernel

private theorem readHiFeed13 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*13+i)) 8 = true := by decide +kernel

private theorem readHiFeed14 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*14+i)) 8 = true := by decide +kernel

private theorem readHiFeed15 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*15+i)) 8 = true := by decide +kernel

private theorem readHiFeed16 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*16+i)) 8 = true := by decide +kernel

private theorem readHiFeed17 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*17+i)) 8 = true := by decide +kernel

private theorem readHiFeed18 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*18+i)) 8 = true := by decide +kernel

private theorem readHiFeed19 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*19+i)) 8 = true := by decide +kernel

private theorem readHiFeed20 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*20+i)) 8 = true := by decide +kernel

private theorem readHiFeed21 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*21+i)) 8 = true := by decide +kernel

private theorem readHiFeed22 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*22+i)) 8 = true := by decide +kernel

private theorem readHiFeed23 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*23+i)) 8 = true := by decide +kernel

private theorem readHiFeed24 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*24+i)) 8 = true := by decide +kernel

private theorem readHiFeed25 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*25+i)) 8 = true := by decide +kernel

private theorem readHiFeed26 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*26+i)) 8 = true := by decide +kernel

private theorem readHiFeed27 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*27+i)) 8 = true := by decide +kernel

private theorem readHiFeed28 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*28+i)) 8 = true := by decide +kernel

private theorem readHiFeed29 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*29+i)) 8 = true := by decide +kernel

private theorem readHiFeed30 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*30+i)) 8 = true := by decide +kernel

private theorem readHiFeed31 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*31+i)) 8 = true := by decide +kernel

private theorem readHiFeed32 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*32+i)) 8 = true := by decide +kernel

private theorem readHiFeed33 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*33+i)) 8 = true := by decide +kernel

private theorem readHiFeed34 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*34+i)) 8 = true := by decide +kernel

private theorem readHiFeed35 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*35+i)) 8 = true := by decide +kernel

private theorem readHiFeed36 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*36+i)) 8 = true := by decide +kernel

private theorem readHiFeed37 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*37+i)) 8 = true := by decide +kernel

private theorem readHiFeed38 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*38+i)) 8 = true := by decide +kernel

private theorem readHiFeed39 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*39+i)) 8 = true := by decide +kernel

private theorem readHiFeed40 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*40+i)) 8 = true := by decide +kernel

private theorem readHiFeed41 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*41+i)) 8 = true := by decide +kernel

private theorem readHiFeed42 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*42+i)) 8 = true := by decide +kernel

private theorem readHiFeed43 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*43+i)) 8 = true := by decide +kernel

private theorem readHiFeed44 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*44+i)) 8 = true := by decide +kernel

private theorem readHiFeed45 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*45+i)) 8 = true := by decide +kernel

private theorem readHiFeed46 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*46+i)) 8 = true := by decide +kernel

private theorem readHiFeed47 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*47+i)) 8 = true := by decide +kernel

private theorem readHiFeed48 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*48+i)) 8 = true := by decide +kernel

private theorem readHiFeed49 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*49+i)) 8 = true := by decide +kernel

private theorem readHiFeed50 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*50+i)) 8 = true := by decide +kernel

private theorem readHiFeed51 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*51+i)) 8 = true := by decide +kernel

private theorem readHiFeed52 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*52+i)) 8 = true := by decide +kernel

private theorem readHiFeed53 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*53+i)) 8 = true := by decide +kernel

private theorem readHiFeed54 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*54+i)) 8 = true := by decide +kernel

private theorem readHiFeed55 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*55+i)) 8 = true := by decide +kernel

private theorem readHiFeed56 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*56+i)) 8 = true := by decide +kernel

private theorem readHiFeed57 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*57+i)) 8 = true := by decide +kernel

private theorem readHiFeed58 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*58+i)) 8 = true := by decide +kernel

private theorem readHiFeed59 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*59+i)) 8 = true := by decide +kernel

private theorem readHiFeed60 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*60+i)) 8 = true := by decide +kernel

private theorem readHiFeed61 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*61+i)) 8 = true := by decide +kernel

private theorem readHiFeed62 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*62+i)) 8 = true := by decide +kernel

private theorem readHiFeed63 :
    every (fun i => validRow termsHiFeed tableHiFeed (8*63+i)) 8 = true := by decide +kernel

theorem rowsHiFeed : every (validRow termsHiFeed tableHiFeed) 512 = true := by
  have h (k : ℕ) (hk : k < 64) :
      every (fun i => validRow termsHiFeed tableHiFeed (8*k+i)) 8 = true := by
    interval_cases k
    · exact readHiFeed0
    · exact readHiFeed1
    · exact readHiFeed2
    · exact readHiFeed3
    · exact readHiFeed4
    · exact readHiFeed5
    · exact readHiFeed6
    · exact readHiFeed7
    · exact readHiFeed8
    · exact readHiFeed9
    · exact readHiFeed10
    · exact readHiFeed11
    · exact readHiFeed12
    · exact readHiFeed13
    · exact readHiFeed14
    · exact readHiFeed15
    · exact readHiFeed16
    · exact readHiFeed17
    · exact readHiFeed18
    · exact readHiFeed19
    · exact readHiFeed20
    · exact readHiFeed21
    · exact readHiFeed22
    · exact readHiFeed23
    · exact readHiFeed24
    · exact readHiFeed25
    · exact readHiFeed26
    · exact readHiFeed27
    · exact readHiFeed28
    · exact readHiFeed29
    · exact readHiFeed30
    · exact readHiFeed31
    · exact readHiFeed32
    · exact readHiFeed33
    · exact readHiFeed34
    · exact readHiFeed35
    · exact readHiFeed36
    · exact readHiFeed37
    · exact readHiFeed38
    · exact readHiFeed39
    · exact readHiFeed40
    · exact readHiFeed41
    · exact readHiFeed42
    · exact readHiFeed43
    · exact readHiFeed44
    · exact readHiFeed45
    · exact readHiFeed46
    · exact readHiFeed47
    · exact readHiFeed48
    · exact readHiFeed49
    · exact readHiFeed50
    · exact readHiFeed51
    · exact readHiFeed52
    · exact readHiFeed53
    · exact readHiFeed54
    · exact readHiFeed55
    · exact readHiFeed56
    · exact readHiFeed57
    · exact readHiFeed58
    · exact readHiFeed59
    · exact readHiFeed60
    · exact readHiFeed61
    · exact readHiFeed62
    · exact readHiFeed63
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/8) (by omega)) (i%8) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
