import Kitaev.Stages.WordsLoFeed
import Kitaev.Stages.RotorLoFeedData

/-! Checking all 512 rows of the local operator. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem readLoFeed0 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*0+i)) 8 = true := by decide +kernel

private theorem readLoFeed1 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*1+i)) 8 = true := by decide +kernel

private theorem readLoFeed2 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*2+i)) 8 = true := by decide +kernel

private theorem readLoFeed3 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*3+i)) 8 = true := by decide +kernel

private theorem readLoFeed4 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*4+i)) 8 = true := by decide +kernel

private theorem readLoFeed5 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*5+i)) 8 = true := by decide +kernel

private theorem readLoFeed6 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*6+i)) 8 = true := by decide +kernel

private theorem readLoFeed7 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*7+i)) 8 = true := by decide +kernel

private theorem readLoFeed8 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*8+i)) 8 = true := by decide +kernel

private theorem readLoFeed9 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*9+i)) 8 = true := by decide +kernel

private theorem readLoFeed10 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*10+i)) 8 = true := by decide +kernel

private theorem readLoFeed11 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*11+i)) 8 = true := by decide +kernel

private theorem readLoFeed12 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*12+i)) 8 = true := by decide +kernel

private theorem readLoFeed13 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*13+i)) 8 = true := by decide +kernel

private theorem readLoFeed14 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*14+i)) 8 = true := by decide +kernel

private theorem readLoFeed15 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*15+i)) 8 = true := by decide +kernel

private theorem readLoFeed16 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*16+i)) 8 = true := by decide +kernel

private theorem readLoFeed17 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*17+i)) 8 = true := by decide +kernel

private theorem readLoFeed18 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*18+i)) 8 = true := by decide +kernel

private theorem readLoFeed19 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*19+i)) 8 = true := by decide +kernel

private theorem readLoFeed20 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*20+i)) 8 = true := by decide +kernel

private theorem readLoFeed21 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*21+i)) 8 = true := by decide +kernel

private theorem readLoFeed22 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*22+i)) 8 = true := by decide +kernel

private theorem readLoFeed23 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*23+i)) 8 = true := by decide +kernel

private theorem readLoFeed24 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*24+i)) 8 = true := by decide +kernel

private theorem readLoFeed25 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*25+i)) 8 = true := by decide +kernel

private theorem readLoFeed26 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*26+i)) 8 = true := by decide +kernel

private theorem readLoFeed27 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*27+i)) 8 = true := by decide +kernel

private theorem readLoFeed28 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*28+i)) 8 = true := by decide +kernel

private theorem readLoFeed29 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*29+i)) 8 = true := by decide +kernel

private theorem readLoFeed30 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*30+i)) 8 = true := by decide +kernel

private theorem readLoFeed31 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*31+i)) 8 = true := by decide +kernel

private theorem readLoFeed32 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*32+i)) 8 = true := by decide +kernel

private theorem readLoFeed33 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*33+i)) 8 = true := by decide +kernel

private theorem readLoFeed34 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*34+i)) 8 = true := by decide +kernel

private theorem readLoFeed35 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*35+i)) 8 = true := by decide +kernel

private theorem readLoFeed36 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*36+i)) 8 = true := by decide +kernel

private theorem readLoFeed37 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*37+i)) 8 = true := by decide +kernel

private theorem readLoFeed38 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*38+i)) 8 = true := by decide +kernel

private theorem readLoFeed39 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*39+i)) 8 = true := by decide +kernel

private theorem readLoFeed40 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*40+i)) 8 = true := by decide +kernel

private theorem readLoFeed41 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*41+i)) 8 = true := by decide +kernel

private theorem readLoFeed42 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*42+i)) 8 = true := by decide +kernel

private theorem readLoFeed43 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*43+i)) 8 = true := by decide +kernel

private theorem readLoFeed44 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*44+i)) 8 = true := by decide +kernel

private theorem readLoFeed45 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*45+i)) 8 = true := by decide +kernel

private theorem readLoFeed46 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*46+i)) 8 = true := by decide +kernel

private theorem readLoFeed47 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*47+i)) 8 = true := by decide +kernel

private theorem readLoFeed48 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*48+i)) 8 = true := by decide +kernel

private theorem readLoFeed49 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*49+i)) 8 = true := by decide +kernel

private theorem readLoFeed50 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*50+i)) 8 = true := by decide +kernel

private theorem readLoFeed51 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*51+i)) 8 = true := by decide +kernel

private theorem readLoFeed52 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*52+i)) 8 = true := by decide +kernel

private theorem readLoFeed53 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*53+i)) 8 = true := by decide +kernel

private theorem readLoFeed54 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*54+i)) 8 = true := by decide +kernel

private theorem readLoFeed55 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*55+i)) 8 = true := by decide +kernel

private theorem readLoFeed56 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*56+i)) 8 = true := by decide +kernel

private theorem readLoFeed57 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*57+i)) 8 = true := by decide +kernel

private theorem readLoFeed58 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*58+i)) 8 = true := by decide +kernel

private theorem readLoFeed59 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*59+i)) 8 = true := by decide +kernel

private theorem readLoFeed60 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*60+i)) 8 = true := by decide +kernel

private theorem readLoFeed61 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*61+i)) 8 = true := by decide +kernel

private theorem readLoFeed62 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*62+i)) 8 = true := by decide +kernel

private theorem readLoFeed63 :
    every (fun i => validRow termsLoFeed tableLoFeed (8*63+i)) 8 = true := by decide +kernel

theorem rowsLoFeed : every (validRow termsLoFeed tableLoFeed) 512 = true := by
  have h (k : ℕ) (hk : k < 64) :
      every (fun i => validRow termsLoFeed tableLoFeed (8*k+i)) 8 = true := by
    interval_cases k
    · exact readLoFeed0
    · exact readLoFeed1
    · exact readLoFeed2
    · exact readLoFeed3
    · exact readLoFeed4
    · exact readLoFeed5
    · exact readLoFeed6
    · exact readLoFeed7
    · exact readLoFeed8
    · exact readLoFeed9
    · exact readLoFeed10
    · exact readLoFeed11
    · exact readLoFeed12
    · exact readLoFeed13
    · exact readLoFeed14
    · exact readLoFeed15
    · exact readLoFeed16
    · exact readLoFeed17
    · exact readLoFeed18
    · exact readLoFeed19
    · exact readLoFeed20
    · exact readLoFeed21
    · exact readLoFeed22
    · exact readLoFeed23
    · exact readLoFeed24
    · exact readLoFeed25
    · exact readLoFeed26
    · exact readLoFeed27
    · exact readLoFeed28
    · exact readLoFeed29
    · exact readLoFeed30
    · exact readLoFeed31
    · exact readLoFeed32
    · exact readLoFeed33
    · exact readLoFeed34
    · exact readLoFeed35
    · exact readLoFeed36
    · exact readLoFeed37
    · exact readLoFeed38
    · exact readLoFeed39
    · exact readLoFeed40
    · exact readLoFeed41
    · exact readLoFeed42
    · exact readLoFeed43
    · exact readLoFeed44
    · exact readLoFeed45
    · exact readLoFeed46
    · exact readLoFeed47
    · exact readLoFeed48
    · exact readLoFeed49
    · exact readLoFeed50
    · exact readLoFeed51
    · exact readLoFeed52
    · exact readLoFeed53
    · exact readLoFeed54
    · exact readLoFeed55
    · exact readLoFeed56
    · exact readLoFeed57
    · exact readLoFeed58
    · exact readLoFeed59
    · exact readLoFeed60
    · exact readLoFeed61
    · exact readLoFeed62
    · exact readLoFeed63
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/8) (by omega)) (i%8) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
