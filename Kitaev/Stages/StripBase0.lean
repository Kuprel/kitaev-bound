import Kitaev.Stages.WordsBase
import Kitaev.Stages.RotorBaseData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testBaseRow0 : validRow termsBase tableBase 0 = true := by decide +kernel
private theorem testBaseRow1 : validRow termsBase tableBase 1 = true := by decide +kernel
private theorem testBaseRow2 : validRow termsBase tableBase 2 = true := by decide +kernel
private theorem testBaseRow3 : validRow termsBase tableBase 3 = true := by decide +kernel
private theorem testBaseRow4 : validRow termsBase tableBase 4 = true := by decide +kernel
private theorem testBaseRow5 : validRow termsBase tableBase 5 = true := by decide +kernel
private theorem testBaseRow6 : validRow termsBase tableBase 6 = true := by decide +kernel
private theorem testBaseRow7 : validRow termsBase tableBase 7 = true := by decide +kernel

theorem readBase0 :
    every (fun i => validRow termsBase tableBase (8*0+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow0
  · exact testBaseRow1
  · exact testBaseRow2
  · exact testBaseRow3
  · exact testBaseRow4
  · exact testBaseRow5
  · exact testBaseRow6
  · exact testBaseRow7

private theorem testBaseRow8 : validRow termsBase tableBase 8 = true := by decide +kernel
private theorem testBaseRow9 : validRow termsBase tableBase 9 = true := by decide +kernel
private theorem testBaseRow10 : validRow termsBase tableBase 10 = true := by decide +kernel
private theorem testBaseRow11 : validRow termsBase tableBase 11 = true := by decide +kernel
private theorem testBaseRow12 : validRow termsBase tableBase 12 = true := by decide +kernel
private theorem testBaseRow13 : validRow termsBase tableBase 13 = true := by decide +kernel
private theorem testBaseRow14 : validRow termsBase tableBase 14 = true := by decide +kernel
private theorem testBaseRow15 : validRow termsBase tableBase 15 = true := by decide +kernel

theorem readBase1 :
    every (fun i => validRow termsBase tableBase (8*1+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow8
  · exact testBaseRow9
  · exact testBaseRow10
  · exact testBaseRow11
  · exact testBaseRow12
  · exact testBaseRow13
  · exact testBaseRow14
  · exact testBaseRow15

private theorem testBaseRow16 : validRow termsBase tableBase 16 = true := by decide +kernel
private theorem testBaseRow17 : validRow termsBase tableBase 17 = true := by decide +kernel
private theorem testBaseRow18 : validRow termsBase tableBase 18 = true := by decide +kernel
private theorem testBaseRow19 : validRow termsBase tableBase 19 = true := by decide +kernel
private theorem testBaseRow20 : validRow termsBase tableBase 20 = true := by decide +kernel
private theorem testBaseRow21 : validRow termsBase tableBase 21 = true := by decide +kernel
private theorem testBaseRow22 : validRow termsBase tableBase 22 = true := by decide +kernel
private theorem testBaseRow23 : validRow termsBase tableBase 23 = true := by decide +kernel

theorem readBase2 :
    every (fun i => validRow termsBase tableBase (8*2+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow16
  · exact testBaseRow17
  · exact testBaseRow18
  · exact testBaseRow19
  · exact testBaseRow20
  · exact testBaseRow21
  · exact testBaseRow22
  · exact testBaseRow23

private theorem testBaseRow24 : validRow termsBase tableBase 24 = true := by decide +kernel
private theorem testBaseRow25 : validRow termsBase tableBase 25 = true := by decide +kernel
private theorem testBaseRow26 : validRow termsBase tableBase 26 = true := by decide +kernel
private theorem testBaseRow27 : validRow termsBase tableBase 27 = true := by decide +kernel
private theorem testBaseRow28 : validRow termsBase tableBase 28 = true := by decide +kernel
private theorem testBaseRow29 : validRow termsBase tableBase 29 = true := by decide +kernel
private theorem testBaseRow30 : validRow termsBase tableBase 30 = true := by decide +kernel
private theorem testBaseRow31 : validRow termsBase tableBase 31 = true := by decide +kernel

theorem readBase3 :
    every (fun i => validRow termsBase tableBase (8*3+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow24
  · exact testBaseRow25
  · exact testBaseRow26
  · exact testBaseRow27
  · exact testBaseRow28
  · exact testBaseRow29
  · exact testBaseRow30
  · exact testBaseRow31

private theorem testBaseRow32 : validRow termsBase tableBase 32 = true := by decide +kernel
private theorem testBaseRow33 : validRow termsBase tableBase 33 = true := by decide +kernel
private theorem testBaseRow34 : validRow termsBase tableBase 34 = true := by decide +kernel
private theorem testBaseRow35 : validRow termsBase tableBase 35 = true := by decide +kernel
private theorem testBaseRow36 : validRow termsBase tableBase 36 = true := by decide +kernel
private theorem testBaseRow37 : validRow termsBase tableBase 37 = true := by decide +kernel
private theorem testBaseRow38 : validRow termsBase tableBase 38 = true := by decide +kernel
private theorem testBaseRow39 : validRow termsBase tableBase 39 = true := by decide +kernel

theorem readBase4 :
    every (fun i => validRow termsBase tableBase (8*4+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow32
  · exact testBaseRow33
  · exact testBaseRow34
  · exact testBaseRow35
  · exact testBaseRow36
  · exact testBaseRow37
  · exact testBaseRow38
  · exact testBaseRow39

private theorem testBaseRow40 : validRow termsBase tableBase 40 = true := by decide +kernel
private theorem testBaseRow41 : validRow termsBase tableBase 41 = true := by decide +kernel
private theorem testBaseRow42 : validRow termsBase tableBase 42 = true := by decide +kernel
private theorem testBaseRow43 : validRow termsBase tableBase 43 = true := by decide +kernel
private theorem testBaseRow44 : validRow termsBase tableBase 44 = true := by decide +kernel
private theorem testBaseRow45 : validRow termsBase tableBase 45 = true := by decide +kernel
private theorem testBaseRow46 : validRow termsBase tableBase 46 = true := by decide +kernel
private theorem testBaseRow47 : validRow termsBase tableBase 47 = true := by decide +kernel

theorem readBase5 :
    every (fun i => validRow termsBase tableBase (8*5+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow40
  · exact testBaseRow41
  · exact testBaseRow42
  · exact testBaseRow43
  · exact testBaseRow44
  · exact testBaseRow45
  · exact testBaseRow46
  · exact testBaseRow47

private theorem testBaseRow48 : validRow termsBase tableBase 48 = true := by decide +kernel
private theorem testBaseRow49 : validRow termsBase tableBase 49 = true := by decide +kernel
private theorem testBaseRow50 : validRow termsBase tableBase 50 = true := by decide +kernel
private theorem testBaseRow51 : validRow termsBase tableBase 51 = true := by decide +kernel
private theorem testBaseRow52 : validRow termsBase tableBase 52 = true := by decide +kernel
private theorem testBaseRow53 : validRow termsBase tableBase 53 = true := by decide +kernel
private theorem testBaseRow54 : validRow termsBase tableBase 54 = true := by decide +kernel
private theorem testBaseRow55 : validRow termsBase tableBase 55 = true := by decide +kernel

theorem readBase6 :
    every (fun i => validRow termsBase tableBase (8*6+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow48
  · exact testBaseRow49
  · exact testBaseRow50
  · exact testBaseRow51
  · exact testBaseRow52
  · exact testBaseRow53
  · exact testBaseRow54
  · exact testBaseRow55

private theorem testBaseRow56 : validRow termsBase tableBase 56 = true := by decide +kernel
private theorem testBaseRow57 : validRow termsBase tableBase 57 = true := by decide +kernel
private theorem testBaseRow58 : validRow termsBase tableBase 58 = true := by decide +kernel
private theorem testBaseRow59 : validRow termsBase tableBase 59 = true := by decide +kernel
private theorem testBaseRow60 : validRow termsBase tableBase 60 = true := by decide +kernel
private theorem testBaseRow61 : validRow termsBase tableBase 61 = true := by decide +kernel
private theorem testBaseRow62 : validRow termsBase tableBase 62 = true := by decide +kernel
private theorem testBaseRow63 : validRow termsBase tableBase 63 = true := by decide +kernel

theorem readBase7 :
    every (fun i => validRow termsBase tableBase (8*7+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow56
  · exact testBaseRow57
  · exact testBaseRow58
  · exact testBaseRow59
  · exact testBaseRow60
  · exact testBaseRow61
  · exact testBaseRow62
  · exact testBaseRow63

private theorem testBaseRow64 : validRow termsBase tableBase 64 = true := by decide +kernel
private theorem testBaseRow65 : validRow termsBase tableBase 65 = true := by decide +kernel
private theorem testBaseRow66 : validRow termsBase tableBase 66 = true := by decide +kernel
private theorem testBaseRow67 : validRow termsBase tableBase 67 = true := by decide +kernel
private theorem testBaseRow68 : validRow termsBase tableBase 68 = true := by decide +kernel
private theorem testBaseRow69 : validRow termsBase tableBase 69 = true := by decide +kernel
private theorem testBaseRow70 : validRow termsBase tableBase 70 = true := by decide +kernel
private theorem testBaseRow71 : validRow termsBase tableBase 71 = true := by decide +kernel

theorem readBase8 :
    every (fun i => validRow termsBase tableBase (8*8+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow64
  · exact testBaseRow65
  · exact testBaseRow66
  · exact testBaseRow67
  · exact testBaseRow68
  · exact testBaseRow69
  · exact testBaseRow70
  · exact testBaseRow71

private theorem testBaseRow72 : validRow termsBase tableBase 72 = true := by decide +kernel
private theorem testBaseRow73 : validRow termsBase tableBase 73 = true := by decide +kernel
private theorem testBaseRow74 : validRow termsBase tableBase 74 = true := by decide +kernel
private theorem testBaseRow75 : validRow termsBase tableBase 75 = true := by decide +kernel
private theorem testBaseRow76 : validRow termsBase tableBase 76 = true := by decide +kernel
private theorem testBaseRow77 : validRow termsBase tableBase 77 = true := by decide +kernel
private theorem testBaseRow78 : validRow termsBase tableBase 78 = true := by decide +kernel
private theorem testBaseRow79 : validRow termsBase tableBase 79 = true := by decide +kernel

theorem readBase9 :
    every (fun i => validRow termsBase tableBase (8*9+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow72
  · exact testBaseRow73
  · exact testBaseRow74
  · exact testBaseRow75
  · exact testBaseRow76
  · exact testBaseRow77
  · exact testBaseRow78
  · exact testBaseRow79

private theorem testBaseRow80 : validRow termsBase tableBase 80 = true := by decide +kernel
private theorem testBaseRow81 : validRow termsBase tableBase 81 = true := by decide +kernel
private theorem testBaseRow82 : validRow termsBase tableBase 82 = true := by decide +kernel
private theorem testBaseRow83 : validRow termsBase tableBase 83 = true := by decide +kernel
private theorem testBaseRow84 : validRow termsBase tableBase 84 = true := by decide +kernel
private theorem testBaseRow85 : validRow termsBase tableBase 85 = true := by decide +kernel
private theorem testBaseRow86 : validRow termsBase tableBase 86 = true := by decide +kernel
private theorem testBaseRow87 : validRow termsBase tableBase 87 = true := by decide +kernel

theorem readBase10 :
    every (fun i => validRow termsBase tableBase (8*10+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow80
  · exact testBaseRow81
  · exact testBaseRow82
  · exact testBaseRow83
  · exact testBaseRow84
  · exact testBaseRow85
  · exact testBaseRow86
  · exact testBaseRow87

private theorem testBaseRow88 : validRow termsBase tableBase 88 = true := by decide +kernel
private theorem testBaseRow89 : validRow termsBase tableBase 89 = true := by decide +kernel
private theorem testBaseRow90 : validRow termsBase tableBase 90 = true := by decide +kernel
private theorem testBaseRow91 : validRow termsBase tableBase 91 = true := by decide +kernel
private theorem testBaseRow92 : validRow termsBase tableBase 92 = true := by decide +kernel
private theorem testBaseRow93 : validRow termsBase tableBase 93 = true := by decide +kernel
private theorem testBaseRow94 : validRow termsBase tableBase 94 = true := by decide +kernel
private theorem testBaseRow95 : validRow termsBase tableBase 95 = true := by decide +kernel

theorem readBase11 :
    every (fun i => validRow termsBase tableBase (8*11+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow88
  · exact testBaseRow89
  · exact testBaseRow90
  · exact testBaseRow91
  · exact testBaseRow92
  · exact testBaseRow93
  · exact testBaseRow94
  · exact testBaseRow95

private theorem testBaseRow96 : validRow termsBase tableBase 96 = true := by decide +kernel
private theorem testBaseRow97 : validRow termsBase tableBase 97 = true := by decide +kernel
private theorem testBaseRow98 : validRow termsBase tableBase 98 = true := by decide +kernel
private theorem testBaseRow99 : validRow termsBase tableBase 99 = true := by decide +kernel
private theorem testBaseRow100 : validRow termsBase tableBase 100 = true := by decide +kernel
private theorem testBaseRow101 : validRow termsBase tableBase 101 = true := by decide +kernel
private theorem testBaseRow102 : validRow termsBase tableBase 102 = true := by decide +kernel
private theorem testBaseRow103 : validRow termsBase tableBase 103 = true := by decide +kernel

theorem readBase12 :
    every (fun i => validRow termsBase tableBase (8*12+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow96
  · exact testBaseRow97
  · exact testBaseRow98
  · exact testBaseRow99
  · exact testBaseRow100
  · exact testBaseRow101
  · exact testBaseRow102
  · exact testBaseRow103

private theorem testBaseRow104 : validRow termsBase tableBase 104 = true := by decide +kernel
private theorem testBaseRow105 : validRow termsBase tableBase 105 = true := by decide +kernel
private theorem testBaseRow106 : validRow termsBase tableBase 106 = true := by decide +kernel
private theorem testBaseRow107 : validRow termsBase tableBase 107 = true := by decide +kernel
private theorem testBaseRow108 : validRow termsBase tableBase 108 = true := by decide +kernel
private theorem testBaseRow109 : validRow termsBase tableBase 109 = true := by decide +kernel
private theorem testBaseRow110 : validRow termsBase tableBase 110 = true := by decide +kernel
private theorem testBaseRow111 : validRow termsBase tableBase 111 = true := by decide +kernel

theorem readBase13 :
    every (fun i => validRow termsBase tableBase (8*13+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow104
  · exact testBaseRow105
  · exact testBaseRow106
  · exact testBaseRow107
  · exact testBaseRow108
  · exact testBaseRow109
  · exact testBaseRow110
  · exact testBaseRow111

private theorem testBaseRow112 : validRow termsBase tableBase 112 = true := by decide +kernel
private theorem testBaseRow113 : validRow termsBase tableBase 113 = true := by decide +kernel
private theorem testBaseRow114 : validRow termsBase tableBase 114 = true := by decide +kernel
private theorem testBaseRow115 : validRow termsBase tableBase 115 = true := by decide +kernel
private theorem testBaseRow116 : validRow termsBase tableBase 116 = true := by decide +kernel
private theorem testBaseRow117 : validRow termsBase tableBase 117 = true := by decide +kernel
private theorem testBaseRow118 : validRow termsBase tableBase 118 = true := by decide +kernel
private theorem testBaseRow119 : validRow termsBase tableBase 119 = true := by decide +kernel

theorem readBase14 :
    every (fun i => validRow termsBase tableBase (8*14+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow112
  · exact testBaseRow113
  · exact testBaseRow114
  · exact testBaseRow115
  · exact testBaseRow116
  · exact testBaseRow117
  · exact testBaseRow118
  · exact testBaseRow119

private theorem testBaseRow120 : validRow termsBase tableBase 120 = true := by decide +kernel
private theorem testBaseRow121 : validRow termsBase tableBase 121 = true := by decide +kernel
private theorem testBaseRow122 : validRow termsBase tableBase 122 = true := by decide +kernel
private theorem testBaseRow123 : validRow termsBase tableBase 123 = true := by decide +kernel
private theorem testBaseRow124 : validRow termsBase tableBase 124 = true := by decide +kernel
private theorem testBaseRow125 : validRow termsBase tableBase 125 = true := by decide +kernel
private theorem testBaseRow126 : validRow termsBase tableBase 126 = true := by decide +kernel
private theorem testBaseRow127 : validRow termsBase tableBase 127 = true := by decide +kernel

theorem readBase15 :
    every (fun i => validRow termsBase tableBase (8*15+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow120
  · exact testBaseRow121
  · exact testBaseRow122
  · exact testBaseRow123
  · exact testBaseRow124
  · exact testBaseRow125
  · exact testBaseRow126
  · exact testBaseRow127

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
