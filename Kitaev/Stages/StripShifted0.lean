import Kitaev.Stages.WordsShifted
import Kitaev.Stages.RotorShiftedData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testShiftedRow0 : validRow termsShifted tableShifted 0 = true := by decide +kernel
private theorem testShiftedRow1 : validRow termsShifted tableShifted 1 = true := by decide +kernel
private theorem testShiftedRow2 : validRow termsShifted tableShifted 2 = true := by decide +kernel
private theorem testShiftedRow3 : validRow termsShifted tableShifted 3 = true := by decide +kernel
private theorem testShiftedRow4 : validRow termsShifted tableShifted 4 = true := by decide +kernel
private theorem testShiftedRow5 : validRow termsShifted tableShifted 5 = true := by decide +kernel
private theorem testShiftedRow6 : validRow termsShifted tableShifted 6 = true := by decide +kernel
private theorem testShiftedRow7 : validRow termsShifted tableShifted 7 = true := by decide +kernel

theorem readShifted0 :
    every (fun i => validRow termsShifted tableShifted (8*0+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow0
  · exact testShiftedRow1
  · exact testShiftedRow2
  · exact testShiftedRow3
  · exact testShiftedRow4
  · exact testShiftedRow5
  · exact testShiftedRow6
  · exact testShiftedRow7

private theorem testShiftedRow8 : validRow termsShifted tableShifted 8 = true := by decide +kernel
private theorem testShiftedRow9 : validRow termsShifted tableShifted 9 = true := by decide +kernel
private theorem testShiftedRow10 : validRow termsShifted tableShifted 10 = true := by decide +kernel
private theorem testShiftedRow11 : validRow termsShifted tableShifted 11 = true := by decide +kernel
private theorem testShiftedRow12 : validRow termsShifted tableShifted 12 = true := by decide +kernel
private theorem testShiftedRow13 : validRow termsShifted tableShifted 13 = true := by decide +kernel
private theorem testShiftedRow14 : validRow termsShifted tableShifted 14 = true := by decide +kernel
private theorem testShiftedRow15 : validRow termsShifted tableShifted 15 = true := by decide +kernel

theorem readShifted1 :
    every (fun i => validRow termsShifted tableShifted (8*1+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow8
  · exact testShiftedRow9
  · exact testShiftedRow10
  · exact testShiftedRow11
  · exact testShiftedRow12
  · exact testShiftedRow13
  · exact testShiftedRow14
  · exact testShiftedRow15

private theorem testShiftedRow16 : validRow termsShifted tableShifted 16 = true := by decide +kernel
private theorem testShiftedRow17 : validRow termsShifted tableShifted 17 = true := by decide +kernel
private theorem testShiftedRow18 : validRow termsShifted tableShifted 18 = true := by decide +kernel
private theorem testShiftedRow19 : validRow termsShifted tableShifted 19 = true := by decide +kernel
private theorem testShiftedRow20 : validRow termsShifted tableShifted 20 = true := by decide +kernel
private theorem testShiftedRow21 : validRow termsShifted tableShifted 21 = true := by decide +kernel
private theorem testShiftedRow22 : validRow termsShifted tableShifted 22 = true := by decide +kernel
private theorem testShiftedRow23 : validRow termsShifted tableShifted 23 = true := by decide +kernel

theorem readShifted2 :
    every (fun i => validRow termsShifted tableShifted (8*2+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow16
  · exact testShiftedRow17
  · exact testShiftedRow18
  · exact testShiftedRow19
  · exact testShiftedRow20
  · exact testShiftedRow21
  · exact testShiftedRow22
  · exact testShiftedRow23

private theorem testShiftedRow24 : validRow termsShifted tableShifted 24 = true := by decide +kernel
private theorem testShiftedRow25 : validRow termsShifted tableShifted 25 = true := by decide +kernel
private theorem testShiftedRow26 : validRow termsShifted tableShifted 26 = true := by decide +kernel
private theorem testShiftedRow27 : validRow termsShifted tableShifted 27 = true := by decide +kernel
private theorem testShiftedRow28 : validRow termsShifted tableShifted 28 = true := by decide +kernel
private theorem testShiftedRow29 : validRow termsShifted tableShifted 29 = true := by decide +kernel
private theorem testShiftedRow30 : validRow termsShifted tableShifted 30 = true := by decide +kernel
private theorem testShiftedRow31 : validRow termsShifted tableShifted 31 = true := by decide +kernel

theorem readShifted3 :
    every (fun i => validRow termsShifted tableShifted (8*3+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow24
  · exact testShiftedRow25
  · exact testShiftedRow26
  · exact testShiftedRow27
  · exact testShiftedRow28
  · exact testShiftedRow29
  · exact testShiftedRow30
  · exact testShiftedRow31

private theorem testShiftedRow32 : validRow termsShifted tableShifted 32 = true := by decide +kernel
private theorem testShiftedRow33 : validRow termsShifted tableShifted 33 = true := by decide +kernel
private theorem testShiftedRow34 : validRow termsShifted tableShifted 34 = true := by decide +kernel
private theorem testShiftedRow35 : validRow termsShifted tableShifted 35 = true := by decide +kernel
private theorem testShiftedRow36 : validRow termsShifted tableShifted 36 = true := by decide +kernel
private theorem testShiftedRow37 : validRow termsShifted tableShifted 37 = true := by decide +kernel
private theorem testShiftedRow38 : validRow termsShifted tableShifted 38 = true := by decide +kernel
private theorem testShiftedRow39 : validRow termsShifted tableShifted 39 = true := by decide +kernel

theorem readShifted4 :
    every (fun i => validRow termsShifted tableShifted (8*4+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow32
  · exact testShiftedRow33
  · exact testShiftedRow34
  · exact testShiftedRow35
  · exact testShiftedRow36
  · exact testShiftedRow37
  · exact testShiftedRow38
  · exact testShiftedRow39

private theorem testShiftedRow40 : validRow termsShifted tableShifted 40 = true := by decide +kernel
private theorem testShiftedRow41 : validRow termsShifted tableShifted 41 = true := by decide +kernel
private theorem testShiftedRow42 : validRow termsShifted tableShifted 42 = true := by decide +kernel
private theorem testShiftedRow43 : validRow termsShifted tableShifted 43 = true := by decide +kernel
private theorem testShiftedRow44 : validRow termsShifted tableShifted 44 = true := by decide +kernel
private theorem testShiftedRow45 : validRow termsShifted tableShifted 45 = true := by decide +kernel
private theorem testShiftedRow46 : validRow termsShifted tableShifted 46 = true := by decide +kernel
private theorem testShiftedRow47 : validRow termsShifted tableShifted 47 = true := by decide +kernel

theorem readShifted5 :
    every (fun i => validRow termsShifted tableShifted (8*5+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow40
  · exact testShiftedRow41
  · exact testShiftedRow42
  · exact testShiftedRow43
  · exact testShiftedRow44
  · exact testShiftedRow45
  · exact testShiftedRow46
  · exact testShiftedRow47

private theorem testShiftedRow48 : validRow termsShifted tableShifted 48 = true := by decide +kernel
private theorem testShiftedRow49 : validRow termsShifted tableShifted 49 = true := by decide +kernel
private theorem testShiftedRow50 : validRow termsShifted tableShifted 50 = true := by decide +kernel
private theorem testShiftedRow51 : validRow termsShifted tableShifted 51 = true := by decide +kernel
private theorem testShiftedRow52 : validRow termsShifted tableShifted 52 = true := by decide +kernel
private theorem testShiftedRow53 : validRow termsShifted tableShifted 53 = true := by decide +kernel
private theorem testShiftedRow54 : validRow termsShifted tableShifted 54 = true := by decide +kernel
private theorem testShiftedRow55 : validRow termsShifted tableShifted 55 = true := by decide +kernel

theorem readShifted6 :
    every (fun i => validRow termsShifted tableShifted (8*6+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow48
  · exact testShiftedRow49
  · exact testShiftedRow50
  · exact testShiftedRow51
  · exact testShiftedRow52
  · exact testShiftedRow53
  · exact testShiftedRow54
  · exact testShiftedRow55

private theorem testShiftedRow56 : validRow termsShifted tableShifted 56 = true := by decide +kernel
private theorem testShiftedRow57 : validRow termsShifted tableShifted 57 = true := by decide +kernel
private theorem testShiftedRow58 : validRow termsShifted tableShifted 58 = true := by decide +kernel
private theorem testShiftedRow59 : validRow termsShifted tableShifted 59 = true := by decide +kernel
private theorem testShiftedRow60 : validRow termsShifted tableShifted 60 = true := by decide +kernel
private theorem testShiftedRow61 : validRow termsShifted tableShifted 61 = true := by decide +kernel
private theorem testShiftedRow62 : validRow termsShifted tableShifted 62 = true := by decide +kernel
private theorem testShiftedRow63 : validRow termsShifted tableShifted 63 = true := by decide +kernel

theorem readShifted7 :
    every (fun i => validRow termsShifted tableShifted (8*7+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow56
  · exact testShiftedRow57
  · exact testShiftedRow58
  · exact testShiftedRow59
  · exact testShiftedRow60
  · exact testShiftedRow61
  · exact testShiftedRow62
  · exact testShiftedRow63

private theorem testShiftedRow64 : validRow termsShifted tableShifted 64 = true := by decide +kernel
private theorem testShiftedRow65 : validRow termsShifted tableShifted 65 = true := by decide +kernel
private theorem testShiftedRow66 : validRow termsShifted tableShifted 66 = true := by decide +kernel
private theorem testShiftedRow67 : validRow termsShifted tableShifted 67 = true := by decide +kernel
private theorem testShiftedRow68 : validRow termsShifted tableShifted 68 = true := by decide +kernel
private theorem testShiftedRow69 : validRow termsShifted tableShifted 69 = true := by decide +kernel
private theorem testShiftedRow70 : validRow termsShifted tableShifted 70 = true := by decide +kernel
private theorem testShiftedRow71 : validRow termsShifted tableShifted 71 = true := by decide +kernel

theorem readShifted8 :
    every (fun i => validRow termsShifted tableShifted (8*8+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow64
  · exact testShiftedRow65
  · exact testShiftedRow66
  · exact testShiftedRow67
  · exact testShiftedRow68
  · exact testShiftedRow69
  · exact testShiftedRow70
  · exact testShiftedRow71

private theorem testShiftedRow72 : validRow termsShifted tableShifted 72 = true := by decide +kernel
private theorem testShiftedRow73 : validRow termsShifted tableShifted 73 = true := by decide +kernel
private theorem testShiftedRow74 : validRow termsShifted tableShifted 74 = true := by decide +kernel
private theorem testShiftedRow75 : validRow termsShifted tableShifted 75 = true := by decide +kernel
private theorem testShiftedRow76 : validRow termsShifted tableShifted 76 = true := by decide +kernel
private theorem testShiftedRow77 : validRow termsShifted tableShifted 77 = true := by decide +kernel
private theorem testShiftedRow78 : validRow termsShifted tableShifted 78 = true := by decide +kernel
private theorem testShiftedRow79 : validRow termsShifted tableShifted 79 = true := by decide +kernel

theorem readShifted9 :
    every (fun i => validRow termsShifted tableShifted (8*9+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow72
  · exact testShiftedRow73
  · exact testShiftedRow74
  · exact testShiftedRow75
  · exact testShiftedRow76
  · exact testShiftedRow77
  · exact testShiftedRow78
  · exact testShiftedRow79

private theorem testShiftedRow80 : validRow termsShifted tableShifted 80 = true := by decide +kernel
private theorem testShiftedRow81 : validRow termsShifted tableShifted 81 = true := by decide +kernel
private theorem testShiftedRow82 : validRow termsShifted tableShifted 82 = true := by decide +kernel
private theorem testShiftedRow83 : validRow termsShifted tableShifted 83 = true := by decide +kernel
private theorem testShiftedRow84 : validRow termsShifted tableShifted 84 = true := by decide +kernel
private theorem testShiftedRow85 : validRow termsShifted tableShifted 85 = true := by decide +kernel
private theorem testShiftedRow86 : validRow termsShifted tableShifted 86 = true := by decide +kernel
private theorem testShiftedRow87 : validRow termsShifted tableShifted 87 = true := by decide +kernel

theorem readShifted10 :
    every (fun i => validRow termsShifted tableShifted (8*10+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow80
  · exact testShiftedRow81
  · exact testShiftedRow82
  · exact testShiftedRow83
  · exact testShiftedRow84
  · exact testShiftedRow85
  · exact testShiftedRow86
  · exact testShiftedRow87

private theorem testShiftedRow88 : validRow termsShifted tableShifted 88 = true := by decide +kernel
private theorem testShiftedRow89 : validRow termsShifted tableShifted 89 = true := by decide +kernel
private theorem testShiftedRow90 : validRow termsShifted tableShifted 90 = true := by decide +kernel
private theorem testShiftedRow91 : validRow termsShifted tableShifted 91 = true := by decide +kernel
private theorem testShiftedRow92 : validRow termsShifted tableShifted 92 = true := by decide +kernel
private theorem testShiftedRow93 : validRow termsShifted tableShifted 93 = true := by decide +kernel
private theorem testShiftedRow94 : validRow termsShifted tableShifted 94 = true := by decide +kernel
private theorem testShiftedRow95 : validRow termsShifted tableShifted 95 = true := by decide +kernel

theorem readShifted11 :
    every (fun i => validRow termsShifted tableShifted (8*11+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow88
  · exact testShiftedRow89
  · exact testShiftedRow90
  · exact testShiftedRow91
  · exact testShiftedRow92
  · exact testShiftedRow93
  · exact testShiftedRow94
  · exact testShiftedRow95

private theorem testShiftedRow96 : validRow termsShifted tableShifted 96 = true := by decide +kernel
private theorem testShiftedRow97 : validRow termsShifted tableShifted 97 = true := by decide +kernel
private theorem testShiftedRow98 : validRow termsShifted tableShifted 98 = true := by decide +kernel
private theorem testShiftedRow99 : validRow termsShifted tableShifted 99 = true := by decide +kernel
private theorem testShiftedRow100 : validRow termsShifted tableShifted 100 = true := by decide +kernel
private theorem testShiftedRow101 : validRow termsShifted tableShifted 101 = true := by decide +kernel
private theorem testShiftedRow102 : validRow termsShifted tableShifted 102 = true := by decide +kernel
private theorem testShiftedRow103 : validRow termsShifted tableShifted 103 = true := by decide +kernel

theorem readShifted12 :
    every (fun i => validRow termsShifted tableShifted (8*12+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow96
  · exact testShiftedRow97
  · exact testShiftedRow98
  · exact testShiftedRow99
  · exact testShiftedRow100
  · exact testShiftedRow101
  · exact testShiftedRow102
  · exact testShiftedRow103

private theorem testShiftedRow104 : validRow termsShifted tableShifted 104 = true := by decide +kernel
private theorem testShiftedRow105 : validRow termsShifted tableShifted 105 = true := by decide +kernel
private theorem testShiftedRow106 : validRow termsShifted tableShifted 106 = true := by decide +kernel
private theorem testShiftedRow107 : validRow termsShifted tableShifted 107 = true := by decide +kernel
private theorem testShiftedRow108 : validRow termsShifted tableShifted 108 = true := by decide +kernel
private theorem testShiftedRow109 : validRow termsShifted tableShifted 109 = true := by decide +kernel
private theorem testShiftedRow110 : validRow termsShifted tableShifted 110 = true := by decide +kernel
private theorem testShiftedRow111 : validRow termsShifted tableShifted 111 = true := by decide +kernel

theorem readShifted13 :
    every (fun i => validRow termsShifted tableShifted (8*13+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow104
  · exact testShiftedRow105
  · exact testShiftedRow106
  · exact testShiftedRow107
  · exact testShiftedRow108
  · exact testShiftedRow109
  · exact testShiftedRow110
  · exact testShiftedRow111

private theorem testShiftedRow112 : validRow termsShifted tableShifted 112 = true := by decide +kernel
private theorem testShiftedRow113 : validRow termsShifted tableShifted 113 = true := by decide +kernel
private theorem testShiftedRow114 : validRow termsShifted tableShifted 114 = true := by decide +kernel
private theorem testShiftedRow115 : validRow termsShifted tableShifted 115 = true := by decide +kernel
private theorem testShiftedRow116 : validRow termsShifted tableShifted 116 = true := by decide +kernel
private theorem testShiftedRow117 : validRow termsShifted tableShifted 117 = true := by decide +kernel
private theorem testShiftedRow118 : validRow termsShifted tableShifted 118 = true := by decide +kernel
private theorem testShiftedRow119 : validRow termsShifted tableShifted 119 = true := by decide +kernel

theorem readShifted14 :
    every (fun i => validRow termsShifted tableShifted (8*14+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow112
  · exact testShiftedRow113
  · exact testShiftedRow114
  · exact testShiftedRow115
  · exact testShiftedRow116
  · exact testShiftedRow117
  · exact testShiftedRow118
  · exact testShiftedRow119

private theorem testShiftedRow120 : validRow termsShifted tableShifted 120 = true := by decide +kernel
private theorem testShiftedRow121 : validRow termsShifted tableShifted 121 = true := by decide +kernel
private theorem testShiftedRow122 : validRow termsShifted tableShifted 122 = true := by decide +kernel
private theorem testShiftedRow123 : validRow termsShifted tableShifted 123 = true := by decide +kernel
private theorem testShiftedRow124 : validRow termsShifted tableShifted 124 = true := by decide +kernel
private theorem testShiftedRow125 : validRow termsShifted tableShifted 125 = true := by decide +kernel
private theorem testShiftedRow126 : validRow termsShifted tableShifted 126 = true := by decide +kernel
private theorem testShiftedRow127 : validRow termsShifted tableShifted 127 = true := by decide +kernel

theorem readShifted15 :
    every (fun i => validRow termsShifted tableShifted (8*15+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow120
  · exact testShiftedRow121
  · exact testShiftedRow122
  · exact testShiftedRow123
  · exact testShiftedRow124
  · exact testShiftedRow125
  · exact testShiftedRow126
  · exact testShiftedRow127

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
