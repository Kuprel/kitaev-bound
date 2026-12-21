import Kitaev.Stages.StripShifted0
import Kitaev.Stages.StripShifted1
import Kitaev.Stages.StripShifted2
import Kitaev.Stages.StripShifted3

/-! Checking all 512 rows of the local operator. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

theorem rowsShifted : every (validRow termsShifted tableShifted) 512 = true := by
  have h (k : ℕ) (hk : k < 64) :
      every (fun i => validRow termsShifted tableShifted (8*k+i)) 8 = true := by
    interval_cases k
    · exact readShifted0
    · exact readShifted1
    · exact readShifted2
    · exact readShifted3
    · exact readShifted4
    · exact readShifted5
    · exact readShifted6
    · exact readShifted7
    · exact readShifted8
    · exact readShifted9
    · exact readShifted10
    · exact readShifted11
    · exact readShifted12
    · exact readShifted13
    · exact readShifted14
    · exact readShifted15
    · exact readShifted16
    · exact readShifted17
    · exact readShifted18
    · exact readShifted19
    · exact readShifted20
    · exact readShifted21
    · exact readShifted22
    · exact readShifted23
    · exact readShifted24
    · exact readShifted25
    · exact readShifted26
    · exact readShifted27
    · exact readShifted28
    · exact readShifted29
    · exact readShifted30
    · exact readShifted31
    · exact readShifted32
    · exact readShifted33
    · exact readShifted34
    · exact readShifted35
    · exact readShifted36
    · exact readShifted37
    · exact readShifted38
    · exact readShifted39
    · exact readShifted40
    · exact readShifted41
    · exact readShifted42
    · exact readShifted43
    · exact readShifted44
    · exact readShifted45
    · exact readShifted46
    · exact readShifted47
    · exact readShifted48
    · exact readShifted49
    · exact readShifted50
    · exact readShifted51
    · exact readShifted52
    · exact readShifted53
    · exact readShifted54
    · exact readShifted55
    · exact readShifted56
    · exact readShifted57
    · exact readShifted58
    · exact readShifted59
    · exact readShifted60
    · exact readShifted61
    · exact readShifted62
    · exact readShifted63
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/8) (by omega)) (i%8) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
