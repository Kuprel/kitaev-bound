import Kitaev.Stages.StripBase0
import Kitaev.Stages.StripBase1
import Kitaev.Stages.StripBase2
import Kitaev.Stages.StripBase3

/-! Checking all 512 rows of the local operator. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

theorem rowsBase : every (validRow termsBase tableBase) 512 = true := by
  have h (k : ℕ) (hk : k < 64) :
      every (fun i => validRow termsBase tableBase (8*k+i)) 8 = true := by
    interval_cases k
    · exact readBase0
    · exact readBase1
    · exact readBase2
    · exact readBase3
    · exact readBase4
    · exact readBase5
    · exact readBase6
    · exact readBase7
    · exact readBase8
    · exact readBase9
    · exact readBase10
    · exact readBase11
    · exact readBase12
    · exact readBase13
    · exact readBase14
    · exact readBase15
    · exact readBase16
    · exact readBase17
    · exact readBase18
    · exact readBase19
    · exact readBase20
    · exact readBase21
    · exact readBase22
    · exact readBase23
    · exact readBase24
    · exact readBase25
    · exact readBase26
    · exact readBase27
    · exact readBase28
    · exact readBase29
    · exact readBase30
    · exact readBase31
    · exact readBase32
    · exact readBase33
    · exact readBase34
    · exact readBase35
    · exact readBase36
    · exact readBase37
    · exact readBase38
    · exact readBase39
    · exact readBase40
    · exact readBase41
    · exact readBase42
    · exact readBase43
    · exact readBase44
    · exact readBase45
    · exact readBase46
    · exact readBase47
    · exact readBase48
    · exact readBase49
    · exact readBase50
    · exact readBase51
    · exact readBase52
    · exact readBase53
    · exact readBase54
    · exact readBase55
    · exact readBase56
    · exact readBase57
    · exact readBase58
    · exact readBase59
    · exact readBase60
    · exact readBase61
    · exact readBase62
    · exact readBase63
  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/8) (by omega)) (i%8) (by omega)
  rwa [Nat.div_add_mod] at t

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
