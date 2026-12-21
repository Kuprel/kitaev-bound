import Kitaev.Stages.RotorShiftedData

/-!
# Checking the local polynomial on all 128 rows
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor
namespace Formula
open KitaevPacking KitaevCheck
open scoped MatrixOrder

private def testRowShifted := testShifted.agrees 7 tableShifted

private theorem rowShifted0 :
    every (fun j => testRowShifted (16*0+j)) 16 = true := by decide +kernel
private theorem rowShifted1 :
    every (fun j => testRowShifted (16*1+j)) 16 = true := by decide +kernel
private theorem rowShifted2 :
    every (fun j => testRowShifted (16*2+j)) 16 = true := by decide +kernel
private theorem rowShifted3 :
    every (fun j => testRowShifted (16*3+j)) 16 = true := by decide +kernel
private theorem rowShifted4 :
    every (fun j => testRowShifted (16*4+j)) 16 = true := by decide +kernel
private theorem rowShifted5 :
    every (fun j => testRowShifted (16*5+j)) 16 = true := by decide +kernel
private theorem rowShifted6 :
    every (fun j => testRowShifted (16*6+j)) 16 = true := by decide +kernel
private theorem rowShifted7 :
    every (fun j => testRowShifted (16*7+j)) 16 = true := by decide +kernel

private theorem rShifted :
    every (testShifted.agrees 7 tableShifted) 128 = true := by
  have h (k : ℕ) (hk : k < 8) : every (fun j => testRowShifted (16*k+j)) 16 = true := by
    interval_cases k
    · exact rowShifted0
    · exact rowShifted1
    · exact rowShifted2
    · exact rowShifted3
    · exact rowShifted4
    · exact rowShifted5
    · exact rowShifted6
    · exact rowShifted7

  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

theorem positiveShifted {N : ℕ} [NeZero N] (hu : 7 ≤ N) : 0 ≤ testShifted.op N 0 :=
  positive hu widthShifted (massShifted.trans (by decide)) (by decide) rShifted gShifted

end Formula
end Theory.KitaevStrict.JW.Stages.Rotor
