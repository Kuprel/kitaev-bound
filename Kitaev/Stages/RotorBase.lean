import Kitaev.Stages.RotorBaseData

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

private def testRowBase := testBase.agrees 7 tableBase

private theorem rowBase0 :
    every (fun j => testRowBase (16*0+j)) 16 = true := by decide +kernel
private theorem rowBase1 :
    every (fun j => testRowBase (16*1+j)) 16 = true := by decide +kernel
private theorem rowBase2 :
    every (fun j => testRowBase (16*2+j)) 16 = true := by decide +kernel
private theorem rowBase3 :
    every (fun j => testRowBase (16*3+j)) 16 = true := by decide +kernel
private theorem rowBase4 :
    every (fun j => testRowBase (16*4+j)) 16 = true := by decide +kernel
private theorem rowBase5 :
    every (fun j => testRowBase (16*5+j)) 16 = true := by decide +kernel
private theorem rowBase6 :
    every (fun j => testRowBase (16*6+j)) 16 = true := by decide +kernel
private theorem rowBase7 :
    every (fun j => testRowBase (16*7+j)) 16 = true := by decide +kernel

private theorem rBase :
    every (testBase.agrees 7 tableBase) 128 = true := by
  have h (k : ℕ) (hk : k < 8) : every (fun j => testRowBase (16*k+j)) 16 = true := by
    interval_cases k
    · exact rowBase0
    · exact rowBase1
    · exact rowBase2
    · exact rowBase3
    · exact rowBase4
    · exact rowBase5
    · exact rowBase6
    · exact rowBase7

  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/16) (by omega)) (i%16) (by omega)
  rwa [Nat.div_add_mod] at t

theorem positiveBase {N : ℕ} [NeZero N] (hu : 7 ≤ N) : 0 ≤ testBase.op N 0 :=
  positive hu widthBase (massBase.trans (by decide)) (by decide) rBase gBase

end Formula
end Theory.KitaevStrict.JW.Stages.Rotor
