import Kitaev.Stages.AngleData

/-! Checking the square of the six-site operator. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem block0 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*0+j)) 4 = true := by decide +kernel

private theorem block1 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*1+j)) 4 = true := by decide +kernel

private theorem block2 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*2+j)) 4 = true := by decide +kernel

private theorem block3 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*3+j)) 4 = true := by decide +kernel

private theorem block4 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*4+j)) 4 = true := by decide +kernel

private theorem block5 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*5+j)) 4 = true := by decide +kernel

private theorem block6 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*6+j)) 4 = true := by decide +kernel

private theorem block7 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*7+j)) 4 = true := by decide +kernel

private theorem block8 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*8+j)) 4 = true := by decide +kernel

private theorem block9 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*9+j)) 4 = true := by decide +kernel

private theorem block10 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*10+j)) 4 = true := by decide +kernel

private theorem block11 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*11+j)) 4 = true := by decide +kernel

private theorem block12 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*12+j)) 4 = true := by decide +kernel

private theorem block13 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*13+j)) 4 = true := by decide +kernel

private theorem block14 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*14+j)) 4 = true := by decide +kernel

private theorem block15 :
    every (fun j => squareAngle.agrees 6 angleTable.entry (4*15+j)) 4 = true := by decide +kernel

private theorem rows : every (squareAngle.agrees 6 angleTable.entry) 64 = true := by
  have h (k : ℕ) (hk : k < 16) :
      every (fun j => squareAngle.agrees 6 angleTable.entry (4*k+j)) 4 = true := by
    interval_cases k
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15

  rw [every_eq]
  intro i hi
  have t := every_eq.mp (h (i/4) (by omega)) (i%4) (by omega)
  rwa [Nat.div_add_mod] at t

theorem angle_positive {N : ℕ} [NeZero N] (hN : 6 ≤ N) : 0 ≤ squareAngle.op N 0 :=
  positive (G:=angleGram) hN (by decide +kernel) (by decide +kernel)
    (by decide) rows (by decide +kernel)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
