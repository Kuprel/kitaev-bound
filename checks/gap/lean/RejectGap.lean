import Kitaev.Gap.Final
import Kitaev.Gap.Nodes
import W0620Data
import N0000Data
import N0620Data
import R0620Data
import I0620Data
import GapTableConstants
import GapTable0
import GapTable1
import GapTable12

/-! Regression tests. The generated files prove that the certificates and tables pass.
Here one number is changed at a time, and the same tests must fail. -/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevGap

section Matrices
open LCert KitaevCut.Cert

-- A larger coupling.
example : chk 320 (2^6) ({W0620 with u := 32}.bFlat 0 0) 0 232 37 = false := by decide +kernel
-- No loss per site.
example : chk 320 (2^6) ({W0620 with d0 := 0}.bFlat 0 0) 0 232 37 = false := by decide +kernel
-- A higher bound far from every run of empty sites.
example : chk 320 (2^6) ({W0620 with E := W0620.E + 2^36}.bSeg 0 0 0 0) 0 232 37 = false := by
  decide +kernel
-- Smaller constants at the two kinds of right end.
example : chk 320 (2^6) ({W0620 with c := W0620.c - 2^36}.cRight 0) 0 235 25 = false := by
  decide +kernel
example : chk 320 (2^6) {W0620 with c' := W0620.c' - 2^36}.cHard 0 235 36 = false := by
  decide +kernel
-- Stored matrices replaced by zero.
example : chk 256 36 ({W0620 with P := fun _ _ _ => 0}.tFlat 0 0 0) 83 120 59 = false := by
  decide +kernel
-- Smaller constants in the noise certificate.
example : chk 320 (2^5) ({N0620 with νq := N0620.νq - 2^36}.bBot 0 0) 0 193 37 = false := by
  decide +kernel
example : chk 320 (2^5) ({N0620 with c1 := N0620.c1 - 2^36}.sLeft 0 0) 0 82 38 = false := by
  decide +kernel
-- A smaller loss and more runs than the certificates for rings allow.
example : chk 320 (2^6) {R0620 with νq := R0620.νq - 2^36}.bot 0 190 42 = false := by
  decide +kernel
example : chk 320 (2^6) {I0620 with θ := I0620.θ + 2^36}.bot 0 186 45 = false := by
  decide +kernel
-- The two tensors interchanged.
example : rowsLB 10 18 (5+2) 256 17 320 97 W0620Lc W0620Rc W0620Uc W0620RR W0620LL W0620RL
    W0620LX W0620E1 W0620E2 = false := by decide +kernel
-- Couplings too far apart.
example : ¬ NumN.OK N0000.num N0620.num N0000.e N0620.e fun i j =>
    ![![87755, 3880], ![287925, 8675], ![1052512, 45274]] i j / 10^6 := by decide +kernel

end Matrices

section Steps
open BaseTab KitaevCut KitaevCut.Pack Tables

/-- All 200 entries of every row larger by one unit, `2^(-17)`. -/
private def raise (table : Code) : Code := fun i => Nat.add (table i) ones

-- One unit more is too much for the first table and for both halves of a doubling step.
example : every (cellOK (raise VC0) rowA rowB rowL 513518417523 3004415523 100187499
    1276074953167 20) 200 = false := by decide +kernel
example : every (right ones high 159 524 106916301 335980 VC0 (raise WC0) 20) 200 = false := by
  decide +kernel
example : every (left ones high 66 250 687199388 1477469 VC0 WR0 (raise VR1) 20) 200 = false := by
  decide +kernel
-- Rows and columns of different tables, and entries out of range.
example : every (turn (raise VR0) VC0 0) 200 = false := by decide +kernel
example : small mask (Nat.add (VR0 0) (Nat.pow 2 17)) = false := by decide +kernel
example : small mask (Nat.pow 2 6400) = false := by decide +kernel
-- The closed bound with a constant larger by one unit.
example : fitOK VC12 6943 192 57 = true := by decide +kernel
example : fitOK VC12 6944 192 57 = false := by decide +kernel

end Steps
end Theory.KitaevGap
