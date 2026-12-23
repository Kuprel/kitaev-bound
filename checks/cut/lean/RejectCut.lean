import Kitaev.Cut.Final
import Kitaev.Cut.Range
import W062Data
import W000Data
import N062Data
import N000Data
import TableConstants
import Table0
import Table1
import Table8

/-! Regression tests. The generated files prove that the certificates and tables pass.
Here one number is changed at a time, and the same tests must fail. -/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut

section Matrices
open Cert

-- A larger coupling.
example : chk 320 (2^7) {W062 with u := 32}.bFlat 0 219 41 = false := by decide +kernel
-- No loss per site.
example : chk 320 (2^7) {W062 with d0 := 0}.bFlat 0 219 41 = false := by decide +kernel
-- A higher bound far from every run of empty sites.
example : chk 320 (2^7) ({W062 with E := W062.E + 2^36}.bSeg 0 0) 0 220 40 = false := by
  decide +kernel
-- Smaller constants at the two kinds of right end.
example : chk 320 (2^6) {W062 with c := W062.c - 2^36}.cRight 0 226 25 = false := by
  decide +kernel
example : chk 320 (2^6) {W062 with c' := W062.c' - 2^36}.cHard 0 238 23 = false := by
  decide +kernel
-- Stored matrices replaced by zero.
example : chk 256 52 ({W062 with P := fun _ _ _ => 0}.tFlat 0) 68 108 53 = false := by
  decide +kernel
-- Smaller constants in the noise certificate.
example : chk 320 (2^6) {N062 with νq := N062.νq - 2^36}.bot 0 193 37 = false := by
  decide +kernel
example : chk 192 (2^6) {N062 with c1 := N062.c1 - 2^36}.sl 0 89 31 = false := by
  decide +kernel
-- The two tensors interchanged.
example : rowsB 13 6 256 17 320 97 W062Lc W062Rc W062Uc W062LL W062RR W062E1 W062E2 = false := by
  decide +kernel
-- Couplings too far apart.
example : ¬ PairW W062.num W000.num := by decide +kernel
example : ¬ PairN N062.num N000.num := by decide +kernel

end Matrices

section Steps
open Pack BaseTab Tables

/-- All 200 entries of every row larger by one unit, `2^(-17)`. -/
private def raise (table : Code) : Code := fun i => Nat.add (table i) ones

-- One unit more is too much for the first table and for both halves of a doubling step.
example : every (cellOK (raise VC0) rowA rowB rowL 518239719505 3316963533 175297368
    1262406807359 0) 200 = false := by decide +kernel
example : every (right ones high 168 516 161450702 319162 VC0 (raise WC0) 20) 200 = false := by
  decide +kernel
example : every (left ones high 62 304 625468188 920440 VC0 WR0 (raise VR1) 20) 200 = false := by
  decide +kernel
-- Rows and columns of different tables, and entries out of range.
example : every (turn (raise VR0) VC0 0) 200 = false := by decide +kernel
example : small mask (Nat.add (VR0 0) (Nat.pow 2 17)) = false := by decide +kernel
example : small mask (Nat.pow 2 6400) = false := by decide +kernel
-- The closed bound with a constant larger by one unit.
example : fitOK VC8 3682 195 61 = true := by decide +kernel
example : fitOK VC8 3683 195 61 = false := by decide +kernel

end Steps
end Theory.KitaevCut
