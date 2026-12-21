import Kitaev.Packing

/-!
# Elaboration of padded Gram factors

The extra vacuum coordinate gives 129 rows. The tree needs the
ceiling of log base two of the row count. An unused leaf uses the
zero row. As with the other row literals the entire expanded data
must pass the kernel checks.
-/

set_option autoImplicit false

namespace Theory.KitaevPacking.Padded
open Lean

private def expand (d x : ℕ) (rev : Bool) : ℕ := Id.run do
  let mut digits := x >>> d
  let mut row := 0
  for j in [:d] do
    let mut e := bias
    if x.testBit j then
      e := digits % (2*bias)
      digits := digits >>> 52
    let k := if rev then d-1-j else j
    row := row ||| (e <<< (116*k))
  return row

/-- A balanced tree of boolean conditionals indexed by the row number. -/
def code (xs : Array ℕ) (rev := false) : Expr :=
  let ty := mkConst ``Nat
  let rec tree (start : ℕ) : ℕ → Expr
    | 0 => mkRawNatLit (expand xs.size (xs[start]?.getD 0) rev)
    | h+1 =>
      let mid := start + 2^h
      let cond := mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
      mkApp4 (mkConst ``_root_.cond [.succ .zero]) ty cond (tree start h) (tree mid h)
  mkLambda `i .default ty (tree 0 ((xs.size-1).log2+1))

def rows (xs : Array ℕ) : Expr :=
  mkApp2 (mkConst ``Rows.mk) (code xs) (code xs true)

end Theory.KitaevPacking.Padded
