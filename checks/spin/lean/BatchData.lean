import Lean
import Batch

namespace Theory.KitaevBatch.Data
open Lean

private def unwrap (a : ByteArray) (base : Nat) (rev : Bool) : Nat → Nat × Nat
  | 0 =>
    let i := 9 * base
    let mutDigit := (a.get! i).toNat ||| ((a.get! (i+1)).toNat <<< 8) |||
      ((a.get! (i+2)).toNat <<< 16) ||| ((a.get! (i+3)).toNat <<< 24) |||
      ((a.get! (i+4)).toNat <<< 32) ||| ((a.get! (i+5)).toNat <<< 40) |||
      ((a.get! (i+6)).toNat <<< 48) ||| ((a.get! (i+7)).toNat <<< 56) |||
      ((a.get! (i+8)).toNat <<< 64)
    (mutDigit, if rev then mutDigit else 0)
  | h+1 =>
    let (x, y) := unwrap a base rev h
    let (u, v) := unwrap a (base+2^h) rev h
    let k := 160*2^h
    (x ||| (u <<< k), v ||| (y <<< k))

def branch {α : Type} (n : Nat) (a b : Nat → α) (i : Nat) : α :=
  cond (Nat.ble i n) (a i) (b i)

def table (ty : Expr) (xs : Array Expr) : Expr :=
  let rec tree (lo : Nat) : Nat → Expr
    | 0 => mkLambda `i .default (mkConst ``Nat) (xs[lo]?.getD xs[0]!)
    | k+1 =>
      let mid := lo + 2^k
      mkApp4 (mkConst ``branch) ty (mkRawNatLit (mid-1)) (tree lo k) (tree mid k)
  tree 0 (xs.size-1).log2.succ

def columns (xs : Array Expr) : Expr :=
  let rec tree (lo : Nat) : Nat → Expr
    | 0 => mkApp (mkConst ``Columns.one) xs[lo]!
    | k+1 =>
      mkApp2 (mkConst ``Columns.pair) (tree lo k) (tree (lo+2^k) k)
  tree 0 xs.size.log2

def read (path : String) (d : Nat) (cols : Bool) : IO Expr := do
  let a ← IO.FS.readBinFile path
  unless d > 1 && 2^d.log2 == d && a.size == d*d*9 do
    throw (IO.userError s!"Invalid data size in {path}")
  let mut xs := #[]
  for i in [:d] do
    let u := (unwrap a (i*d) false d.log2).1
    xs := xs.push (mkRawNatLit u)
  return if cols then columns xs else table (mkConst ``Nat) xs

def layout (m : Nat) : Expr := Id.run do
  let d := 2^m
  let mut par := #[]
  let mut tog := #[]
  let mut rot := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Move)
  let linear (s : Nat) (g : Nat → Nat) : Expr := Id.run do
    let mut a := 0
    let mut b := 0
    let mut c := 0
    for j in [:d] do
      let bit := mask <<< (160*j)
      if g j > j then a := a ||| bit
      else if g j < j then b := b ||| bit
      else c := c ||| bit
    return mkApp4 (mkConst ``Move.mk) (mkRawNatLit s) (mkRawNatLit a) (mkRawNatLit b) (mkRawNatLit c)
  for k in [:m+1] do
    let mut y := 0
    let mut z := 0
    for j in [:d] do
      let bit := mask <<< (160*j)
      if phase k j = 1 then y := y ||| bit else z := z ||| bit
    par := par.push (mkApp2 (mkConst ``Filter.mk) (mkRawNatLit y) (mkRawNatLit z))
    if k < m then
      tog := tog.push (linear (2^k) (turn k))
    if k+1 < m then
      let l := m-2-k
      let move := linear (2^l) fun j =>
        if j.testBit l == j.testBit (l+1) then j else j ^^^ (3 <<< l)
      rot := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Move) move rot
  return mkApp3 (mkConst ``Layout.mk) (table (mkConst ``Filter) par)
    (table (mkConst ``Move) tog) rot

end Theory.KitaevBatch.Data
