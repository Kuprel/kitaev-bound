import Kitaev.Stages.Collect

/-!
Construct the sparse sum of signed bit permutations from the local formula.
The output is a literal tree. The existing kernel proofs still compare every
coefficient with the expansion and check every matrix row.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
open Lean

private def packTerm (k : Nat) (c : Int) : Nat :=
  k + (if c < 0 then 2^18 else 0) + c.natAbs * 2^19

private def gather (t : Tree) (k step : Nat) (a : Array Nat) : Array Nat :=
  match t with
  | .unit c => if c == 0 then a else a.push (packTerm k c)
  | .fork x y =>
    let a' := gather x k (2*step) a
    gather y (k+step) (2*step) a'

/-- Keep the trees balanced so kernel reduction has logarithmic recursion depth. -/
def quoteSeries (p : Poly) : Expr := Id.run do
  let a := (gather (collect p) 0 1 #[]).qsort fun x y => x % 2^18 < y % 2^18
  let tip (n : Nat) := mkApp (mkConst ``Series.tip) (mkRawNatLit n)
  let rec build (i n : Nat) : Nat → Expr
    | 0 => tip (a[i]?.getD 0)
    | fuel+1 =>
      if n ≤ 1 then tip (a[i]?.getD 0)
      else mkApp2 (mkConst ``Series.join) (build i (n/2) fuel) (build (i+n/2) (n-n/2) fuel)
  return build 0 a.size (a.size.log2+1)

end Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
