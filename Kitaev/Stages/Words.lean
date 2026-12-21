import Kitaev.Stages.RowCheck

/-!
# A sum of signed bit permutations

Store a nine-bit flip mask, a nine-bit sign mask, the sign of the
coefficient and its magnitude in an integer. Each word contributes a
single nonzero entry to the packed row. The mask convention and the
packing are proved correct independently of the generated data.
-/
set_option autoImplicit false
namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
open KitaevPacking KitaevCheck
open scoped MatrixOrder

inductive Series
  | tip (z : ℕ)
  | join (x y : Series)

open Series

def value (z i : ℕ) : ℤ :=
  let x := ((z >>> 9) &&& 511) ^^^ i
  let a := (z >>> 19) <<< (64*x)
  if ((7877703466965951741784356862959128443265788382021580589009765834561689170293574700951863729220303088751879007905492507289381878411509378061636115163081110 >>> (i &&& z &&& 511)) ^^^ (z >>> 18)) &&& 1 == 0 then Int.ofNat a else -Int.ofNat a

def readRow (i : ℕ) : Series → ℤ
  | tip k => value k i
  | join x y => readRow i x + readRow i y


def validRow (x : Series) (M : Pin.Table) (i : ℕ) := readRow i x == pack (M i) 512

end Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
