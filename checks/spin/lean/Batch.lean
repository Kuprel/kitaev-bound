/-!
# Integer row checks in base 2^160

One natural number stores a whole row, with a bias in each field.
Each column of the Gram factor contributes one scalar times a vector.
The test makes no assumption about how the columns were found.
-/

set_option autoImplicit false
namespace Theory.KitaevBatch

abbrev Code := Nat → Nat
def bias : Nat := 2361183241434822606848
def tol : Nat := 1180591620717411303424
def scale : Int := 72057594037927936
def reserve : Int := 134217728
def radix : Nat := 1461501637330902918203684832716283019655932542976
def mask : Nat := 1461501637330902918203684832716283019655932542975
def powR (d : Nat) : Nat := 1 <<< (160*d)
def ones (d : Nat) : Nat := (powR d - 1) / mask
def field (x i : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 160 i)) mask
def fits (d b x : Nat) : Bool := (x &&& ((2*b-1)*ones d)) == x
def decode (d x : Nat) : Int := (x : Int) - (bias * ones d : Nat)
def val (x i : Nat) : Int := (field x i : Int) - bias
def near (d : Nat) (x : Int) : Bool :=
  let y := x + (tol * ones d : Nat)
  decide (0 ≤ y) && fits d tol y.toNat

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

def sg (i : Nat) : Int := if i % 2 = 0 then 1 else -1
def phase : Nat → Nat → Int
  | 0, _ => 1
  | n+1, i => sg i * phase n (i/2)

def flip (i : Nat) := 2*(i/2) + (1-i%2)
def turn : Nat → Nat → Nat
  | 0, i => flip i
  | k+1, i => 2 * turn k (i/2) + i%2
def times (t : Int) (k i : Nat) : Int :=
  (100000-t)*phase k i + (if k = 0 then 0 else t*phase (k-1) i)

def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumI f n + f n

/-- Each movement copies a field from an offset or the same position. -/
structure Move where
  step : Nat
  more : Nat
  less : Nat
  same : Nat

def Move.eval (a : Move) (x : Nat) : Nat :=
  ((x >>> (160*a.step)) &&& a.more) ||| ((x <<< (160*a.step)) &&& a.less) |||
    (x &&& a.same)

def Move.src (a : Move) (j : Nat) : Nat :=
  if field a.more j = mask then j + a.step
  else if field a.less j = mask then j - a.step else j

def Move.ok (a : Move) (d j : Nat) : Bool :=
  decide (a.more < powR d) && decide (a.less < powR d) && decide (a.same < powR d) &&
  decide (a.src j < d) &&
    ((field a.more j == mask && field a.less j == 0 && field a.same j == 0) ||
     (field a.more j == 0 && field a.less j == mask && field a.same j == 0 &&
        decide (a.step ≤ j)) ||
     (field a.more j == 0 && field a.less j == 0 && field a.same j == mask))

structure Filter where
  yes : Nat
  no : Nat

def Filter.ok (a : Filter) (j : Nat) (p : Bool) : Bool :=
  (field a.yes j == if p then mask else 0) && (field a.no j == if p then 0 else mask)
def Filter.choose (a : Filter) (p : Bool) : Nat := if p then a.yes else a.no

structure Layout where
  par : Nat → Filter
  toggles : Nat → Move
  rotate : List Move

def route : List Move → Nat → Nat
  | [], x => x
  | a::l, x => a.eval (route l x)

def routeOK (d : Nat) : List Move → Nat → Nat → Bool
  | [], j, k => j == k
  | a::l, j, k => a.ok d j && routeOK d l (a.src j) k

def layoutTest (m : Nat) (p : Layout) : Bool :=
  (every (fun k => every (fun j => (p.par k).ok j (phase k j == 1)) (2^m)) (m+1)) &&
  (every (fun k => every (fun j =>
    (p.toggles k).ok (2^m) j && ((p.toggles k).src j == turn k j)) (2^m)) m) &&
  every (fun j => routeOK (2^m) p.rotate j (j/2+j%2*2^(m-1))) (2^m)

def selected (d x s : Nat) : Int :=
  ((x &&& s : Nat) : Int) - ((bias * ones d &&& s : Nat) : Int)

def repeated (m x : Nat) : Nat := x * (powR (2^(m-1)) + 1)
def repeatRow (m : Nat) (b : Code) (i : Nat) : Nat := repeated m (b (i % 2^(m-1)))
def stretched (m : Nat) (p : Layout) (b : Code) (i : Nat) : Nat :=
  route p.rotate (repeated m (b (i/2)))

def signed (m : Nat) (p : Layout) (k x : Nat) : Int :=
  selected (2^m) x (p.par k).yes - selected (2^m) x (p.par k).no

def rightTerm (m : Nat) (p : Layout) (t : Int) (k x : Nat) : Int :=
  (100000-t) * signed m p k x + if k = 0 then 0 else t * signed m p (k-1) x

structure Witness where
  d : Code
  s : Code

def witnessRow (m : Nat) (p : Layout) (w : Witness) (i : Nat) : Bool :=
  let h := 2^(m-1)
  let d := 2^m
  let same := (p.par m).choose (phase m i == 1)
  let perm := p.toggles 0
  fits d bias (w.d i) && fits h bias (w.s (i%h)) &&
    (selected d (w.d i) same == 0) &&
    (decode d (w.d (flip i)) + decode d (perm.eval (w.d i)) ==
      selected d (repeatRow m w.s (flip i)) same +
      selected d (perm.eval (repeatRow m w.s i)) same)

/-- A balanced tree of columns. Only its sum operation is used in the inner loop. -/
inductive Columns where
  | one : Nat → Columns
  | pair : Columns → Columns → Columns

noncomputable def Columns.fold (a : Columns) (f : Nat → Nat) : Nat :=
  @Columns.rec (fun _ => Nat) f (fun _ _ x y => Nat.add x y) a

noncomputable def Columns.valid (a : Columns) (d : Nat) : Bool :=
  a.fold (fun _ => 1) == d && a.fold (fun x => if fits d bias x then 0 else 1) == 0

noncomputable def product (d : Nat) (a : Columns) (i : Nat) : Int :=
  let rowSum := a.fold (fun x => x)
  let v := a.fold (fun x => Nat.mul (field x i) x)
  (v : Int) - ((bias * (rowSum + field rowSum i * ones d) : Nat) : Int) +
    ((d*bias*bias*ones d : Nat) : Int)

structure Endpoint where
  b : Code
  g : Columns

def terms (m : Nat) (p : Layout) (w : Witness) (a : Endpoint) (t : Int) (i : Nat) : Int :=
  let d := 2^m
  let same := (p.par m).choose (phase m i == 1)
  let first := (p.par 1).choose (sg i == 1)
  let x := w.d i
  let left := sumI (fun k => times t k i * decode d (w.d (turn k i))) m +
     times t m i * decode d x
  let right := sumI (fun k => rightTerm m p t k ((p.toggles k).eval x)) m +
     rightTerm m p t m x
  let border := selected d (repeatRow m a.b i) same - selected d (stretched m p a.b i) first
  let extra := selected d (stretched m p w.s (turn 1 i)) first +
    selected d ((p.toggles 1).eval (stretched m p w.s i)) first
  left + right + t * sg i * extra + 200000 * border - (200000+reserve) * (powR i : Int)

noncomputable def endpointRow (m : Nat) (p : Layout) (w : Witness) (a : Endpoint) (t : Int) (i : Nat) : Bool :=
  fits (2^(m-1)) bias (a.b (i/2)) &&
    near (2^m) (scale * terms m p w a t i - product (2^m) a.g i)

end Theory.KitaevBatch
