/-!
# Reading the continuation certificate

The data contain only the five choices made at each step. The four accumulated
costs round up, both radius constraints round up, and the retained coefficient
rounds down. The decoder is outside the correctness argument. Its output must
pass `Cert.check` against the independently stated endpoint of each segment.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict.JW.Stages.Cert

/-- Fixed-point representation of a node. The fields j, l, u and v encode
the four accumulated bounds J, K, U and V. The last field k encodes the
coefficient of the reference Hamiltonian in the lower bound. -/
structure Mark where
  s : Nat
  a : Nat
  j : Nat
  l : Nat
  u : Nat
  v : Nat
  k : Nat
  deriving DecidableEq

def first : Mark := ⟨0,41100,0,0,0,0,10^8⟩

/-- One transition to `out`, with multiplier d, duration t in ticks,
radius r, taper half length b and reserve c/20. -/
structure Row where
  out : Mark
  d : Nat
  t : Nat
  r : Nat
  b : Nat
  c : Nat

/-- Numerator of the charge in units of 1/(12000 d² 10²⁷ (2 b)²). -/
def chargeNumerator (d t b : Nat) :=
  (3*t*10^18 + 3*d*t^2*10^9 + d^2*t^3)*(1521*d+12400)*(2*b)^2 +
    2000*d*(6*d*10^13*(2*b)^2+1875*10^15*d^2*t)

/-- Each group is the corresponding part of `Step` after clearing denominators.
The rational exponential estimate is justified in `radius_reserve`. -/
def accepts (x : Mark) (w : Row) : Bool :=
  let y := w.out
  decide (620*y.s ≤ 10^9 ∧ w.t ≤ 1000 ∧ x.s+w.t = y.s ∧ x.a ≤ y.a ∧ 1 ≤ y.a ∧ y.a ≤ 1000000 ∧
    -- Exposure and the four accumulated costs.
    75000*y.s + 1000*y.j ≤ 235000000000 ∧
    10^13*x.j + (33228*y.a+2800*10^5)*y.a*w.t ≤ 10^13*y.j ∧
    10^18*x.l + (37080*y.a+2720*10^5)*y.a^2*w.t ≤ 10^18*y.l ∧
    10^28*x.u + (40000*y.a+2291*10^5)*y.a^4*w.t ≤ 10^28*y.u ∧
    10^82*x.v + 21907*y.a^17*w.t ≤ 10^82*y.v ∧
    -- Taper, radius and the two spatial windows.
    400 ≤ w.b ∧ w.b ≤ 22000 ∧ 2500 ≤ w.r ∧ w.r ≤ 850000 ∧
    (106+w.b)*10^11+975*(y.a*(29*10^6+y.j)+10^5*y.l) ≤ (3*w.r+4096)*10^11 ∧
    (110+w.b)*2000*10^11*y.a^14 + 585*
      (y.a^15*(100*10^6*w.c+979*y.j)+870*10^5*y.l*y.a^14+
       1000*(10^15*y.u*y.a^12+10^69*y.v)) ≤ w.r*2000*10^11*y.a^14 ∧
    -- Leakage, multiplier and retained gap.
    w.d*(51*105127^w.c+171*10^7*100000^w.c) ≤ 20*10^6*105127^w.c ∧
    210 ≤ w.d ∧ w.d ≤ 6500 ∧ y.k ≤ x.k ∧ 50001*10^13 ≤ 123874*y.a*y.k ∧
    -- The available coefficient pays for this step.
    1200000000*w.d^2*10^18*(2*w.b)^2*(10^9+w.d*w.t)*y.k +
      (3337000*w.r+271400000+12280*y.a)*10^8*chargeNumerator w.d w.t w.b ≤
        1200000000*w.d^2*10^27*(2*w.b)^2*x.k)

def check (x y : Mark) : List Row → Bool
  | [] => decide (x=y)
  | w :: ws => accepts x w && check w.out y ws

/-- Step duration in units of 10⁻⁹, scale in units of 10⁻⁵, multiplier,
half length of the taper, and short-window reserve in twentieths. -/
structure Input where
  ticks : Nat
  scale : Nat
  multiplier : Nat
  taper : Nat
  reserve : Nat

private def roundUp (x y : Nat) : Nat := (x + y - 1) / y

/-- Reconstruct the coordinates omitted from one row of the certificate. -/
def expandRow (x : Mark) (p : Input) : Row :=
  let t := p.ticks
  let a := p.scale
  let d := p.multiplier
  let b := p.taper
  let c := p.reserve
  let j := x.j + roundUp ((33228*a + 2800*10^5)*a*t) (10^13)
  let l := x.l + roundUp ((37080*a + 2720*10^5)*a^2*t) (10^18)
  let u := x.u + roundUp ((40000*a + 2291*10^5)*a^4*t) (10^28)
  let v := x.v + roundUp (21907*a^17*t) (10^82)
  let broad := roundUp ((106+b)*10^11 + 975*(a*(29*10^6+j)+10^5*l) - 4096*10^11) (3*10^11)
  let short := 110 + b + roundUp (585 * (a^15*(100*10^6*c+979*j) + 870*10^5*l*a^14 +
    1000*(10^15*u*a^12 + 10^69*v))) (2000*10^11*a^14)
  let r := max 2500 (max broad short)
  let budget := 1200000000*d^2*10^27*(2*b)^2*x.k
  let cost := (3337000*r+271400000+12280*a)*10^8*chargeNumerator d t b
  let k := (budget-cost) / (1200000000*d^2*10^18*(2*b)^2*(10^9+d*t))
  ⟨⟨x.s+t, a, j, l, u, v, k⟩, d, t, r, b, c⟩

def expandRows (x : Mark) : List Input → List Row
  | [] => []
  | p :: ps =>
    let w := expandRow x p
    w :: expandRows w.out ps

end Theory.KitaevStrict.JW.Stages.Cert
