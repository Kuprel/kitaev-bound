import Kitaev.Stages.Check

/-!
# Reading the continuation certificate

The data contain only the five choices made at each step. The four accumulated
costs round up, both radius constraints round up, and the retained coefficient
rounds down. The decoder is outside the correctness argument. Its output must
pass `Cert.check` against the independently stated endpoint of each segment.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict.JW.Stages.Cert

/-- Step duration in units of 10⁻⁹, scale in units of 10⁻⁵, multiplier,
half length of the taper, and short-window reserve in twentieths. -/
structure Input where
  ticks : ℕ
  scale : ℕ
  multiplier : ℕ
  taper : ℕ
  reserve : ℕ

private def roundUp (x y : ℕ) : ℕ := (x + y - 1) / y

/-- Reconstruct the coordinates omitted from one row of the certificate. -/
def expandRow (x : Mark) (p : Input) : Row :=
  let t := p.ticks
  let a := p.scale
  let d := p.multiplier
  let b := p.taper
  let c := p.reserve
  let j := x.j + roundUp ((36920*a + 2983*10^5)*a*t) (10^13)
  let l := x.l + roundUp ((41200*a + 2830*10^5)*a^2*t) (10^18)
  let u := x.u + roundUp ((44420*a + 2545*10^5)*a^4*t) (10^28)
  let v := x.v + roundUp (24341*a^17*t) (10^82)
  let broad := roundUp ((104+b)*10^11 + 975*(a*(29*10^6+j)+10^5*l) - 4096*10^11) (3*10^11)
  let short := 108 + b + roundUp (585 * (a^15*(100*10^6*c+979*j) + 870*10^5*l*a^14 +
    1000*(10^15*u*a^12 + 10^69*v))) (2000*10^11*a^14)
  let r := max 2800 (max broad short)
  let budget := 120000000*d^2*10^27*(2*b)^2*x.k
  let cost := (3335600*r+282000000+12171*a)*10^8*chargeNumerator d t b
  let k := (budget-cost) / (120000000*d^2*10^18*(2*b)^2*(10^9+d*t))
  ⟨⟨x.s+t, a, j, l, u, v, k⟩, d, t, r, b, c⟩

def expandRows (x : Mark) : List Input → List Row
  | [] => []
  | p :: ps =>
    let w := expandRow x p
    w :: expandRows w.out ps

end Theory.KitaevStrict.JW.Stages.Cert
