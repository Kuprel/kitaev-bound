import Kitaev.Stages.WordSupport

/-!
# The local commutator polynomial

The rotation generator has length four. A commutator on an interval
of length n therefore has n + 3 possible overlaps. Each summand is
translated separately so it starts at site zero. This conserves its
sum over the ring and keeps the second commutator on nine sites.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

namespace Formula

def diff (x y : Formula) := add x (scale (-1) y)
def bracket (x y : Formula) := diff (mul x y) (mul y x)

/-- Integer numerator of the four-site rotation. -/
def generator :=
  (add (add (add (scale (4) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (z 2))))))
      (scale (-7) (mul (b 0) (mul (z 0) (mul (z 1) (mul (b 2) (z 2)))))))
      (add (scale (7) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (z 2))))))
      (scale (10) (mul (z 0) (mul (z 1) (mul (b 2) (b 3)))))))
      (add (add (scale (-7) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (b 3))))))))
      (scale (-13) (mul (b 0) (mul (z 1) (mul (z 2) (b 3))))))
      (add (scale (5) (mul (b 0) (mul (b 1) (mul (b 2) (mul (b 3) (z 3))))))
      (scale (6) (mul (b 0) (mul (b 1) (z 3)))))))

def xbond := scale (-1) (mul (z 1) (mul (b 1) (b 2)))
def linear := scale (-1) (add (z 0) xbond)
def fixed := add linear (mul (z 0) xbond)

def total (f : ℕ → Formula) : ℕ → Formula
  | 0 => scale 0 one
  | n+1 => add (total f n) (f n)

def stencil (n : ℕ) (x : Formula) :=
  total (fun i => bracket (move (3-i) x) (move (i-3) generator)) (n+3)

def edge (e : ℕ) :=
  add (scale 5242880000 (add one fixed))
    (add (scale (-512000) (stencil 3 linear))
      (add (scale (-1000) (stencil 6 (stencil 3 fixed)))
        (scale (-2 * e) (stencil 6 (stencil 3 linear)))))

def balance (x : Formula) := diff x (move 1 x)

def panel (e : ℕ) (g : ℤ) (x : Formula) :=
  add (add (edge e) (scale (-g) one)) (balance x)

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
