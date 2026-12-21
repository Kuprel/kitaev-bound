import Kitaev.Stages.WordSupport

/-!
# The local commutator polynomial

The rotation generator has length three. A commutator on an interval
of length n therefore has n + 2 possible overlaps. Each summand is
translated separately so it starts at site zero. This conserves its
sum over the ring and keeps the second commutator on seven sites.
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

def generator := diff (mul (z 0) (mul (b 1) (b 2))) (mul (b 0) (mul (z 1) (b 2)))

def xbond := scale (-1) (mul (z 1) (mul (b 1) (b 2)))
def linear := scale (-1) (add (z 0) xbond)
def fixed := add linear (mul (z 0) xbond)

def total (f : ℕ → Formula) : ℕ → Formula
  | 0 => scale 0 one
  | n+1 => add (total f n) (f n)

def stencil (n : ℕ) (x : Formula) :=
  total (fun i => bracket (move (2-i) x) (move (i-2) generator)) (n+2)

def edge (e : ℕ) :=
  add (scale 2048000000 (add one fixed))
    (add (scale (-8000000) (stencil 3 linear))
      (add (scale (-250000) (stencil 5 (stencil 3 fixed)))
        (scale (-500 * e) (stencil 5 (stencil 3 linear)))))

def balance (x : Formula) := diff x (move 1 x)

def panel (e : ℕ) (g : ℤ) (x : Formula) :=
  add (add (edge e) (scale (-g) one)) (balance x)

end Formula
end Rotor

end
end Theory.KitaevStrict.JW.Stages
