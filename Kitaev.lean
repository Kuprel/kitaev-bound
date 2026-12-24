import Kitaev.Cut.Final
import Kitaev.Cut.Range
import Kitaev.Cut.Tab
import Kitaev.Exponential
import Kitaev.Gap.Final
import Kitaev.Gap.NData
import Kitaev.Gap.Nodes
import Kitaev.Gap.RawI
import Kitaev.Gap.RingMix
import Kitaev.Gapless
import Kitaev.Reduced
import Kitaev.SpinBase

/-!
# Supersymmetry restoration in the periodic interacting Kitaev chain

Theorem 1 locates the first zero p of the energy density, 0.4601 < p ≤ 500/1031. On the
whole interval [500/1031, 1/2] the density vanishes, and one energy gap holds for all
rings. `checks/Theorem1.lean` states it. The proof needs large integer certificates, which
`lake env python3 -B checks/theorem1.py --jobs 4` compiles after `lake build`.

This root library holds the general arguments.

* `Theory.KitaevSpin.DensityBound` is a positive lower bound on the energy density
  over an interval, obtained from one finite matrix inequality. The certificates
  through nine sites are part of this library and give 0.4584 < p.
* `Kitaev/Cut` reduces zero density to finite matrix inequalities and integer tables.
  `Theory.KitaevCut.chain_lower` joins them at one coupling, and `Kitaev/Cut/Range.lean`
  passes from a few couplings to all couplings between them.
* `Kitaev/Gap` reduces the uniform gap to finite matrix inequalities and integer tables.
  `Theory.KitaevGap.Ring.window` is the condition on an eigenvalue that follows from a bound
  for chains between two empty runs and two bounds for whole rings. `gap_of_window` derives
  the gap from a window without eigenvalues, and `Kitaev/Gap/RingMix.lean` passes from a few
  couplings to all couplings between them.
* `Kitaev/Half` proves the gap at 1/2, where that argument starts.
* `Theory.KitaevPauli.finite_doublet` proves strict positivity and multiplicity two
  for the ground energy of every ring with at least three sites at interior couplings.
  `Theory.KitaevPauli.gapless` proves gap closure where the density is positive.
* `Theory.KitaevPauli.energy_of_gap` bounds the ground energy by a quantity that is
  exponentially small in the length wherever there is a gap. `Kitaev/Cone` contains the
  bound on the propagation of local operators that it needs.
-/
