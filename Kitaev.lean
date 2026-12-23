import Kitaev.Reduced
import Kitaev.SpinResult
import Kitaev.SpinGap
import Kitaev.Exponential
import Kitaev.Cut.Data
import Kitaev.Cut.Final
import Kitaev.Cut.Range
import Kitaev.Cut.Tab
import Kitaev.Gapless
import Kitaev.Response

/-!
# Supersymmetry restoration in the periodic interacting Kitaev chain

Theorem 1 locates the first zero p of the energy density, 0.4601 < p ≤ 500/1031,
and shows that the density vanishes on the whole interval [500/1031, 1/2].
`checks/Theorem1.lean` states it. The proof needs large integer certificates, which
`lake env python3 -B checks/theorem1.py --jobs 4` compiles after `lake build`.

This root library holds the general arguments.

* `Theory.KitaevSpin.DensityBound` is a positive lower bound on the energy density
  over an interval, obtained from one finite matrix inequality. The certificates
  through nine sites are part of this library and give 0.4584 < p.
* `Kitaev/Cut` reduces zero density to finite matrix inequalities and integer tables.
  `Theory.KitaevCut.chain_lower` joins them at one coupling, and `Kitaev/Cut/Range.lean`
  passes from a few couplings to all couplings between them.
* `Kitaev/Upper` transports the two ground states from 1/2 to 1/2 - 1/9999.
  `Theory.KitaevPauli.restored_and_gapped` and `Theory.KitaevPauli.all_sizes_gap`
  give the excitation gap on that interval.
* `Theory.KitaevPauli.energy_of_gap` bounds the ground energy by a quantity that is
  exponentially small in the length wherever there is a gap, and
  `Theory.KitaevPauli.exponential_energy` applies it to the same interval.
* `Theory.KitaevPauli.finite_doublet` proves strict positivity and multiplicity two
  for the ground energy of every ring with at least three sites at interior couplings.
  `Theory.KitaevPauli.gapless` proves gap closure where the density is positive.
* `Theory.KitaevPauli.restored_of_gap` gives a sufficient spectral condition for
  restoration. `Theory.KitaevPauli.Response.interval_iff` reduces restoration on an
  interval to a bound on a local spin average on a dense set.
-/
