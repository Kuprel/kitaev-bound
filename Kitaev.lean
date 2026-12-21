import Kitaev.Reduced
import Kitaev.SpinResult
import Kitaev.SpinGap
import Kitaev.Stages.Result
import Kitaev.Stages.PackingTerms
import Kitaev.Stages.PaddedRows
import Kitaev.Gapless
import Kitaev.Response

/-!
# Supersymmetry restoration in the periodic interacting Kitaev chain

The root build proves 0.4584 < p < 0.4992 for the first zero in spin
variables (`Theory.KitaevSpin.first_zero_staged_4992`). To replace 0.4584 by 0.4601,
run `lake env python3 -B checks/spin/kernel.py --through 46010 --jobs 4`.
The fourteen-site version uses `--paper` and gives 0.46 < p.

`Theory.KitaevStrict.span_4992` gives zero density from 2500000/5008013
through 1/2, including both endpoints. The gap exceeds 0.00656 above a ground
doublet for N ≥ 2^30. See `Kitaev/Stages/Milestones.lean` for the nine nested
intervals and `Kitaev/Stages/Result.lean` for decimal bounds, the width
ε = 1/1250 between 0.4992 and 1/2, and the uniform positive gap for all N ≥ 3.
The shorter fixed-scale argument is in `Kitaev/Upper`.

`Theory.KitaevPauli.finite_doublet` proves strict positivity and multiplicity
two for the finite-ring ground energy at interior couplings for N ≥ 3.
`Theory.KitaevPauli.gapless` proves gap closure where the density is positive.
`Theory.KitaevPauli.restored_of_gap` gives a sufficient spectral condition for
restoration. `Theory.KitaevPauli.Response.interval_iff` reduces restoration
on an interval to a bound on a local spin average on a dense set.
-/
