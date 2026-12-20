import Kitaev.Reduced
import Kitaev.SpinResult

/-!
# Supersymmetry restoration in the periodic interacting Kitaev chain

The root build proves `Theory.KitaevSpin.first_zero_pauli` in spin variables.
`Theory.KitaevSpin.first_zero_strict` uses the original energy density.
`Theory.KitaevSpin.first_zero_target` uses finite-ring ground energies.
`Theory.KitaevStrict.zero_interval` proves vanishing on the terminal interval.
`Theory.KitaevSpin.positive` proves positivity through 0.4584.

Running checks/spin/kernel.py --paper from the Lake environment checks
the larger certificates and proves both strict inequalities in
`Theory.KitaevPaper.paper`. See checks/spin/Paper.lean.
-/
