import Kitaev

/-!
# Axioms of the root library

Run `lake env lean checks/Audit.lean` after `lake build`. The first part prints the axioms
of the main results and checks two statements written out in full. The last command
examines every declaration of the library.
-/

set_option autoImplicit false

open Theory Theory.KitaevStrict Filter Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

-- The limit of the energy per site, and the spin chain.
#print axioms Theory.KitaevLimit.ground_limit
#print axioms Theory.KitaevLimit.least_zero
#print axioms Theory.KitaevPauli.spinSum_eq
#print axioms Theory.KitaevPauli.spinH_pauli
#print axioms Theory.KitaevPauli.periodic_eq
#print axioms Theory.KitaevPauli.spin_error
#print axioms Theory.KitaevPauli.spinGround_iff
#print axioms Theory.KitaevPauli.restored_iff

-- Positive density from finite matrix inequalities. `checks/spin` supplies further data.
#print axioms Theory.KitaevCheck.gram_lower_of_error
#print axioms Theory.KitaevSpin.of_tests
#print axioms Theory.KitaevSpin.DensityBound.join
#print axioms Theory.KitaevSpin.start
#print axioms Theory.KitaevSpin.DensityBound.least
#print axioms Theory.KitaevSpin.DensityBound.pauli_limit
#print axioms Theory.KitaevSpin.pauli_estimates
#print axioms Theory.KitaevPauli.density_margin

-- Any choice of ground energies, at the right end of the certified interval.
example (E : ℕ → ℝ) (hE : ∀ n, KitaevPauli.sumGround (n+3) 0.4584 (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 1/10^55 < e :=
  KitaevSpin.start.pauli_limit (by norm_num) ⟨by norm_num, le_rfl⟩ hE

-- Zero density from finite certificates and tables. `checks/cut` supplies the data.
#print axioms Theory.KitaevCut.density_zero
#print axioms Theory.KitaevCut.Cert.sound
#print axioms Theory.KitaevCut.NodeW.of
#print axioms Theory.KitaevCut.NodeW.between
#print axioms Theory.KitaevCut.NodeN.of
#print axioms Theory.KitaevCut.NodeN.between
#print axioms Theory.KitaevCut.level_step
#print axioms Theory.KitaevCut.chain_lower

-- The uniform gap from finite certificates and tables. `checks/gap` supplies the data.
#print axioms Theory.KitaevStrict.Pair.directed_gap
#print axioms Theory.KitaevStrict.JW.reference
#print axioms Theory.KitaevGap.Ring.half_doublet
#print axioms Theory.KitaevGap.LCert.RawW.Good.between
#print axioms Theory.KitaevGap.LCert.RawN.Good.between
#print axioms Theory.KitaevGap.level_step
#print axioms Theory.KitaevGap.chain_lower
#print axioms Theory.KitaevGap.Ring.chainLow_of
#print axioms Theory.KitaevGap.Raw.RawR.Good.low
#print axioms Theory.KitaevGap.Raw.RawI.Good.low
#print axioms Theory.KitaevGap.Ring.transfer
#print axioms Theory.KitaevGap.Ring.separated_of_window
#print axioms Theory.KitaevPauli.remove_cutoff
#print axioms Theory.KitaevGap.Ring.window
#print axioms Theory.KitaevGap.Ring.gap_of_window

-- The gap at 1/2 with its constants.
example {N : ℕ} [NeZero N] (hn : 512 < N) : (1/60:ℝ) • (1 - JW.P N) ≤ JW.H N 0 :=
  JW.reference hn

-- Two ground states, no gap where the density is positive, and an exponentially small energy.
#print axioms Theory.KitaevPauli.Ring.no_kernel
#print axioms Theory.KitaevPauli.finite_doublet
#print axioms Theory.KitaevPauli.endpoint_doublet
#print axioms Theory.KitaevPauli.doublet_all
#print axioms Theory.KitaevStrict.GroundDoublet.eigenvalue_gap
#print axioms Theory.KitaevStrict.GroundDoublet.of_eigenvalues
#print axioms Theory.KitaevPauli.Ring.rotation_ground
#print axioms Theory.Goldstone.orthogonal
#print axioms Theory.Goldstone.gap_bound
#print axioms Theory.KitaevPauli.periodic_gap_bound
#print axioms Theory.KitaevPauli.excitation_below
#print axioms Theory.KitaevPauli.scaled_gapless
#print axioms Theory.KitaevPauli.gapless
#print axioms Theory.KitaevPauli.restored_of_gap
#print axioms Theory.KitaevPauli.restored_of_scaled_gap
#print axioms Theory.KitaevPauli.energy_of_gap

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`Kitaev).isPrefixOf mod.module do continue
    modules := modules.insert mod.module
    count := count + 1
    for name in data.constNames, decl in data.constants do
      if decl.isAxiom then throwError "New axiom {name}"
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      decls := decls + 1
  for path in ← _root_.System.FilePath.walkDir "Kitaev" do
    if path.extension != some "lean" then continue
    unless modules.contains (← moduleNameOfFileName path none) do
      throwError "Missing import for {path}"
  if decls == 0 then throwError "Missing Kitaev proofs"
  logInfo m!"Audited {decls} declarations in {count} Kitaev modules"
