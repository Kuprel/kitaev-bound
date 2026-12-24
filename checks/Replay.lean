import Lean.CoreM
import Lean.Replay

/-!
# Recheck the project declarations in a fresh Mathlib environment

Run `lake env lean --run checks/Replay.lean` from the project root after
`lake build`. This is a separate kernel pass using Lean's replay API.
It does not import the project before replaying its declarations.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut modules : Array Name := #[`Kitaev]
  for path in ← System.FilePath.walkDir "Kitaev" do
    if path.extension != some "lean" then continue
    modules := modules.push (← moduleNameOfFileName path none)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut input : Nat := 0
  let mut skipped : Nat := 0
  for m in modules do
    let file ← findOLean m
    let (data, _) ← readModuleData file
    if data.isModule then throw <| IO.userError s!"Unexpected multi-part module {m}"
    for name in data.constNames, ci in data.constants do
      input := input + 1
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {name}"
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Outside kernel replay (unsafe or partial): {name}"
      if let some old := constants[name]? then
        -- Two modules may generate the same auxiliary lemma. One proof of it suffices.
        let (.thmInfo _, .thmInfo _) := (old, ci)
          | throw <| IO.userError s!"Duplicate project constant {name}"
        unless old.type == ci.type && old.levelParams == ci.levelParams do
          throw <| IO.userError s!"Duplicate project constant {name}"
        IO.println s!"Generated in two modules: {name}"
        continue
      constants := constants.insert name ci
  IO.println s!"Read {input} declarations from {modules.size} project modules."
  IO.println s!"Distinct constants {constants.size}. Unsafe or partial entries {skipped}."
  let base ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let required := #[`Theory.KitaevLimit.ground_limit, `Theory.KitaevLimit.least_zero,
    `Theory.KitaevPauli.spinSum_eq, `Theory.KitaevPauli.spinH_pauli,
    `Theory.KitaevPauli.periodic_eq, `Theory.KitaevPauli.spin_error,
    `Theory.KitaevPauli.spinGround_iff, `Theory.KitaevPauli.restored_iff,
    `Theory.KitaevCheck.gram_lower_of_error, `Theory.KitaevSpin.of_tests,
    `Theory.KitaevSpin.DensityBound.join, `Theory.KitaevSpin.start,
    `Theory.KitaevSpin.DensityBound.least, `Theory.KitaevSpin.DensityBound.pauli_limit,
    `Theory.KitaevSpin.pauli_estimates, `Theory.KitaevPauli.density_margin,
    `Theory.KitaevCut.density_zero, `Theory.KitaevCut.Cert.sound, `Theory.KitaevCut.NodeW.of,
    `Theory.KitaevCut.NodeW.between, `Theory.KitaevCut.NodeN.of, `Theory.KitaevCut.NodeN.between,
    `Theory.KitaevCut.level_step, `Theory.KitaevCut.chain_lower,
    `Theory.KitaevStrict.Pair.directed_gap, `Theory.KitaevStrict.JW.reference,
    `Theory.KitaevGap.Ring.half_doublet, `Theory.KitaevGap.LCert.RawW.Good.between,
    `Theory.KitaevGap.LCert.RawN.Good.between, `Theory.KitaevGap.level_step,
    `Theory.KitaevGap.chain_lower, `Theory.KitaevGap.Ring.chainLow_of,
    `Theory.KitaevGap.Raw.RawR.Good.low, `Theory.KitaevGap.Raw.RawI.Good.low,
    `Theory.KitaevGap.Ring.transfer, `Theory.KitaevGap.Ring.separated_of_window,
    `Theory.KitaevPauli.remove_cutoff, `Theory.KitaevGap.Ring.window,
    `Theory.KitaevGap.Ring.gap_of_window, `Theory.KitaevPauli.Ring.no_kernel,
    `Theory.KitaevPauli.finite_doublet, `Theory.KitaevPauli.endpoint_doublet,
    `Theory.KitaevPauli.doublet_all, `Theory.KitaevStrict.GroundDoublet.eigenvalue_gap,
    `Theory.KitaevStrict.GroundDoublet.of_eigenvalues, `Theory.KitaevPauli.Ring.rotation_ground,
    `Theory.Goldstone.orthogonal, `Theory.Goldstone.gap_bound,
    `Theory.KitaevPauli.periodic_gap_bound, `Theory.KitaevPauli.excitation_below,
    `Theory.KitaevPauli.scaled_gapless, `Theory.KitaevPauli.gapless,
    `Theory.KitaevPauli.restored_of_gap, `Theory.KitaevPauli.restored_of_scaled_gap,
    `Theory.KitaevPauli.energy_of_gap]
  for name in required do
    let some (.thmInfo _) := constants[name]?
      | throw <| IO.userError s!"Missing input theorem {name}"
    if (base.toKernelEnv.find? name).isSome then
      throw <| IO.userError s!"Unexpected pre-existing theorem {name}"
  (← IO.getStdout).flush
  let verified ← base.replay constants
  -- Replayed declarations live in the kernel map, outside the elaborator's async map.
  let kernel := verified.toKernelEnv
  let mut checked := 0
  for (name, ci) in constants.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let some added := kernel.find? name
      | throw <| IO.userError s!"Missing replayed declaration {name}"
    if added.type != ci.type then throw <| IO.userError s!"Mismatched type for {name}"
    checked := checked + 1
  IO.println s!"Verified {checked} declaration types in the replayed kernel environment."
  for name in required do
    let some (.thmInfo _) := kernel.find? name | throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Kernel replay verified {name}"
  IO.println "Project kernel replay complete."
