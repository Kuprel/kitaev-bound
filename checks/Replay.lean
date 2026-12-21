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
      if constants.contains name then throw <| IO.userError s!"Duplicate project constant {name}"
      constants := constants.insert name ci
  IO.println s!"Read {input} declarations from {modules.size} project modules."
  IO.println s!"Distinct constants {constants.size}. Unsafe or partial entries {skipped}."
  let base ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let required := #[`Theory.KitaevPauli.density_margin,
    `Theory.KitaevPauli.spinSum_eq, `Theory.KitaevPauli.spinH_pauli,
    `Theory.KitaevPauli.restored_iff, `Theory.KitaevSpin.first_zero_pauli,
    `Theory.KitaevPauli.spin_error, `Theory.KitaevPauli.spinGround_iff, `Theory.KitaevSpin.first_zero_spin,
    `Theory.KitaevCheck.gram_lower_of_error, `Theory.KitaevSpin.of_tests,
    `Theory.KitaevSpin.DensityBound.join, `Theory.KitaevLimit.ground_limit,
    `Theory.KitaevLimit.least_zero,
    `Theory.KitaevSpin.DensityBound.least,
    `Theory.KitaevSpin.pauli_estimates,
    `Theory.KitaevSpin.pauli_path,
    `Theory.KitaevSpin.DensityBound.pauli_limit,
    `Theory.KitaevReduced.interval_positive, `Theory.KitaevSpin.positive,
    `Theory.KitaevSpin.first_zero_strict, `Theory.KitaevSpin.first_zero_target,
    `Theory.KitaevSpin.critical_strict, `Theory.Kitaev457.positive, `Theory.KitaevStrict.path_numeric,
    `Theory.KitaevStrict.least_zero_le,
    `Theory.KitaevStrict.JW.Stages.HardCore.Chain.identity,
    `Theory.KitaevStrict.JW.Stages.HardCore.extract,
    `Theory.KitaevStrict.JW.Stages.HardCore.profile_bound,
    `Theory.KitaevStrict.JW.Stages.group_norm,
    `Theory.KitaevStrict.JW.Stages.Half.inner_light,
    `Theory.KitaevStrict.JW.Stages.Fine.localize,
    `Theory.KitaevStrict.JW.Stages.Pulse.integral_ceiling,
    `Theory.KitaevStrict.JW.Stages.Rebate.income_le,
    `Theory.KitaevStrict.JW.Stages.Window.short_offset,
    `Theory.KitaevStrict.JW.Stages.Window.long_price,
    `Theory.KitaevStrict.JW.Stages.Window.short_price,
    `Theory.KitaevStrict.JW.Stages.Half.start_bound,
    `Theory.KitaevStrict.JW.Stages.Half.rate_log,
    `Theory.KitaevStrict.JW.Stages.Half.paired,
    `Theory.KitaevStrict.JW.Stages.Pulse.amp_sharp,
    `Theory.KitaevStrict.JW.Stages.Pulse.sharp_decay,
    `Theory.KitaevStrict.JW.Stages.sharp_window,
    `Theory.KitaevStrict.JW.Stages.Rotor.count_bound,
    `Theory.KitaevStrict.JW.Stages.Rotor.counts,
    `Theory.KitaevStrict.JW.Stages.Rotor.third_density,
    `Theory.KitaevStrict.JW.Stages.centered_norm,
    `Theory.KitaevStrict.JW.Stages.centered_motion,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveBase,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveShifted,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.normBase,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.normShifted,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveLoFeed,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveHiFeed,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.angle_positive,
    `Theory.KitaevStrict.JW.Stages.Rotor.Formula.square_angle_eq,
    `Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_sum,
    `Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_norm,
    `Theory.KitaevStrict.JW.Stages.carrier_eq,
    `Theory.KitaevStrict.JW.Stages.Rotor.piece_sum,
    `Theory.KitaevStrict.JW.Stages.Rotor.gauged_sub,
    `Theory.KitaevStrict.JW.Stages.Rotor.ends_ok,
    `Theory.KitaevStrict.JW.Stages.Rotor.patch_sum,
    `Theory.KitaevStrict.JW.Stages.Rotor.patch_below,
    `Theory.KitaevStrict.JW.Stages.Rotor.patch_even,
    `Theory.KitaevStrict.JW.Stages.Rotor.square_guarded,
    `Theory.KitaevStrict.JW.Stages.Rotor.gauged_F,
    `Theory.KitaevStrict.JW.Stages.Rotor.long_error,
    `Theory.KitaevStrict.JW.Stages.Rotor.rapid_error,
    `Theory.KitaevStrict.JW.Stages.Rotor.rapid_rate,
    `Theory.KitaevStrict.JW.Stages.Rotor.long_rate,
    `Theory.KitaevStrict.JW.Stages.drift_deriv,
    `Theory.KitaevStrict.JW.Stages.change_sum,
    `Theory.KitaevStrict.JW.Stages.preserve,
    `Theory.KitaevStrict.JW.Stages.Cert.charge_exact,
    `Theory.KitaevStrict.JW.Stages.Midpoint.test_eq,
    `Theory.KitaevStrict.JW.Stages.Midpoint.budget,
    `Theory.KitaevStrict.JW.Stages.Midpoint.total,
    `Theory.KitaevStrict.JW.Stages.exposure_next,
    `Theory.KitaevStrict.JW.Stages.Burst.remainder_le,
    `Theory.KitaevStrict.JW.Stages.Burst.slope_chord,
    `Theory.KitaevStrict.JW.Stages.Burst.integral_lowPoly,
    `Theory.KitaevStrict.JW.Stages.Burst.integral_highPoly,
    `Theory.KitaevStrict.JW.Stages.Pulse.edge_cell,
    `Theory.KitaevStrict.JW.Stages.Faster.integral_area,
    `Theory.KitaevStrict.JW.Stages.Cert.radius_reserve,
    `Theory.KitaevStrict.JW.Stages.Half.block_light,
    `Theory.KitaevStrict.JW.Stages.Focus.source_local,
    `Theory.KitaevStrict.JW.Stages.refine_block,
    `Theory.KitaevStrict.JW.Stages.three_blocks,
    `Theory.KitaevStrict.JW.Stages.Vacuum.both,
    `Theory.KitaevStrict.JW.Stages.split_bound,
    `Theory.KitaevStrict.JW.Stages.Cert.accepts_step,
    `Theory.KitaevStrict.JW.Stages.Step.covers,
    `Theory.KitaevStrict.JW.Stages.Cert.check_covers,
    `Theory.KitaevStrict.JW.Stages.span_of_cover,
    `Theory.KitaevStrict.JW.Stages.Cert.covers_stop499247,
    `Theory.KitaevStrict.JW.Stages.Cert.covers_stop4992,
    `Theory.KitaevStrict.span_4998,
    `Theory.KitaevStrict.span_4997,
    `Theory.KitaevStrict.span_4996,
    `Theory.KitaevStrict.span_4995,
    `Theory.KitaevStrict.span_4994,
    `Theory.KitaevStrict.span_4993,
    `Theory.KitaevStrict.span_49925,
    `Theory.KitaevStrict.span_499247,
    `Theory.KitaevStrict.span_4992,
    `Theory.KitaevStrict.least_zero_le_staged,
    `Theory.KitaevStrict.least_zero_lt_499247,
    `Theory.KitaevStrict.least_zero_lt_4992,
    `Theory.KitaevStrict.staged_width_4992,
    `Theory.KitaevStrict.least_zero_le_staged_4992,
    `Theory.KitaevStrict.least_zero_lt_49925,
    `Theory.KitaevStrict.zero_from_499247,
    `Theory.KitaevStrict.zero_from_4992,
    `Theory.KitaevStrict.zero_from_49925,
    `Theory.KitaevStrict.staged_width,
    `Theory.KitaevPauli.restored_and_gapped_49925,
    `Theory.KitaevPauli.restored_and_gapped_499247,
    `Theory.KitaevPauli.restored_and_gapped_4992,
    `Theory.KitaevPauli.all_sizes_gap_499247,
    `Theory.KitaevPauli.all_sizes_gap_4992,
    `Theory.KitaevSpin.DensityBound.staged,
    `Theory.KitaevSpin.first_zero_staged,
    `Theory.KitaevStrict.JW.Stages.Midpoint.density_bound,
    `Theory.KitaevSpin.DensityBound.staged_4992,
    `Theory.KitaevSpin.first_zero_staged_4992,
    `Theory.KitaevStrict.least_zero_lt_4999,
    `Theory.KitaevStrict.zero_from_4999,
    `Theory.KitaevStrict.Pair.pin_gap,
    `Theory.KitaevStrict.Band.rate_integral,
    `Theory.KitaevStrict.JW.quick_rate,
    `Theory.KitaevStrict.JW.quick_error,
    `Theory.KitaevStrict.JW.moved_tail,
    `Theory.KitaevStrict.JW.Taper.moved_square,
    `Theory.KitaevStrict.ring_rate,
    `Theory.KitaevStrict.zero_before_upper, `Theory.KitaevStrict.restoration,
    `Theory.KitaevStrict.GroundDoublet.dimension,
    `Theory.KitaevStrict.GroundDoublet.eigenvalue_gap,
    `Theory.KitaevStrict.JW.exact_doublet,
    `Theory.KitaevStrict.doublet_gap,
    `Theory.KitaevStrict.restored_and_gapped,
    `Theory.KitaevPauli.restored_and_gapped,
    `Theory.KitaevPauli.Ring.no_kernel, `Theory.KitaevPauli.finite_doublet,
    `Theory.KitaevPauli.endpoint_doublet,
    `Theory.KitaevPauli.doublet_all,
    `Theory.KitaevPauli.remove_cutoff,
    `Theory.KitaevPauli.all_sizes_gap,
    `Theory.KitaevPauli.Response.variational,
    `Theory.KitaevPauli.Response.monotone_of_dense,
    `Theory.KitaevPauli.Response.interval_iff,
    `Theory.KitaevStrict.GroundDoublet.of_eigenvalues,
    `Theory.KitaevPauli.Ring.rotation_ground,
    `Theory.Goldstone.orthogonal,
    `Theory.Goldstone.gap_bound,
    `Theory.KitaevPauli.periodic_gap_bound,
    `Theory.KitaevPauli.excitation_below,
    `Theory.KitaevPauli.scaled_gapless,
    `Theory.KitaevPauli.gapless,
    `Theory.KitaevPauli.restored_of_gap,
    `Theory.KitaevPauli.restored_of_scaled_gap,
    `Theory.KitaevStrict.first_zero_strict,
    `Theory.KitaevStrict.first_zero_target, `Theory.KitaevStrict.critical_strict]
  for name in required do
    let some (.thmInfo _) := constants[name]? | throw <| IO.userError s!"Missing input theorem {name}"
    if (base.toKernelEnv.find? name).isSome then
      throw <| IO.userError s!"Unexpected pre-existing theorem {name}"
  (← IO.getStdout).flush
  let verified ← base.replay constants
  -- Replayed declarations live in the kernel map, outside the elaborator's async map.
  let kernel := verified.toKernelEnv
  let mut checked := 0
  for (name, ci) in constants.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let some added := kernel.find? name | throw <| IO.userError s!"Missing replayed declaration {name}"
    if added.type != ci.type then throw <| IO.userError s!"Mismatched type for {name}"
    checked := checked + 1
  IO.println s!"Verified {checked} declaration types in the replayed kernel environment."
  for name in required do
    let some (.thmInfo _) := kernel.find? name | throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Kernel replay verified {name}"
  IO.println "Project kernel replay complete."
