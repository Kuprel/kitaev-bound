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
  for dir in ["Kitaev", "Kitaev/Upper"] do
    let modPrefix := if dir == "Kitaev" then `Kitaev else `Kitaev.Upper
    for entry in ← System.FilePath.readDir dir do
      if entry.path.extension != some "lean" then continue
      let some stem := entry.path.fileStem | throw <| IO.userError "Invalid Lean source path"
      modules := modules.push (Name.str modPrefix stem)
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
    `Theory.KitaevSpin.DensityBound.join, `Theory.KitaevSpin.DensityBound.least,
    `Theory.KitaevReduced.interval_positive, `Theory.KitaevSpin.positive,
    `Theory.KitaevSpin.first_zero_strict, `Theory.KitaevSpin.first_zero_target,
    `Theory.KitaevSpin.critical_strict, `Theory.Kitaev457.positive, `Theory.KitaevStrict.ring_rate,
    `Theory.KitaevStrict.zero_before_upper, `Theory.KitaevStrict.restoration,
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
