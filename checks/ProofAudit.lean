import Lean

/-! Print a theorem and reject any dependency outside Lean's three standard axioms. -/

open Lean Elab Command in
elab "#audit_theorem " id:ident : command => do
  let name := id.getId
  let some (.thmInfo _) := (← getEnv).find? name | throwError "Missing theorem {name}"
  let axioms ← collectAxioms name
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on {ax}"
  logInfo m!"Checked {name} with axioms {axioms}"
  elabCommand (← `(#check $id))
