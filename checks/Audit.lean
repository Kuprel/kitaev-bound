import Kitaev

/-!
# Check the U6 lower bound in isolation

Run `lake env lean checks/Audit.lean` after `lake build`.
Check the endpoint using the target's ground predicate, then audit every
declaration in the mathematical modules imported by the proof.
-/

set_option autoImplicit false

open Theory UnsolvedTargets.Kitaev Filter
open scoped Topology

-- This includes the endpoint even for a sequence supplied independently.
example (E : ℕ → ℝ) (hE : ∀ n, ground (n+3) (457/1000) (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 0 < e := by
  obtain ⟨F, e, hF, hlim, hp⟩ := Kitaev457.positive (457/1000) ⟨by norm_num, le_rfl⟩
  have h : E = F := funext fun n => KitaevBound.ground_unique (hE n) (hF n)
  rw [h]
  exact ⟨e, hlim, hp⟩

#print axioms Theory.Kitaev457.positive
#print axioms Theory.Kitaev457.first_zero_gt_457
#print axioms Theory.Kitaev457.first_zero_ring
#print axioms Theory.Kitaev457.critical_window

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if #[`math, `physics, `problems, `checks].any (fun m => m.isPrefixOf mod.module) then
      throwError "Unexpected import {mod.module}"
    unless (`Kitaev).isPrefixOf mod.module do continue
    modules := modules.insert mod.module
    count := count + 1
    for name in data.constNames, decl in data.constants do
      if decl.isAxiom then throwError "New axiom {name}"
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      decls := decls + 1
  for entry in ← System.FilePath.readDir "Kitaev" do
    if entry.path.extension != some "lean" then continue
    let some stem := entry.path.fileStem | throwError "Invalid path {entry.path}"
    unless modules.contains (Name.str `Kitaev stem) do
      throwError "Missing import for {entry.path}"
  if decls == 0 then throwError "Missing Kitaev proofs"
  logInfo m!"Audited {decls} declarations in {count} Kitaev modules"
