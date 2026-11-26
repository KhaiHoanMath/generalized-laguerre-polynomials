import Laguerre
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check the transitive axiom dependencies of every declaration in the project. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`Laguerre).isPrefixOf mod.module do continue
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "{decl} depends on the unapproved axiom {ax}"
      count := count + 1
  if count == 0 then throwError "No Laguerre declarations were checked"
  logInfo m!"Checked {count} declarations from {modules} Laguerre modules."
