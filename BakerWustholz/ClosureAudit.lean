/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.RationalEight
public import BakerWustholz.BenchmarkContract
public import Lean.Util.CollectAxioms
public import Lean.Elab.Command
@[expose] public section
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`BakerWustholz).isPrefixOf mod.module do continue
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "{decl} depends on the unapproved axiom {ax}"
      count := count + 1
  if count == 0 then throwError "No BakerWustholz declarations checked"
  logInfo m!"Checked {count} declarations from {modules} BakerWustholz modules."
