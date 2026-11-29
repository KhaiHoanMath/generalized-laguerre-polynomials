import Laguerre
import BakerWustholz.BenchmarkContract
import BakerWustholz
import BakerWustholz.ClosureAudit
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check every project and vendored PNT, Jordan, Baker–Wüstholz,
and RiemannGaussian declaration, including all transitive axiom
dependencies. Both project entry points and the separate BW audit module
are imported, so every local proof-source module is covered. This checks
proof trust; theorem hypotheses remain visible mathematical obligations
in their types. -/
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut vendorCount : Nat := 0
  let mut vendorModules : Nat := 0
  let mut jordanCount : Nat := 0
  let mut jordanModules : Nat := 0
  let mut bwCount : Nat := 0
  let mut bwModules : Nat := 0
  let mut rgCount : Nat := 0
  let mut rgModules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let project := (`Laguerre).isPrefixOf mod.module
    let vendor := (`PrimeNumberTheoremAnd).isPrefixOf mod.module
    let jordan := (`PrimeCycleJordan).isPrefixOf mod.module
    let bw := (`BakerWustholz).isPrefixOf mod.module
    let rg := (`RiemannGaussian).isPrefixOf mod.module
    unless project || vendor || jordan || bw || rg do continue
    if project then modules := modules + 1
    if vendor then vendorModules := vendorModules + 1
    if jordan then jordanModules := jordanModules + 1
    if bw then bwModules := bwModules + 1
    if rg then rgModules := rgModules + 1
    for decl in data.constNames do
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "{decl} depends on the unapproved axiom {ax}"
      if project then count := count + 1
      if vendor then vendorCount := vendorCount + 1
      if jordan then jordanCount := jordanCount + 1
      if bw then bwCount := bwCount + 1
      if rg then rgCount := rgCount + 1
  if count == 0 then throwError "No Laguerre declarations were checked"
  if vendorCount == 0 then throwError "No quantitative PNT declarations were checked"
  if jordanCount == 0 then throwError "No prime-cycle Jordan declarations were checked"
  if bwCount == 0 then throwError "No Baker–Wüstholz declarations were checked"
  if rgCount == 0 then throwError "No explicit PNT declarations were checked"
  logInfo m!"Checked {count} declarations from {modules} Laguerre modules."
  logInfo m!"Checked {vendorCount} declarations from {vendorModules} vendored PNT modules."
  logInfo m!"Checked {jordanCount} declarations from {jordanModules} vendored Jordan modules."
  logInfo m!"Checked {bwCount} declarations from {bwModules} vendored Baker–Wüstholz modules."
  logInfo m!"Checked {rgCount} declarations from {rgModules} vendored RiemannGaussian modules."
