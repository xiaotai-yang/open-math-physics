import Lean
import Lean.Util.CollectAxioms
import LeanChecker.Replay

/-!
# Audit and kernel replay for the Open 3 extension

Run after building Gibbs.Open3. Pass --all to include the entire combined
Gibbs library in the same traversal and replay. The transitive check and
replay rules follow the project’s Audit.lean and Replay.lean. Both checks
use the same source environment. The replay environment starts with
external imports only.
-/
open Lean

private def results : Array Name := #[
  `Gibbs.robust_not_zeroFree,
  `Gibbs.Verified.open_three,
  `Gibbs.Open3.Construction.uniform,
  `Gibbs.Open3.transverse_counterexample,
  `Gibbs.Open3.intrinsic_counterexamples,
  `Gibbs.Open3.imaginary_counterexample,
  `Gibbs.Open3.fixed_counterexample,
  `Gibbs.Open3.generic_counterexamples,
  `Gibbs.Open3.multiplicities,
  `Gibbs.Open3.Construction.original_rate,
  `Gibbs.Open3.Construction.imaginary_rate,
  `Gibbs.Open3.Construction.imaginary_sizes,
  `Gibbs.Open3.Construction.geometry,
  `Gibbs.Open3.Construction.positive_fixed,
  `Gibbs.Open3.Construction.Counted.physical,
  `Gibbs.Open3.Propagation.no_presentation,
  `Gibbs.Open3.Slab.centers_robust,
  `Gibbs.Open3.Witness.skew,
  `Gibbs.Open3.Witness.term_noncommuting]

private def audit (source : Environment) : IO Unit := do
  let mut roots : Array Name := #[]
  let mut extensionRoots : NameSet := {}
  let mut modules := 0
  let mut extensionModules := 0
  let mut proofs := 0
  let mut extensionProofs := 0
  for n in source.header.moduleNames, m in source.header.moduleData do
    if (`Gibbs).isPrefixOf n then
      let added := (`Gibbs.Open3).isPrefixOf n
      modules := modules + 1
      if added then extensionModules := extensionModules + 1
      for c in m.constants do
        roots := roots.push c.name
        if added then extensionRoots := extensionRoots.insert c.name
        if let .thmInfo _ := c then
          proofs := proofs + 1
          if added then extensionProofs := extensionProofs + 1
  let walk : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, st) := (walk.run source).run {}
  for a in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"Checked {modules} Gibbs modules and {roots.size} declarations, including {proofs} theorem constants."
  IO.println s!"Open 3 contributes {extensionModules} modules and {extensionRoots.size} declarations, including {extensionProofs} theorem constants."
  IO.println s!"Transitive axiom set = {st.axioms}"
  IO.println s!"The shared traversal visited {st.visited.size} distinct constants."
  for n in results do
    unless extensionRoots.contains n && st.visited.contains n do
      throw <| IO.userError s!"Missing Open 3 result {n}"
    let some (.thmInfo _) := source.checked.get.find? n
      | throw <| IO.userError s!"Not a theorem: {n}"
    IO.println s!"Verified theorem in the audited set: {n}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets : Array Import ← match args with
    | [] => pure #[{module := `Gibbs.Open3}]
    | ["--all"] => pure #[{module := `Gibbs}]
    | _ => throw <| IO.userError "Usage: lake env lean --run VerifyOpen3.lean [--all]"
  let source ← importModules targets {}
  audit source
  let mut deps : Array Import := #[]
  for n in source.header.moduleNames, m in source.header.moduleData do
    if (`Gibbs).isPrefixOf n then
      for i in m.imports do
        unless (`Gibbs).isPrefixOf i.module || deps.any (·.module == i.module) do
          deps := deps.push i
  let mut dst ← importModules deps {}
  if dst.header.moduleNames.any (fun n => (`Gibbs).isPrefixOf n) then
    throw <| IO.userError "Loaded a Gibbs module in the receiving environment"
  IO.println s!"Beginning kernel replay, with {deps.size} direct external imports"
  (← IO.getStdout).flush
  let mut modules := 0
  let mut constants := 0
  let mut proofs := 0
  let mut generated := 0
  for n in source.header.moduleNames, m in source.header.moduleData do
    if (`Gibbs).isPrefixOf n then
      let mut part := {}
      for ci in m.constants do
        if ci.isUnsafe || ci.isPartial then
          match ci with
          | .defnInfo _ =>
            unless ci.name.toString.endsWith "._unsafe_rec" && !ci.isUnsafe && ci.isPartial do
              throw <| IO.userError s!"Unexpected nonlogical definition in {n} at {ci.name}"
            generated := generated + 1
            continue
          | _ => throw <| IO.userError s!"Unexpected declaration in {n} at {ci.name}"
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"New axiom in {n} at {ci.name}"
        part := part.insert ci.name ci
        if let .thmInfo _ := ci then proofs := proofs + 1
      dst ← dst.replay' part
      for ci in m.constants do
        if ci.isPartial then continue
        unless (dst.checked.get.find? ci.name).isSome do
          throw <| IO.userError s!"Missing declaration in {n} at {ci.name}"
      constants := constants + part.size
      modules := modules + 1
      if modules % 200 == 0 then
        IO.println s!"Replayed {modules} modules, {constants} declarations so far"
        (← IO.getStdout).flush
  unless modules > 0 && proofs > 0 do
    throw <| IO.userError "No project theorems checked"
  IO.println s!"Excluded {generated} generated ._unsafe_rec implementation helpers, under the Lean replay rule."
  IO.println s!"Kernel replay passed for {modules} modules and {constants} declarations, including {proofs} theorem constants."
