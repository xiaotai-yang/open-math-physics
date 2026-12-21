import Lean
import LeanChecker.Replay

/-!
# Kernel replay of the area laws and their local Gibbs dependencies

Adapted from the Gibbs project's Replay.lean. Run after lake build using
`lake env lean --run Replay.lean`. The receiving environment starts with
only the external imports. The checker then replays each module once.
-/

open Lean

private def localModule (n : Name) : Bool :=
  (`JointAreaLaws).isPrefixOf n || (`Gibbs).isPrefixOf n ||
    (`ThermalSeparability).isPrefixOf n || n == `RevisedDraft

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let target ← match args with
    | [] => pure `JointAreaLaws
    | ["--revised"] => pure `RevisedDraft
    | _ => throw <| IO.userError "Usage: lean --run Replay.lean [--revised]"
  let source ← importModules #[{module := target}] {}
  let mut deps : Array Import := #[]
  for n in source.header.moduleNames, m in source.header.moduleData do
    if localModule n then
      for i in m.imports do
        unless localModule i.module || deps.any (·.module == i.module) do
          deps := deps.push i
  let mut dst ← importModules deps {}
  if dst.header.moduleNames.any (fun n => localModule n) then
    throw <| IO.userError "Loaded a project module in the receiving environment"
  IO.println s!"Beginning kernel replay, with {deps.size} direct external imports"
  (← IO.getStdout).flush
  let mut modules := 0
  let mut constants := 0
  let mut proofs := 0
  let mut generated := 0
  for n in source.header.moduleNames, m in source.header.moduleData do
    if localModule n then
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
      if modules % 100 == 0 then
        IO.println s!"Replayed {modules} modules, {constants} declarations so far"
        (← IO.getStdout).flush
  unless modules > 0 && proofs > 0 do
    throw <| IO.userError "No project theorems checked"
  IO.println s!"Excluded {generated} generated ._unsafe_rec implementation helpers, under the Lean replay rule."
  IO.println s!"Kernel replay passed for {modules} modules and {constants} declarations, including {proofs} theorem constants."
