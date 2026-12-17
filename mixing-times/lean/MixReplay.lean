import Lean
import LeanChecker.Replay

/-!
# Optional kernel replay of all Magnets declarations, without re-elaboration

Run with `lake env lean --run MixReplay.lean` after `lake build Magnets`.
Load only the external dependencies in the receiving environment. Use the
Lean toolchain's checker to replay the project modules in dependency order.
This extra check uses Lean's kernel, the same kernel as the original build.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Magnets}] {}
  let mut deps : Array Import := #[]
  for n in source.header.moduleNames, m in source.header.moduleData do
    if (`Magnets).isPrefixOf n then
      for i in m.imports do
        unless (`Magnets).isPrefixOf i.module || deps.any (·.module == i.module) do
          deps := deps.push i
  let mut dst ← importModules deps {}
  if dst.header.moduleNames.any (fun n => (`Magnets).isPrefixOf n) then
    throw <| IO.userError "Loaded a Magnets module in the receiving environment"
  IO.println s!"Beginning kernel replay, with {deps.size} direct external imports"
  (← IO.getStdout).flush
  let mut modules := 0
  let mut constants := 0
  let mut proofs := 0
  let mut generated := 0
  for n in source.header.moduleNames, m in source.header.moduleData do
    if (`Magnets).isPrefixOf n then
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
