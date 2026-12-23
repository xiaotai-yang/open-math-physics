import LocalExpectations
import Lean.Util.CollectAxioms

/-!
Axiom check for every declaration in the library. It fails on any axiom other than `propext`,
`Classical.choice` and `Quot.sound`, including the one behind `sorry`. Passing this check says that the
proofs are complete as stated. It does not say which results of the paper are proved: see README.md for the
results that are still hypotheses.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut decls := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`LocalExpectations).isPrefixOf name then
      count := count + 1
      decls := decls ++ data.constNames
  if decls.isEmpty then throwError "No local declarations found"
  let check := decls.forM Lean.CollectAxioms.collect
  let (_, deps) := (check.run env).run {}
  let standard := [`propext, `Classical.choice, `Quot.sound]
  for a in deps.axioms do
    unless standard.contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {decls.size} declarations from {count} modules. Axiom dependencies are {deps.axioms}."
