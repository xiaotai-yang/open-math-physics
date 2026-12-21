import ThermalSeparability
import Lean.Util.CollectAxioms

/-!
Fast dependency check for the entire local library. The root imports
each proof module. Collect the transitive dependencies once, sharing
the visited set between all declarations, and fail on any unexpected
axiom. The short list below also checks the names and result types of
the main laws. Run Audit.lean for the individual signatures.
-/
open ThermalSeparability

example : SeparationLaw := thermal_separation
example : CanonicalLaw := canonical_comparison
example : InformationIncreaseLaw := information_increase
example : StripInformationLaw := strip_information
example : LowTemperatureLaw := low_temperature
example : TimeZeroLaw := time_zero

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut decls := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`ThermalSeparability).isPrefixOf name then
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
