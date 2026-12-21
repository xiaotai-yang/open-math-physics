import JointAreaLaws
import Lean.Util.CollectAxioms

/-!
# Dependency audit for the joint area laws

Run `lake env lean Audit.lean` after `lake build`. The stand-alone
archive selects only the names in the distillation development. Both
editions audit every local declaration. This uses the same
transitive axiom collector as Lean's print command, sharing the traversal
between roots. It includes generated declarations and the imported local
Gibbs modules. A missing result, a new axiom or a proof placeholder fails
the check. The traversal follows the approach in the Gibbs project's audit.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut localRoots : NameSet := {}
  let mut modules := 0
  let mut gibbs := 0
  let mut supplement := 0
  let mut proofs := 0
  for n in env.header.moduleNames, m in env.header.moduleData do
    let own := (`JointAreaLaws).isPrefixOf n
    let extra := (`ThermalSeparability).isPrefixOf n || n == `RevisedDraft
    if own || extra || (`Gibbs).isPrefixOf n then
      if own then modules := modules + 1
      else if extra then supplement := supplement + 1
      else gibbs := gibbs + 1
      for c in m.constants do
        roots := roots.push c.name
        if own || extra then localRoots := localRoots.insert c.name
        if own then
          if let .thmInfo _ := c then proofs := proofs + 1
        if let .axiomInfo _ := c then
          throwError "Local axiom {c.name} in {n}"
  if modules == 0 || gibbs == 0 || proofs == 0 then
    throwError "The library or its local dependencies were missing"
  let walk : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, st) := (walk.run env).run {}
  for a in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {modules} JointAreaLaws modules with {proofs} theorem constants, including generated declarations."
  logInfo m!"Included {gibbs} local Gibbs modules. Visited {st.visited.size} distinct constants from {roots.size} roots."
  logInfo m!"Transitive axiom set = {st.axioms}"
  let checkPaper := true
  let mut required : Array Name := #[
    `JointAreaLaws.Box.Local.partition_function,
    `JointAreaLaws.Box.Local.gibbs_matrix,
    `JointAreaLaws.Box.Local.physical,
    `JointAreaLaws.reflected_entropy,
    `JointAreaLaws.Distill.LOCC.average,
    `JointAreaLaws.Distill.Corrects.risk,
    `JointAreaLaws.Distill.css,
    `JointAreaLaws.Distill.Decoder.rate,
    `JointAreaLaws.Distill.Decoder.screened_rate,
    `JointAreaLaws.Distill.Supply.robust,
    `JointAreaLaws.Lower.Tape.coherent_cut,
    `JointAreaLaws.Lower.Tape.cold_decoder,
    `JointAreaLaws.Lower.Tape.chain_supply,
    `JointAreaLaws.Distill.Width.diameter,
    `JointAreaLaws.Distill.Grid.boundary,
    `JointAreaLaws.Distill.lower_bound,
    `JointAreaLaws.distillable_chain,
    `JointAreaLaws.distillable_rectangle,
    `JointAreaLaws.Distill.ED_le,
    `JointAreaLaws.Distill.ED_zero,
    `JointAreaLaws.Distill.ED_bell,
    `JointAreaLaws.Distill.Distills.bound,
    `JointAreaLaws.Distill.ED_le_EN,
    `JointAreaLaws.Distill.EN_le_reflected,
    `JointAreaLaws.entanglement_area_law,
    `JointAreaLaws.distillable_entanglement]
  if checkPaper then
    required := required ++ #[
      `JointAreaLaws.mutual_information,
      `JointAreaLaws.conditional_mutual_information,
      `JointAreaLaws.conditional_separation,
      `JointAreaLaws.matching_line,
      `JointAreaLaws.matching_plane,
      `JointAreaLaws.matching_lower_bounds,
      `JointAreaLaws.simultaneous_lower_bounds,
      `JointAreaLaws.matching_from_simultaneous,
      `JointAreaLaws.thermal_area_law,
      `JointAreaLaws.thermal_log,
      `JointAreaLaws.real_time_locality,
      `JointAreaLaws.gibbs_simulation,
      `JointAreaLaws.correlator_simulation,
      `JointAreaLaws.Train.mps_eq,
      `JointAreaLaws.Train.mpo_eq,
      `JointAreaLaws.Input.full_heat,
      `JointAreaLaws.Input.full_correlators,
      `JointAreaLaws.dynamical_schmidt,
      `JointAreaLaws.Box.Local.clock,
      `JointAreaLaws.Box.Local.physical_excess,
      `JointAreaLaws.Box.Local.centered_partition,
      `JointAreaLaws.Box.Local.centered_otoc,
      `JointAreaLaws.Box.Local.no_uniform_logZ,
      `JointAreaLaws.Box.Local.no_uniform_logZ_budget,
      `JointAreaLaws.Input.heat_with_origin,
      `JointAreaLaws.GrowthRates.power_bound,
      `JointAreaLaws.GrowthRates.almost_linear,
      `JointAreaLaws.Manuscript.theorem1,
      `JointAreaLaws.Manuscript.theorem2,
      `JointAreaLaws.Manuscript.theorem3,
      `JointAreaLaws.Manuscript.proposition1,
      `JointAreaLaws.Manuscript.proposition2,
      `JointAreaLaws.Manuscript.corollary1,
      `JointAreaLaws.Manuscript.corollary2,
      `JointAreaLaws.Manuscript.corollary3,
      `JointAreaLaws.Manuscript.corollary4,
      `JointAreaLaws.paper]
  if supplement > 0 then
    logInfo m!"Included {supplement} additional modules for the revised draft."
    required := required ++ #[
      `ThermalSeparability.distance_minimum,
      `ThermalSeparability.thermal_separation,
      `JointAreaLaws.Manuscript.inner_le_edges,
      `JointAreaLaws.Manuscript.theorem4,
      `JointAreaLaws.Manuscript.revised]
  for n in required do
    unless localRoots.contains n && st.visited.contains n do
      throwError "The traversal missed {n}"
    let some (.thmInfo _) := env.checked.get.find? n
      | throwError "Expected a theorem at {n}"
    logInfo m!"Verified {n}"
