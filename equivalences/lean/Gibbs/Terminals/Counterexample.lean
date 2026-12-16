import Gibbs.Terminals.Distance
import Gibbs.Static.PairMix

/-! # Planar zero-freeness does not imply robust clustering -/
namespace Gibbs

/-- Table 1 row 12, for both planar conventions. There is one regular
family whose every open cut satisfies the original complex condition
and whose original samples fail even unperturbed clustering. -/
theorem Verified.planar_zero_robust :
    ∃ F : Family 2, Regular F ∧ ¬Clusters F ∧ (ZeroFree F ∧ ¬Robust F) ∧
      ZeroFree (localize F) ∧ ¬Robust (localize F) := by
  obtain ⟨K,t⟩ := Terminals.large_penalty
  have z := Physical.all_open t.1 Terminals.plain Terminals.wire
  have n := Terminals.no_clusters t
  have r : ¬Robust (Terminals.family K) := fun h => n h.clusters
  exact ⟨Terminals.family K,Physical.regular t.1.1 _ _,n,⟨z.weaken (subset_localize _),r⟩,z,
    fun b => r (b.weaken (subset_localize _))⟩

end Gibbs
