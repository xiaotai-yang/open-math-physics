import Gibbs.Sheet.Correlation
import Gibbs.Spectral.Clustering

/-!
# Six failures of inheritance in every dimension at least three

All the positive properties hold simultaneously on the same original
family. Each negative conclusion is about the family including its open
restrictions. No implication from boundary insensitivity to MLSI is used.
-/
namespace Gibbs
namespace Sheet
variable {d : ℕ}

theorem no_local_clustering (hd : 3 ≤ d) : ¬Clusters (localize (family d)) :=
  fun h => no_pair_mixing hd h.pairMix

theorem no_local_gap (hd : 3 ≤ d) : ¬Gap (localize (family d)) :=
  fun h => no_local_clustering hd (h.clusters (regular hd).localize)

theorem no_local_rapid (hd : 3 ≤ d) : ¬Rapid (localize (family d)) :=
  fun h => no_local_gap hd h.gap

theorem no_local_mlsi (hd : 3 ≤ d) : ¬MLSI (localize (family d)) :=
  fun h => no_local_gap hd h.gap

theorem no_local_complete (hd : 3 ≤ d) : ¬CompleteMLSI (localize (family d)) :=
  fun h => no_local_mlsi hd h.ordinary

theorem no_local_boundary (hd : 3 ≤ d) : ¬Boundary (localize (family d)) :=
  fun h => no_pair_mixing hd (h.pairMix (regular hd).localize)

theorem no_local_robust (hd : 3 ≤ d) : ¬Robust (localize (family d)) :=
  fun h => no_local_clustering hd h.clusters

end Sheet

/-- A single witness for every entry of the higher-dimensional column of
the inheritance table. Complete MLSI is included as an extra conclusion. -/
theorem restriction_counterexamples {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧
      (Gap F ∧ ¬Gap (localize F)) ∧
      (Rapid F ∧ ¬Rapid (localize F)) ∧
      (MLSI F ∧ ¬MLSI (localize F)) ∧
      (CompleteMLSI F ∧ ¬CompleteMLSI (localize F)) ∧
      (Boundary F ∧ ¬Boundary (localize F)) ∧
      (Robust F ∧ ¬Robust (localize F)) ∧
      (ZeroFree F ∧ ¬ZeroFree (localize F)) :=
  ⟨Sheet.family d,Sheet.regular hd,
    ⟨Sheet.gap d,Sheet.no_local_gap hd⟩,
    ⟨Sheet.rapid hd,Sheet.no_local_rapid hd⟩,
    ⟨Sheet.mlsi d,Sheet.no_local_mlsi hd⟩,
    ⟨Sheet.complete d,Sheet.no_local_complete hd⟩,
    ⟨Sheet.boundary hd,Sheet.no_local_boundary hd⟩,
    ⟨Sheet.robust hd,Sheet.no_local_robust hd⟩,
    ⟨Sheet.zero_free d,Sheet.no_local_zero_free hd⟩⟩

end Gibbs
