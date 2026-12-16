import Gibbs.Contour.Consequences
import Gibbs.Direct.Applications
import Gibbs.Sheet.Counterexamples

/-! # The fully checked rows and one-way implications in the two tables -/
namespace Gibbs.Verified

variable {d : ℕ} {F : Family d}

/-- Table 1, rows 3, 4, 8 and 10 in the order of the manuscript. -/
def FourRows (F : Family d) : Prop :=
  (MLSI F → Rapid F) ∧ (Rapid F → Gap F) ∧
  (Boundary F → Robust F) ∧ (Boundary F → ZeroFree F)

theorem four (u : Regular F) : FourRows F :=
  ⟨fun m => m.rapid u, Rapid.gap, fun b => b.robust u, fun b => b.zeroFree u⟩

/-- These four rows apply to both families in every dimension. -/
theorem both (u : Regular F) : FourRows F ∧ FourRows (localize F) :=
  ⟨four u,four u.localize⟩

/-- Table 1, right-to-left halves of rows 1 and 2. -/
theorem reverse (u : Regular F) :
    (MLSI F → Boundary F) ∧ (CompleteMLSI F → MLSI F) :=
  ⟨fun m => m.boundary u,CompleteMLSI.ordinary⟩

theorem directions (u : Regular F) :
    ((MLSI F → Boundary F) ∧ (CompleteMLSI F → MLSI F)) ∧
    ((MLSI (localize F) → Boundary (localize F)) ∧
      (CompleteMLSI (localize F) → MLSI (localize F))) :=
  ⟨reverse u,reverse u.localize⟩

/-- The intermediate conclusion for the local case of Table 1, row 5. -/
theorem localRapid (u : Regular F) : Rapid (localize F) → Boundary (localize F) :=
  local_rapid_boundary u

/-- Table 2, row 4 in dimension two. -/
theorem planar {F : Family 2} (u : Regular F) :
    Boundary F ↔ Boundary (localize F) := boundary_planar_iff u

/-- Table 2, all six negative entries in dimensions at least three. -/
theorem failures (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧
      (Gap F ∧ ¬ Gap (localize F)) ∧ (Rapid F ∧ ¬ Rapid (localize F)) ∧
      (MLSI F ∧ ¬ MLSI (localize F)) ∧ (Boundary F ∧ ¬ Boundary (localize F)) ∧
      (Robust F ∧ ¬ Robust (localize F)) ∧ (ZeroFree F ∧ ¬ ZeroFree (localize F)) := by
  obtain ⟨F,u,g,r,m,_,b,c,z⟩ := restriction_counterexamples hd
  exact ⟨F,u,g,r,m,b,c,z⟩

end Gibbs.Verified
