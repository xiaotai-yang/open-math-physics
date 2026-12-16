import Gibbs.Assembly.Uniform
import Gibbs.Tables.Verified

/-! # Boundary insensitivity, ordinary MLSI and complete MLSI in any dimension -/
noncomputable section
namespace Gibbs
variable {d : ℕ} {F : Family d}

theorem Boundary.complete (b : Boundary F) (u : Regular F) : CompleteMLSI F :=
  b.qualitative.complete u

theorem Boundary.mlsi (b : Boundary F) (u : Regular F) : MLSI F :=
  (b.complete u).ordinary

theorem MLSI.complete (m : MLSI F) (u : Regular F) : CompleteMLSI F :=
  (m.boundary u).complete u

theorem CompleteMLSI.boundary (m : CompleteMLSI F) (u : Regular F) : Boundary F :=
  m.ordinary.boundary u

theorem boundary_iff_mlsi (u : Regular F) : Boundary F ↔ MLSI F :=
  ⟨fun b => b.mlsi u,fun m => m.boundary u⟩

theorem mlsi_iff_complete (u : Regular F) : MLSI F ↔ CompleteMLSI F :=
  ⟨fun m => m.complete u,CompleteMLSI.ordinary⟩

theorem qualitative_iff_complete (u : Regular F) : Qualitative F ↔ CompleteMLSI F :=
  ⟨fun b => b.complete u,fun m => (m.boundary u).qualitative⟩

theorem MLSI.stable_complete (m : MLSI F) (u : Regular F) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ CompleteMLSI (perturb F R δ) := by
  obtain ⟨δ,i,h⟩ := (m.boundary u).qualitative.stable u R
  exact ⟨δ,i,h.complete (u.perturb i.le)⟩

theorem MLSI.stable (m : MLSI F) (u : Regular F) : Stable F := by
  intro R
  obtain ⟨δ,i,h⟩ := m.stable_complete u R
  exact ⟨δ,i,h.ordinary⟩

end Gibbs
