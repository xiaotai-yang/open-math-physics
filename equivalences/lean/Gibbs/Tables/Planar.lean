import Gibbs.MultiSquare.Gap
import Gibbs.Tables.Robust

/-! # Six equivalent properties in the plane, with inheritance -/
namespace Gibbs
variable {F : Family 2}

theorem Gap.planar_mlsi (h : Gap F) (u : Regular F) : MLSI F := (h.planar_boundary u).mlsi u

theorem Rapid.planar_mlsi (h : Rapid F) (u : Regular F) : MLSI F := h.gap.planar_mlsi u

theorem gap_iff_mlsi (u : Regular F) : Gap F ↔ MLSI F :=
  ⟨fun h => h.planar_mlsi u, MLSI.gap⟩

theorem rapid_iff_mlsi (u : Regular F) : Rapid F ↔ MLSI F :=
  ⟨fun h => h.planar_mlsi u, fun h => h.rapid u⟩

theorem gap_planar_iff (u : Regular F) : Gap F ↔ Gap (localize F) :=
  (gap_iff_mlsi u).trans ((mlsi_planar_iff u).trans (gap_iff_mlsi u.localize).symm)

theorem rapid_planar_iff (u : Regular F) : Rapid F ↔ Rapid (localize F) :=
  (rapid_iff_mlsi u).trans ((mlsi_planar_iff u).trans (rapid_iff_mlsi u.localize).symm)

def Six (F : Family 2) : Prop :=
  (Gap F ↔ Rapid F) ∧ (Rapid F ↔ MLSI F) ∧ (MLSI F ↔ CompleteMLSI F) ∧
  (CompleteMLSI F ↔ Boundary F) ∧ (Boundary F ↔ Robust F)

theorem Verified.six (u : Regular F) : Six F :=
  ⟨(gap_iff_mlsi u).trans (rapid_iff_mlsi u).symm,rapid_iff_mlsi u,mlsi_iff_complete u,
    (mlsi_iff_complete u).symm.trans (boundary_iff_mlsi u).symm,(robust_iff_boundary u).symm⟩

/-- Table 1, rows 5 and 6, and Table 2, rows 1 and 2, in dimension two. -/
theorem Verified.planar_four (u : Regular F) :
    (Rapid F → MLSI F) ∧ (Gap F → MLSI F) ∧
    (Rapid (localize F) → MLSI (localize F)) ∧ (Gap (localize F) → MLSI (localize F)) ∧
    (Gap F ↔ Gap (localize F)) ∧ (Rapid F ↔ Rapid (localize F)) :=
  ⟨(rapid_iff_mlsi u).mp,(gap_iff_mlsi u).mp,(rapid_iff_mlsi u.localize).mp,
    (gap_iff_mlsi u.localize).mp,gap_planar_iff u,rapid_planar_iff u⟩

theorem Verified.planar_full (u : Regular F) :
    Six F ∧ Six (localize F) ∧ (Gap F ↔ Gap (localize F)) ∧
      (Rapid F ↔ Rapid (localize F)) ∧ (MLSI F ↔ MLSI (localize F)) ∧
      (CompleteMLSI F ↔ CompleteMLSI (localize F)) ∧
      (Boundary F ↔ Boundary (localize F)) ∧ (Robust F ↔ Robust (localize F)) :=
  ⟨six u,six u.localize,gap_planar_iff u,rapid_planar_iff u,mlsi_planar_iff u,
    complete_planar_iff u,boundary_planar_iff u,robust_planar_iff u⟩

end Gibbs
