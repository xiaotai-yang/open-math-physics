import Gibbs.Tables.Core

/-! # Inheritance and local rapid mixing, with each family explicit -/
noncomputable section
namespace Gibbs
variable {d : ℕ} {F : Family d}

theorem local_rapid_mlsi (u : Regular F) (m : Rapid (localize F)) : MLSI (localize F) :=
  (local_rapid_boundary u m).mlsi u.localize

theorem local_rapid_iff (u : Regular F) :
    Rapid (localize F) ↔ CompleteMLSI (localize F) :=
  ⟨fun r => (local_rapid_boundary u r).complete u.localize,fun m => m.rapid u.localize⟩

theorem mlsi_planar_iff {F : Family 2} (u : Regular F) :
    MLSI F ↔ MLSI (localize F) :=
  (boundary_iff_mlsi u).symm.trans ((boundary_planar_iff u).trans (boundary_iff_mlsi u.localize))

theorem complete_planar_iff {F : Family 2} (u : Regular F) :
    CompleteMLSI F ↔ CompleteMLSI (localize F) :=
  (mlsi_iff_complete u).symm.trans ((mlsi_planar_iff u).trans (mlsi_iff_complete u.localize))

theorem mlsi_iff_local_rapid {F : Family 2} (u : Regular F) :
    MLSI F ↔ Rapid (localize F) :=
  (mlsi_planar_iff u).trans ((mlsi_iff_complete u.localize).trans (local_rapid_iff u).symm)

namespace Verified
def SevenRows (F : Family d) : Prop :=
  (Boundary F ↔ MLSI F) ∧ (MLSI F ↔ CompleteMLSI F) ∧
    (MLSI F → Stable F) ∧ FourRows F

theorem seven (u : Regular F) : SevenRows F :=
  ⟨boundary_iff_mlsi u,mlsi_iff_complete u,fun h => h.stable u,four u⟩

theorem both_seven (u : Regular F) : SevenRows F ∧ SevenRows (localize F) :=
  ⟨seven u,seven u.localize⟩

end Verified

end Gibbs
