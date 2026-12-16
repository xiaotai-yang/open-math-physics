import Gibbs.Sweep.Boundary
import Gibbs.Tables.Restrictions

/-! # Planar robust clustering and inheritance on all open restrictions -/
namespace Gibbs
variable {F : Family 2}

theorem robust_iff_boundary (u : Regular F) : Robust F ↔ Boundary F :=
  ⟨fun k => k.planar_boundary u,fun k => k.robust u⟩

theorem robust_iff_mlsi (u : Regular F) : Robust F ↔ MLSI F :=
  (robust_iff_boundary u).trans (boundary_iff_mlsi u)

theorem robust_planar_iff (u : Regular F) : Robust F ↔ Robust (localize F) :=
  (robust_iff_boundary u).trans
    ((boundary_planar_iff u).trans (robust_iff_boundary u.localize).symm)

theorem Robust.planar_zeroFree (k : Robust F) (u : Regular F) : ZeroFree F :=
  (k.planar_boundary u).zeroFree u

/-- Table 1 rows 9 and 11 in dimension two, with both choices of family,
and the planar inheritance in Table 2 row 5. -/
theorem Verified.planar_robust (u : Regular F) :
    (Robust F ↔ Boundary F) ∧ (Robust F → ZeroFree F) ∧
    (Robust (localize F) ↔ Boundary (localize F)) ∧
    (Robust (localize F) → ZeroFree (localize F)) ∧
    (Robust F ↔ Robust (localize F)) :=
  ⟨robust_iff_boundary u,fun k => k.planar_zeroFree u,
    robust_iff_boundary u.localize,fun k => k.planar_zeroFree u.localize,
    robust_planar_iff u⟩

end Gibbs
