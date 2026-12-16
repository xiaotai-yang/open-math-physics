import Gibbs.Contour.Inheritance
import Gibbs.Direct.Conclusion
import Gibbs.Nonvanishing.Conclusion
import Gibbs.Propagation.MLSI
import Gibbs.Upgrade.Uniform

/-! # Planar inheritance and consequences for the exact sampler -/
noncomputable section
namespace Gibbs

variable {F : Family 2}

theorem Boundary.planar (h : Boundary F) (b : Regular F) : Boundary (localize F) := by
  obtain ⟨_,_,r⟩ := b
  exact Contour.inheritance h r

theorem boundary_planar_iff (b : Regular F) : Boundary F ↔ Boundary (localize F) :=
  ⟨fun h => h.planar b,fun k => k.weaken (subset_localize F)⟩

theorem Qualitative.planar (h : Qualitative F) (b : Regular F) :
    Boundary (localize F) ∧ Gap (localize F) ∧ Robust (localize F) ∧ ZeroFree (localize F) := by
  have p := (h.boundary b).planar b
  exact ⟨p,p.gap b.localize,p.robust b.localize,p.zeroFree b.localize⟩

theorem MLSI.planar (m : MLSI F) (b : Regular F) :
    Boundary (localize F) ∧ Gap (localize F) ∧ Robust (localize F) ∧ ZeroFree (localize F) :=
  (m.boundary b).qualitative.planar b

end Gibbs
