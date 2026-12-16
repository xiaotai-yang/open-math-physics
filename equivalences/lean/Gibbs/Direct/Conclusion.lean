import Gibbs.Direct.GapAt
import Gibbs.Direct.Ready
import Gibbs.Spectral.Clustering
import Gibbs.Static.Boundary
import Gibbs.Refinement.Preparation

/-! # A stable uniform CKG gap and robust exponential clustering -/
noncomputable section
open Filter
namespace Gibbs
open Direct

variable {d : ℕ} {F : Family d}

/-- Qualitative boundary insensitivity on the given family suffices in every dimension. -/
theorem Qualitative.gap (q : Qualitative F) (h : Regular F) : Gap F := by
  obtain ⟨R,J,b⟩ := h
  have r : Regular F := ⟨R,J,b⟩
  obtain ⟨A,a,y,z,m⟩ := double_profile b (q.stretched r)
  obtain ⟨C,c,p,u,t⟩ := q.exact_preparation r
  obtain ⟨D,e,v,w,k⟩ := Parent.localization d R b.nonneg
  obtain ⟨s,x,g⟩ := (m.and (available d R b.nonneg y z p u v w)).exists
  exact fixed_radius b x v w (fun H i => k H (b.range H i) (b.incident H i)) p t g

theorem Boundary.gap (q : Boundary F) (h : Regular F) : Gap F := q.qualitative.gap h

theorem Qualitative.stable_gap (q : Qualitative F) (h : Regular F) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Gap (perturb F R δ) := by
  obtain ⟨δ,p,y⟩ := q.stable h R
  exact ⟨δ,p,y.gap (h.perturb p.le)⟩

theorem Qualitative.robust (q : Qualitative F) (h : Regular F) : Robust F := by
  intro R
  obtain ⟨δ,p,y⟩ := q.stable_gap h R
  exact ⟨δ,p,y.clusters (h.perturb p.le)⟩

/-- Applies verbatim with F replaced by the family of open restrictions. -/
theorem Boundary.robust (q : Boundary F) (h : Regular F) : Robust F :=
  q.qualitative.robust h

end Gibbs
