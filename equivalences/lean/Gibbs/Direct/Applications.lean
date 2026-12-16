import Gibbs.Direct.Conclusion
import Gibbs.Propagation.MLSI
import Gibbs.Propagation.LocalRapid

/-! # Applications on the original and restricted families -/
noncomputable section
open Filter
namespace Gibbs
open Direct

variable {d : ℕ} {F : Family d}

theorem local_boundary_robust (h : Regular F) (p : Boundary (localize F)) :
    Robust (localize F) := p.robust h.localize

theorem MLSI.robust (p : MLSI F) (h : Regular F) : Robust F := (p.boundary h).robust h

theorem local_rapid_robust (h : Regular F) (m : Rapid (localize F)) :
    Robust (localize F) := local_boundary_robust h (local_rapid_boundary h m)

/-- A uniform single-scale criterion. The gap is chosen before the family. -/
theorem single_radius_gap (d R : ℕ) {J : ℝ} (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ s ≥ N, ∃ γ : ℝ, 0 < γ ∧
      ∀ F : Family d, Bounds F R J → BoundaryAt F (Scale.need d) s ε →
        ∀ H ∈ F, GapAt H.sampler H.target γ := by
  obtain ⟨N,ε,x,y,v,k⟩ := single_radius_iff d R p
  refine ⟨N,ε,x,y,v,fun s i => ?_⟩
  let T : Family d := {H | ∃ F : Family d, Bounds F R J ∧ BoundaryAt F (Scale.need d) s ε ∧ H ∈ F}
  have b : Bounds T R J := by
    refine ⟨p,?_,?_⟩
    · rintro H ⟨G,g,_,o⟩
      exact g.range H o
    · rintro H ⟨G,g,_,o⟩
      exact g.incident H o
  have t : BoundaryAt T (Scale.need d) s ε := by
    rintro H ⟨G,_,u,o⟩
    exact u H o
  obtain ⟨γ,g,u⟩ := ((k T b).mpr ⟨s,i,t⟩).gap ⟨R,J,b⟩
  exact ⟨γ,g,fun F a j H m => u H ⟨F,a,j,m⟩⟩

end Gibbs
