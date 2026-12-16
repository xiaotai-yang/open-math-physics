import Gibbs.Tables.Restrictions

/-! # One successful radius yields a uniform complete entropy rate -/
noncomputable section
namespace Gibbs
variable {d : ℕ} {F : Family d}

theorem single_radius_complete (d R : ℕ) {J : ℝ} (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ F : Family d, Bounds F R J →
      (CompleteMLSI F ↔ ∃ s ≥ N, BoundaryAt F (Scale.need d) s ε) := by
  obtain ⟨N,ε,x,y,e,k⟩ := single_radius_iff d R p
  exact ⟨N,ε,x,y,e,fun F b => (qualitative_iff_complete ⟨R,J,b⟩).symm.trans (k F b)⟩

/-- Thresholds precede the successful scale. Both the perturbation radius
and the entropy rate precede the family, sample and memory. -/
theorem single_radius_stable_complete (d R R' : ℕ) {J : ℝ} (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ s ≥ N,
      ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧
        ∀ F : Family d, Bounds F R J → BoundaryAt F (Scale.need d) s ε →
          ∀ H ∈ perturb F R' δ, CompleteAt H.sampler H.target α := by
  obtain ⟨N,ε,x,y,v,k⟩ := single_radius_complete d R p
  refine ⟨N,ε,x,y,v,fun s j => ?_⟩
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
  have m := ((k T b).mpr ⟨s,j,t⟩).ordinary
  obtain ⟨δ,i,α,u,g⟩ := m.stable_complete ⟨R,J,b⟩ R'
  refine ⟨δ,α,i,u,?_⟩
  rintro F q l H ⟨S,a,o⟩
  exact g H ⟨S,⟨F,q,l,a⟩,o⟩

end Gibbs
