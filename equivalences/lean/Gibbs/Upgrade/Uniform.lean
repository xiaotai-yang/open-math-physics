import Gibbs.Upgrade.Theorem

/-! # Uniformity for a fixed successful scale, also after a small perturbation -/
noncomputable section
open Real Finset Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Upgrade
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Interior
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {A B : Op μ} {Y : Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b c C D L T δ ε η : ℝ}
  {d R r s n m α : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}
  {i : I ⊆ Z.sites}

/-- The admissible perturbation and decay constants are independent of the family
and of its ambient volumes. They can depend on the successful scale s. -/
theorem _root_.Gibbs.single_radius_stable_boundary (d R R' : ℕ) {J : ℝ} (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ s ≥ N,
      ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ F : Family d, Bounds F R J → BoundaryAt F (Scale.need d) s ε →
          ∀ r : ℕ, BoundaryAt (perturb F R' δ) α r (C * exp (-c*r)) := by
  obtain ⟨N,ε,x,y,v,k⟩ := single_radius_iff d R p
  refine ⟨N,ε,x,y,v,fun s j => ?_⟩
  let U : Family d := {H | ∃ F : Family d, Bounds F R J ∧ BoundaryAt F (Scale.need d) s ε ∧ H ∈ F}
  have b : Bounds U R J := by
    refine ⟨p,?_,?_⟩
    · rintro H ⟨G,g,_,o⟩
      exact g.range H o
    · rintro H ⟨G,g,_,o⟩
      exact g.incident H o
  have t : BoundaryAt U (Scale.need d) s ε := by
    rintro H ⟨G,_,u,o⟩
    exact u H o
  obtain ⟨δ,z,h⟩ := ((k U b).mpr ⟨s,j,t⟩).stable_boundary ⟨R,J,b⟩ R'
  refine ⟨δ,z,fun α => ?_⟩
  obtain ⟨C,c,m,l,f⟩ := h α
  refine ⟨C,c,m,l,fun F a g r => (f r).weaken ?_⟩
  rintro X ⟨Y,w,q⟩
  exact ⟨Y,⟨F,a,g,w⟩,q⟩

end Gibbs.Upgrade
