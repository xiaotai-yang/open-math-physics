import Gibbs.Upgrade.Interpolation
import Gibbs.Stretched.Equivalence

/-! # Qualitative boundary insensitivity upgrades to exponential decay -/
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

theorem _root_.Gibbs.Interior.Isolation.boundary (w : Isolation F) (g : Regular F) :
    Boundary F := by
  intro α
  obtain ⟨C,c,p,q,y⟩ := squares w g (α*32)
  exact interpolate p q y

theorem _root_.Gibbs.Qualitative.boundary (w : Qualitative F) (g : Regular F) :
    Boundary F := (w.interior g).boundary g

theorem _root_.Gibbs.boundary_iff_qualitative (g : Regular F) :
    Boundary F ↔ Qualitative F := ⟨Boundary.qualitative,fun w => w.boundary g⟩

theorem _root_.Gibbs.boundary_iff_isolation (g : Regular F) :
    Boundary F ↔ Isolation F :=
  ⟨fun h => h.qualitative.interior g,fun w => w.boundary g⟩

theorem _root_.Gibbs.single_radius_boundary (d R : ℕ) {J : ℝ} (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ F : Family d, Bounds F R J →
      (Boundary F ↔ ∃ s ≥ N, BoundaryAt F (Scale.need d) s ε) := by
  obtain ⟨N,ε,x,y,e,k⟩ := single_radius_iff d R p
  exact ⟨N,ε,x,y,e,fun F b => (boundary_iff_qualitative ⟨R,J,b⟩).trans (k F b)⟩

theorem _root_.Gibbs.Qualitative.stable_boundary (q : Qualitative F) (g : Regular F)
    (R' : ℕ) : ∃ δ : ℝ, 0 < δ ∧ Boundary (perturb F R' δ) := by
  obtain ⟨δ,p,v⟩ := q.stable g R'
  obtain ⟨R,J,b⟩ := g
  exact ⟨δ,p,v.boundary ⟨max R R',J+δ,b.perturb p.le⟩⟩

end Gibbs.Upgrade
