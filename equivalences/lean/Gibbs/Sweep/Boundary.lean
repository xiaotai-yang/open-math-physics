import Gibbs.Sweep.Budget
import Gibbs.Static.PairMix

/-! # Ordinary clustering with mean agreement implies planar boundary insensitivity -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Crossing

theorem _root_.Gibbs.Crossing.MeanAgreement.sublinear (h : MeanAgreement F)
    (u : Regular F) (k : Clusters F) : Separation.Sublinear F := by
  obtain ⟨R,J,g⟩ := u
  exact ⟨buffer R,buffer_ge R,fun β s =>
    (shell h g k (Scale.need 2 * buffer R) s).frequently⟩

theorem _root_.Gibbs.Crossing.MeanAgreement.boundary (h : MeanAgreement F)
    (u : Regular F) (k : Clusters F) : Boundary F :=
  (h.sublinear u k).boundary u k

/-- Robust clustering implies boundary insensitivity in dimension two.
All hypotheses refer to the original family, with arbitrary finite baths
and no uniformity assumption over its open restrictions. -/
theorem _root_.Gibbs.Robust.planar_boundary (k : Robust F) (u : Regular F) :
    Boundary F :=
  (k.mean_agreement u).boundary u k.clusters

end Gibbs.Sweep
