import Gibbs.Idle.Region

/-! # All idle observables, jointly with memory, agree with their reference values -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

lemma marginal (b : (Lift.physical R).Marginal σ) : R.Marginal σ := by
  intro T
  have k := b T
  rw [Lift.physical,State.onAlgebra_mean,FirstOrder.extend_tensor,map_one] at k
  exact k

theorem joint (w : Copy H K φ) (b : All K (H.sites.map φ) R)
    (m : (Lift.physical R).Marginal σ) {X : Op (Block K)}
    (s : Local (Layout.data n) (sdiff_subset : rest H K φ ⊆ K.sites) X)
    (B : Op κ) : R.mean (X ⊗ₖ B) = ((reference K).prod σ).mean (X ⊗ₖ B) := by
  obtain ⟨Y,g⟩ := s
  have t : sites (sdiff_subset : rest H K φ ⊆ K.sites) Y = X := g
  rw [←t,State.prod_mean,idle w]
  exact factor (pure_purification _) (support w b) (marginal m) Y B

def Sends (e : I ⊆ K.sites) {V : Op (Block K)} (v : V ∈ unitary _) :=
  ∀ A, Local (Layout.data n) (sdiff_subset : K.sites \ I ⊆ K.sites)
    (Triple.pull v (Lift.row (localOp e A)))

lemma read (v : V ∈ unitary _) (R : State (Block K × κ)) (X : Op K.Space) (B : Op κ) :
    (Lift.physical (Turn.rotate v R)).mean (X ⊗ₖ B) =
      R.mean (Triple.pull v (Lift.row X) ⊗ₖ B) := by
  rw [Lift.physical,State.onAlgebra_mean,FirstOrder.extend_tensor,Turn.rotate,
    Patch.state_mean,← Rotated.left_pull v,Triple.pull_apply,Register.back,Lift.row]


end Gibbs.Idle
