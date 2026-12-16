import Gibbs.Layer.Average
import Gibbs.Rotated.Pointwise

/-! # An idle Pauli acts on both legs of a Gibbs vector by conjugation -/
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

lemma commute (S : State μ) (w : C ∈ unitary _) (g : Commute C S.mat) (f : ℝ → ℝ) :
    Commute C (S.eval f) := by
  have h : (S.conjBy w).mat = S.mat := by
    rw [State.mat,State.eval_conjBy]
    change C * S.mat * Cᴴ = _
    rw [g.eq,Matrix.mul_assoc,show C * Cᴴ = 1 from w.2,Matrix.mul_one]
  have l := State.eval_congr _ _ h f
  rw [State.eval_conjBy] at l
  have b := congrArg (· * C) l
  dsimp only at b
  rw [Matrix.mul_assoc _ Cᴴ,show Cᴴ*C = 1 from w.1,Matrix.mul_one] at b
  exact b

def both (C : Op μ) := C ⊗ₖ Cᵀ

lemma both_ket [Nonempty μ] (g : Commute D.mat C) (w : C ∈ unitary _) (X : Op μ) :
    both C * Lift.ket D X = Lift.ket D (C*X*C) := by
  have b := commute _ w (Layer.density g) sqrt
  rw [both,Lift.ket,Lift.ket,vec_action,transpose_transpose]
  simp only [Matrix.mul_assoc,b.eq]


end Gibbs.Idle
