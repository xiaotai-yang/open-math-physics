import Gibbs.Double.Distance
import Gibbs.Remote.Tensor

/-! # Product states and error addition -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State μ} {δ ε : ℝ}

lemma partial_left (η : State κ) (A : Op (μ × κ)) :
    ∃ B : Op μ, ∀ τ : State μ, (τ.prod η).mean A = τ.mean B := by
  induction A using tensor_induction with
  | zero => exact ⟨0,by simp⟩
  | add A C i j =>
    obtain ⟨X,x⟩ := i
    obtain ⟨Y,y⟩ := j
    exact ⟨X+Y,fun τ => by rw [State.mean_add,x,y,State.mean_add]⟩
  | tensor X Y =>
    exact ⟨η.mean Y • X,fun τ => by rw [State.prod_mean,State.mean_smul,mul_comm]⟩

lemma partial_right (ρ : State μ) (A : Op (μ × κ)) :
    ∃ B : Op κ, ∀ τ : State κ, (ρ.prod τ).mean A = τ.mean B := by
  induction A using tensor_induction with
  | zero => exact ⟨0,by simp⟩
  | add A C i j =>
    obtain ⟨X,x⟩ := i
    obtain ⟨Y,y⟩ := j
    exact ⟨X+Y,fun τ => by rw [State.mean_add,x,y,State.mean_add]⟩
  | tensor X Y =>
    exact ⟨ρ.mean X • Y,fun τ => by rw [State.prod_mean,State.mean_smul]⟩

lemma Within.both {η ω : State κ} (h : Within ρ σ δ) (k : Within η ω ε) :
    Within (ρ.prod η) (σ.prod ω) (δ+ε) := by
  apply Within.trans (σ := σ.prod η)
  · exact (state_contraction (T := fun τ : State μ => τ.prod η) (partial_left η) ρ σ).trans h
  · exact (state_contraction (T := fun τ : State κ => σ.prod τ) (partial_right σ) η ω).trans k

end Double
end Gibbs
