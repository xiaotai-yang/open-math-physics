import Gibbs.LocalTest.Criterion

/-! # Conjugation as a unital embedding -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}

def turn (h : P ∈ unitary _) : Op μ →⋆ₐ[ℂ] Op μ :=
  Unitary.conjStarAlgAut ℂ (Op μ) ⟨P,h⟩

def pull (h : P ∈ unitary _) : Op μ →⋆ₐ[ℂ] Op μ :=
  turn (P := Pᴴ) (Unitary.star_mem h)

lemma turn_apply (h : P ∈ unitary _) (A : Op μ) : turn h A = act P A := rfl

lemma pull_apply (h : P ∈ unitary _) (A : Op μ) : pull h A = back P A := by
  rw [pull,turn_apply,act,conjTranspose_conjTranspose]
  rfl

lemma turn_pull (h : P ∈ unitary _) (A : Op μ) : turn h (pull h A) = A := by
  rw [turn_apply,pull_apply,undo h]

lemma pull_turn (h : P ∈ unitary _) (A : Op μ) : pull h (turn h A) = A := by
  rw [turn_apply,pull_apply,Direct.undo_act h]

lemma pull_norm (h : P ∈ unitary _) (A : Op μ) : ‖pull h A‖ = ‖A‖ := by
  rw [←act_norm h (pull h A),←turn_apply h,turn_pull]

end Gibbs.Triple
