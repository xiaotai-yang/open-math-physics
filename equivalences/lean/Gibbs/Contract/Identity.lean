import Gibbs.Contract.Transform

/-! # A reference supported identity holds on the entire prepared input space -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}
variable {U V L M : Op (D.V Λ)} {f : Op (D.V Λ) → Op (D.V Λ)}
open Rotation Refinement Interchange
variable {W : Op (D.V Λ × G.V Λ)}


variable {Z Ω : Op (μ × κ)} {T : Op κ} {X₀ Y₀ : Op (μ × μ × κ)}

lemma on_input (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (u : act Z Ω = ρ.mat ⊗ₖ T)
    (L : Op (μ × μ × κ)) (R : Op μ) :
    read h g (L * (R ⊗ₖ Ω)) = read h g L * back Z (R ⊗ₖ T) := by
  rw [read_eq,read_eq,←Triple.turn_apply (unit g),map_mul,Triple.turn_apply,Triple.turn_apply,
    formula_on_input u,input h]

lemma vanish (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (u : act Z Ω = ρ.mat ⊗ₖ T)
    (v : X₀ * (ρ.mat ⊗ₖ Ω) = 0) : read h g X₀ * Ω = 0 := by
  have q := on_input h g u X₀ ρ.mat
  rwa [v,map_zero,←u,Direct.undo_act g,eq_comm] at q

lemma transfer (h : Alignment.Pure ρ) (g : Z ∈ unitary _) (u : act Z Ω = ρ.mat ⊗ₖ T)
    (R : Op μ) (v : X₀ * (R ⊗ₖ Ω) = Y₀ * (R ⊗ₖ Ω)) :
    read h g X₀ * back Z (R ⊗ₖ T) = read h g Y₀ * back Z (R ⊗ₖ T) := by
  rw [←on_input h g u,←on_input h g u,v]

end Gibbs.Contract
