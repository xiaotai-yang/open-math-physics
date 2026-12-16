import Gibbs.Smear.Total

/-! # The cost is intrinsic to a doubled state -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


variable {κ : Type} [Fintype κ] [DecidableEq κ] {U : Op (μ × κ)} {τ : State κ}

lemma auxiliary (g : U ∈ unitary _) (σ : State μ) (τ : State κ) (B : Op (μ × κ)) :
    (input U g σ τ).mean (back U B) = (σ.prod τ).mean B := by
  rw [input_mean,Direction.undo g]

lemma equivalent (g : U ∈ unitary _) (σ : State μ) (τ : State κ) (B : Op (μ × κ)) :
    amp (input U g σ τ) (back U B) ^ 2 = amp (σ.prod τ) B ^ 2 := by
  rw [amp_sq,amp_sq,wt,wt,←Triple.pull_apply g,←embed_star,←map_mul,
    Triple.pull_apply,auxiliary]

lemma native (g : U ∈ unitary _) (σ : State μ) (τ : State κ) (B : Op μ) :
    amp (input U g σ τ) (back U (leftOp μ κ B)) ^ 2 = amp σ B ^ 2 := by
  rw [equivalent,amp_sq,amp_sq,wt,wt,←embed_star,←map_mul,left_test,
    State.prod_mean,State.mean_one,mul_one]

lemma neutral (g : U ∈ unitary _) {ω : State (μ × κ)} {σ : State μ} {B : Op μ}
    (e : act U ω.mat = σ.mat ⊗ₖ τ.mat) (u : B * σ.mat = 0) :
    back U (leftOp _ κ B) * ω.mat = 0 := by
  let f := Triple.turn g
  have k : Function.LeftInverse (Triple.pull g) f := Triple.pull_turn g
  apply k.injective
  rw [map_zero,map_mul]
  change act U (back U (leftOp μ κ B)) * act U ω.mat = 0
  rw [Direction.undo g,e,left_test,←mul_kronecker_mul,u,zero_kronecker]

end Gibbs.Smear
