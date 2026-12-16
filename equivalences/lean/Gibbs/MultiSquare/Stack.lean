import Gibbs.MultiSquare.Step

/-! # A finite stack of scales, with the final square left free -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}
variable {κ : Kernel 2}
variable {B : Plan F} {P₀ A₀ A₁ P₁ : ℝ} {G : Region 2}

def Stack (B : Plan F) (θ P A : ℝ) (j t r d : ℕ) :=
  ∀ H ∈ F, ∀ f, B.field H f → ∀ (G : Region 2) (x : Site 2) (b : ℕ) (W : ℝ),
    G ⊆ ball x b → vol 2 (b+d) ≤ W →
    ∃ (Q : Region 2) (U : Op H.Space), ball x b ⊆ Q ∧ B.test H f G W U ∧ ∀ σ,
      Budget H σ U (θ*W + P/j*(B.pot σ f t (ball x (b+d)) - B.pot σ f r Q) +
        A*Deflection.total H σ)

lemma include_ball (x : Site 2) (r s : ℕ) : ball x r ⊆ ball x (r+s) :=
  fun _ j => mem_ball.mpr ((mem_ball.mp j).mono (Nat.le_add_right _ _))

lemma once (h : Step B θ P₀ A₀ r l) : Stack B θ P₀ A₀ 1 r l (2*(B.K*l)) := by
  intro H j f k G x b W i m
  let Q := ball x (b+B.K*l)
  have t : Covers (ball x (b+2*(B.K*l))) Q (B.K*l) :=
    widen x (by omega)
  have u : Covers Q G (B.K*l) := fun y p => widen x le_rfl y (i p)
  have q : (Q.card:ℝ) ≤ W :=
    (volume x _).le.trans ((side (by omega : b+B.K*l ≤ b+2*(B.K*l))).trans m)
  obtain ⟨U,g,e⟩ := h H j f k G Q _ W t u q
  exact ⟨Q,U,include_ball _ _ _,g,fun σ => by rw [Nat.cast_one,div_one]; exact e σ⟩

lemma weight (j : ℕ) : (j:ℝ)/(j+1)+1/(j+1) = 1 := by
  rw [←add_div,div_self (by positivity)]

lemma telescope (p : 0 < j) (a b c z t D E P : ℝ) :
    (j:ℝ)/(j+1)*(t+P/j*(a-b)+D*z) + 1/(j+1)*(t+P*(b-c)+E*z) =
      t+P/((j+1:ℕ):ℝ)*(a-c) + ((j:ℝ)/(j+1)*D + 1/(j+1)*E)*z := by
  push_cast
  field_simp
  ring

end Gibbs.MultiSquare
