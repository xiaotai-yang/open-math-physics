import Gibbs.MultiSquare.Test

/-! # Pressure controls the full sum for any state at surface entropy cost -/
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
variable {t₀ r₀ d₀ : ℕ}

def loss (B : Plan F) := 2*B.a+(2/B.a)*B.η

def area (α : ℕ) := vol 2 (α+2)

lemma area_pos (α : ℕ) : 0 < area α := vol_pos _ _

lemma volume (α r d : ℕ) (z : 0 < r) (l : d ≤ r) :
    vol 2 ((α+1)*r+d) ≤ area α*(r:ℝ)^2 := by
  apply le_trans _ (Watch.scale z (α+2))
  apply side
  rw [Nat.add_mul,Nat.add_mul]
  omega

lemma signal (w : Bounds F R J) (g : Gap F) (B : Plan F) (α : ℕ) (v : 0 < L) (z : 0 < u) :
    ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ f, B.field H f →
      ∀ (G : Region 2) (x : Site 2), G ⊆ ball x ((α+1)*r) →
      ∀ σ : State H.Space, σ.entropy H.target ≤ L*r →
      SpatialGradient.signal f G σ ≤ (u+loss B*area α)*(r:ℝ)^2 := by
  have p := area_pos α
  obtain ⟨ε,o,h⟩ := Deflection.uniform g z p v
  obtain ⟨A,d,k⟩ := cheap w B (div_pos o p)
  filter_upwards [h A,eventually_gt_atTop 0,eventually_ge_atTop d] with r t r₁ l H j f y G x i σ m
  obtain ⟨U,q,b⟩ := k H j _ y G _ _ _ i (volume α r d r₁ l)
  have e : (ε/area α)*(area α*(r:ℝ)^2) = ε*(r:ℝ)^2 := by
    rw [←mul_assoc,div_mul_cancel₀ _ p.ne']
  have a := t H j U q.herm q.size (fun τ => by rw [←e];exact b τ) σ m
  apply (q.read σ).trans
  rw [add_mul u,mul_assoc (loss B)]
  exact add_le_add (by linarith only [a]) le_rfl

end Gibbs.MultiSquare
