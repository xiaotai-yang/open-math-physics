import Gibbs.MultiSquare.Stack

/-! # Appending a scale cancels the old terminal potential exactly -/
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

lemma append (k : 0 < j) (u : Stack B θ P₀ A₀ j t₀ r d₀) (v : Step B θ P₀ A₁ r l) :
    Stack B θ P₀ ((j:ℝ)/(j+1)*A₀+1/(j+1)*A₁) (j+1) t₀ l (2*(B.K*l)+d₀) := by
  intro H i f h G x b W g m
  let Q := ball x (b+B.K*l)
  rw [←Nat.add_assoc] at m
  obtain ⟨S,U,o,y,z⟩ := u H i f h G x _ W (g.trans (include_ball x b (2*(B.K*l)))) m
  have t : Covers S Q (B.K*l) :=
    fun y l' => (widen x (show b+B.K*l+B.K*l ≤ b+2*(B.K*l) by omega) y l').trans o
  have n : Covers Q G (B.K*l) := fun y p => widen x le_rfl y (g p)
  have q : (Q.card:ℝ) ≤ W := (volume x _).le.trans
    ((side (by omega : b+B.K*l ≤ b+2*(B.K*l)+d₀)).trans m)
  obtain ⟨V,a,e⟩ := v H i f h G Q _ W t n q
  have p₁ : 0 ≤ (j:ℝ)/(j+1) := by positivity
  have p₂ : 0 ≤ 1/((j:ℝ)+1) := by positivity
  refine ⟨Q,_,include_ball _ _ _,y.mix p₁ p₂ (weight j) a,?_⟩
  intro σ
  have r := mix_cost p₁ p₂ (weight j) (z σ) (e σ)
  rw [telescope k,Nat.add_assoc b] at r
  exact r

lemma iterate (h : ∀ᶠ r : ℕ in atTop, ∃ A : ℝ, ∀ᶠ l : ℕ in atTop, Step B θ P₀ A r l)
    (j : ℕ) :
    ∃ (A : ℝ) (t r d : ℕ), Stack B θ P₀ A (j+1) t r d ∧
      ∃ E : ℝ, ∀ᶠ l : ℕ in atTop, Step B θ P₀ E r l := by
  induction j with
  | zero =>
    obtain ⟨t,A,k⟩ := h.exists
    obtain ⟨r,p,q⟩ := (k.and h).exists
    exact ⟨_,_,_,_,once p,q⟩
  | succ j m =>
    obtain ⟨A,t,r,d,l,E,o⟩ := m
    obtain ⟨s,p,q⟩ := (o.and h).exists
    exact ⟨_,_,_,_,append (Nat.succ_pos _) l p,q⟩

end Gibbs.MultiSquare
