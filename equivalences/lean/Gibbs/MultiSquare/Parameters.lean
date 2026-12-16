import Gibbs.MultiSquare.Average

/-! # Choose the two tolerances in the correct order -/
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
open Separation
variable {α : ℕ}

lemma choices (x : 1 ≤ M) (p : 0 < W) (q : 0 < θ) (t : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 0 < C → ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧
      (δ+C*(2*a))*W ≤ θ ∧ M*δ+C*(a+(2*a+2/a*(a/8)^2)*M) ≤ ε := by
  have j : 0 < M := zero_lt_one.trans_le x
  let δ := min (θ/2/W) (ε/2/M)
  have d : 0 < δ := by unfold δ;positivity
  have k : δ*W ≤ θ/2 := (le_div_iff₀ p).mp (min_le_left _ _)
  have l : M*δ ≤ ε/2 := (le_div_iff₀' j).mp (min_le_right _ _)
  refine ⟨δ,d,fun C u => ?_⟩
  let a := min (1/4) (min (θ/(4*C*W)) (ε/(8*C*M)))
  have v : 0 < a := by unfold a; positivity
  have f : a ≤ min (θ/(4*C*W)) (ε/(8*C*M)) := min_le_right _ _
  have b := (le_div_iff₀ (by positivity)).mp (f.trans (min_le_left _ _))
  have z := (le_div_iff₀ (by positivity)).mp (f.trans (min_le_right _ _))
  refine ⟨a,v,min_le_left _ _,by linarith,?_⟩
  have e : 2*a+2/a*(a/8)^2 ≤ 3*a := by field_simp;linarith
  have h : a+(2*a+2/a*(a/8)^2)*M ≤ 4*a*M := by
    linarith only [mul_le_mul_of_nonneg_right e j.le,le_mul_of_one_le_right v.le x]
  linarith only [l,z,mul_le_mul_of_nonneg_left h u.le]

end Gibbs.MultiSquare
