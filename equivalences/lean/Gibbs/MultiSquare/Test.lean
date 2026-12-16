import Gibbs.MultiSquare.Append

/-! # One test with arbitrarily small cost per unit area -/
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

lemma length (P : ℝ) (t : 0 < θ) : ∃ j : ℕ, P/((j+1:ℕ):ℝ)*2 ≤ θ := by
  obtain ⟨j,g⟩ := exists_nat_gt (P*2/θ)
  refine ⟨j,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have i := (div_lt_iff₀' t).mp g
  push_cast
  linarith

lemma pay {P X Y E : ℝ} (p : 0 ≤ P) (q : P*2 ≤ θ)
    (v : 0 ≤ W) (i : X ≤ 2*W) (k : 0 ≤ Y) :
    θ*W + P*(X-Y)+E ≤ (θ+θ)*W + E := by
  rw [add_mul]
  apply add_le_add (add_le_add le_rfl _) le_rfl
  calc
    _ ≤ P*(2*W) := mul_le_mul_of_nonneg_left ((sub_le_self X k).trans i) p
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right q v

theorem cheap (w : Bounds F R J) (B : Plan F) (u : 0 < ε) :
    ∃ (A : ℝ) (d : ℕ), ∀ H ∈ F, ∀ f, B.field H f →
      ∀ (G : Region 2) (x : Site 2) (b : ℕ) (W : ℝ),
      G ⊆ ball x b → vol 2 (b+d) ≤ W →
      ∃ U : Op H.Space, B.test H f G W U ∧ ∀ σ,
        Budget H σ U (ε*W + A*Deflection.total H σ) := by
  obtain ⟨P,p,h⟩ := progression w B (half_pos u)
  obtain ⟨j,t⟩ := length P (half_pos u)
  obtain ⟨A,k,r,d,v,_⟩ := iterate h j
  refine ⟨A,d,?_⟩
  intro H i f y G x b W g m
  obtain ⟨Q,U,_,o,z⟩ := v H i f y G x b W g m
  refine ⟨U,o,?_⟩
  intro σ
  have l := potential_le y.toProbe σ B.K k (ball x (b+d))
  rw [volume] at l
  have a := l.trans (mul_le_mul_of_nonneg_left m zero_le_two)
  apply (z σ).mono
  have e := pay (by positivity) t ((vol_pos _ _).le.trans m)
    a (potential_nonneg σ f B.K r Q) (E:=A*Deflection.total H σ)
  rwa [add_halves] at e

end Gibbs.MultiSquare
