import Magnets.Pressure.Choice

/-!
# Mean local discrepancy controlled by the global entropy

The coefficient of the number of centers can be arbitrarily small.
Only the coefficient of the relative entropy changes with that choice.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

lemma estimate (b : Source δ a s D.gibbs) (w : Scale δ a t ℓ n) (p : 0 < t)
    (k : size ℓ * (9*t) ≤ u^2) (h : 0 < u) (σ : State (Bits Λ)) (I : Region 2) :
    ∑ x ∈ I, discrepancy ℓ σ D.gibbs x ≤
      (size ℓ*colors ℓ n*4/(2*u*t))*σ.entropy D.gibbs + u*I.card := by
  have x := mul_le_mul_of_nonneg_left (linearize D.gibbs σ I ℓ u) p.le
  have y := mul_le_mul_of_nonneg_left (all_diff b w σ I) (size_pos ℓ).le
  have z := mul_le_mul_of_nonneg_left k (show 0 ≤ t*I.card by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*u*t by positivity)
  rw [mul_add,← mul_assoc (2*u*t),mul_div_cancel₀ _ (show 2*u*t ≠ 0 by positivity)]
  linarith only [x,y,z]

def MeanBound (F : Family 2) : Prop :=
  ∀ (ℓ : ℕ) (u : ℝ), 0 < u → ∃ C : ℝ, 0 < C ∧
    ∀ H ∈ F, ∀ (σ : State H.Space) (I : Region 2),
      ∑ x ∈ I, discrepancy ℓ σ H.target x ≤ C*σ.entropy H.target + u*I.card

theorem average (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) :
    MeanBound (unfrustrated 2 R β J) := by
  obtain ⟨δ,a,i,j,g⟩ := source R p k
  intro ℓ u h
  obtain ⟨t,n,l,y,v⟩ := choose i j ℓ h
  have x := size_pos ℓ
  have z := colors_pos ℓ n
  refine ⟨size ℓ*colors ℓ n*4/(2*u*t),by positivity,?_⟩
  intro H m σ I
  obtain ⟨s,b⟩ := g H m
  exact estimate b y l v h σ I

end Magnets.Lee.Flow
