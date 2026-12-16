import Gibbs.MultiSquare.Collect

/-! # Convert the drop in potential to a bound on all site gradients -/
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

def rate (a C : ℝ) := 2*C^2 / (a/8)^2
def price (a C L : ℝ) := rate a C * (3*L^2)
def fee (a C L M : ℝ) (w : ℕ) := rate a C * (M*(2*L^2)*vol 2 w)
def error (s w l : ℕ) (a C L M N D ε ζ : ℝ) :=
  rate a C * (6*L^2*ε+6*ζ^2+tail s w l M L C) + 2*(N*D/vol 2 l)^2

lemma rate_pos (u : 0 < a) (c : 0 < C) : 0 < rate a C := by unfold rate; positivity

lemma charge {X Y Z T E : ℝ} (u : 0 < a) (c : 0 < C)
    (m : (a/8)^2 * X ≤ 3*L^2*Y + Z*(6*L^2*ε+6*ζ^2+T) + (M*(2*L^2)*W)*E) :
    2*C^2*X + Z*β ≤ price a C L * Y + Z*(rate a C * (6*L^2*ε+6*ζ^2+T)+β) +
      (rate a C * (M*(2*L^2)*W))*E := by
  have k := mul_le_mul_of_nonneg_left m (rate_pos u c).le
  rw [←mul_assoc,rate,div_mul_cancel₀ _ (by positivity)] at k
  exact (add_le_add k le_rfl).trans_eq (by unfold price rate;ring)

lemma bill (j : H ∈ F) (h : Reads H n s δ γ η f) (b : Guard F n s K w r δ γ η a M)
    (o : SpatialGradient.Profile F s κ C D) (c : 0 < C) (t : 0 < D)
    (e : Cut a ζ p) (v : Cost (Polynomial.derivative p) L) (m : Cost p N)
    (u : 0 < a) (d : a ≤ 1/4) (σ : State H.Space) (i : Covers S Q l)
    (d₁ : Drop r l ε) (d₂ : Drop (K*r) l ε) (q : error s (w*r) l a C L M N D ε ζ ≤ θ) :
    Budget H σ (layer p f l Q)
      (price a C L * (potential σ f K r S - 2*mass σ f l Q) +
      Q.card * θ + fee a C L M (w*r)*Deflection.total H σ) := by
  apply (o.cost t j h.toProbe m σ l Q).mono
  apply (charge u c (collect j h b o c e v u d σ i d₁ d₂)).trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _))) le_rfl

end Gibbs.MultiSquare
