import Gibbs.MultiSquare.Potential

/-! # Average the local alternatives, then sum over centers -/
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

lemma collect (j : H ∈ F) (h : Reads H n s δ γ η f) (b : Guard F n s K w r δ γ η a M)
    (o : SpatialGradient.Profile F s κ C D) (c : 0 < C)
    (e : Cut a ζ p) (v : Cost (Polynomial.derivative p) L)
    (u : 0 < a) (d : a ≤ 1/4) (σ : State H.Space) (i : Covers S Q l)
    (d₁ : Drop r l ε) (d₂ : Drop (K*r) l ε) :
    (a/8)^2 * sensitivity p f σ l Q ≤
      3*L^2 * (potential σ f K r S - 2*mass σ f l Q) +
      Q.card * (6*L^2*ε+6*ζ^2+tail s (w*r) l M L C) +
      (M*(2*L^2)*vol 2 (w*r))*Deflection.total H σ := by
  have m (x : Site 2) := LocalAverage.lower (r:=l) (x:=x)
    (fun y _ => point j h b o c e v u d σ l x y)
  simp only [LocalAverage.add,LocalAverage.mul,const] at m
  rw [sensitivity,Finset.mul_sum]
  apply (sum_le_sum (s:=Q) fun x _ => m x).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.mul_sum,
    ←Finset.mul_sum]
  have k := b.pos
  have y := mul_le_mul_of_nonneg_left (two_drop d₁ d₂ h.toProbe σ i)
    (show 0 ≤ 3*L^2 by positivity)
  have z := mul_le_mul_of_nonneg_left (energy σ (w*r) i) (show 0 ≤ M*(2*L^2) by positivity)
  exact (add_le_add (add_le_add y le_rfl) z).trans_eq (by ring)

end Gibbs.MultiSquare
