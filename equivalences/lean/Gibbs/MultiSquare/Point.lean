import Gibbs.MultiSquare.Transport

/-! # A pointwise estimate of the squared derivative -/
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

def jump (σ : State μ) (f : Site 2 → Op μ) (K r l : ℕ) (x y : Site 2) :=
  LocalAverage.cost σ f r l x y + LocalAverage.cost σ f (K*r) l x y

def tail (s w l : ℕ) (M L C : ℝ) :=
  6*(edge s l L)^2 + M*(3 * vol 2 w * (2*(factor*(L*C/vol 2 l)^2)))

lemma combine {d A B E X Y Z v₁ v₂ : ℝ}
    (u : 0 ≤ M)
    (i : (a/4)^2*d^2 ≤ A+B+M*E)
    (j : A ≤ 3*L^2*v₁ + 3*X^2 + 3*Y^2)
    (k : B ≤ 3*L^2*v₂ + 3*X^2 + 3*Y^2)
    (t : X^2 ≤ (a/100)^2*d^2 + ζ^2)
    (g : E ≤ Z+2*L^2*W) :
    (a/8)^2*d^2 ≤ 3*L^2*(v₁+v₂) + (6*ζ^2 + (6*Y^2+M*Z)) + M*(2*L^2)*W := by
  have v := mul_le_mul_of_nonneg_left g u
  linarith only [i,j,k,t,v,sq_nonneg (a*d)]

lemma point {k : Kernel 2}
    (j : H ∈ F) (h : Reads H n s δ γ η f) (b : Guard F n s K w r δ γ η a M)
    (o : SpatialGradient.Profile F s k C D) (c : 0 < C) (e : Cut a ζ p) (v : Cost (Polynomial.derivative p) L)
    (u : 0 < a) (d : a ≤ 1/4) (σ : State H.Space) (l : ℕ) (x y : Site 2) :
    (a/8)^2 * (slope p f σ l x)^2 ≤ 3*L^2 * jump σ f K r l x y +
      (6*ζ^2 + tail s (w*r) l M L C) + M*(2*L^2)*localE H σ (w*r) y := by
  let B := act (Polynomial.derivative p) (block l f x)
  have i := b.exclude H j f h y (B*σ.eval sqrt)
  rw [←Matrix.mul_assoc (center a (block r f y)),
    ←Matrix.mul_assoc (center a (block (K*r) f y))] at i
  have q := h.toProbe
  have t := (e.lift u d (q.psd l x) (q.norm l x)).tight σ
  have z := filtered (fun i j' => o.filter c j q v σ i j' x l) (v.size _ (q.norm l x)) (w*r) y
  exact combine b.pos.le i (move q v σ a x y l r) (move q v σ a x y l (K*r)) t z

end Gibbs.MultiSquare
