import Gibbs.MultiSquare.Limits

/-! # Data fixed independently of the ambient sample and of the cutoff polynomial -/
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

structure Plan (F : Family 2) where
  n : ℕ
  s : ℕ
  K : ℕ
  w : ℕ
  δ : ℝ
  C : ℝ
  η : ℝ
  a : ℝ
  ratio : 0 < K
  slack : 0 < δ
  gain : 0 < C
  low : 0 < η
  pos : 0 < a
  small : a ≤ 1/4
  available : ∀ H ∈ F, ∃ f : Site 2 → Op H.Space, Reads H n s δ C η f
  guards : ∀ᶠ r : ℕ in atTop, ∃ M, Guard F n s K w r δ C η a M

abbrev Plan.field (B : Plan F) (H : Sample 2) (f : Site 2 → Op H.Space) :=
  Reads H B.n B.s B.δ B.C B.η f

abbrev Plan.test (B : Plan F) (H : Sample 2) (f : Site 2 → Op H.Space) (G : Region 2)
    (W : ℝ) (U : Op H.Space) :=
  SpatialGradient.Test H.target f G B.a B.η W U

abbrev Plan.pot (B : Plan F) (σ : State μ) (f : Site 2 → Op μ) (r : ℕ) (Q : Region 2) :=
  potential σ f B.K r Q

def Step (B : Plan F) (θ P A : ℝ) (r l : ℕ) :=
  ∀ H ∈ F, ∀ f, B.field H f → ∀ (G Q S : Region 2) (W : ℝ),
    Covers S Q (B.K*l) → Covers Q G (B.K*l) → (Q.card:ℝ) ≤ W →
    ∃ U : Op H.Space, B.test H f G W U ∧ ∀ σ,
      Budget H σ U (θ*W + P*(B.pot σ f r S - B.pot σ f l Q) + A*Deflection.total H σ)

lemma thin (j : Covers S Q r) (h : l ≤ r) : Covers S Q l :=
  fun x p _ t => j x p (mem_ball.mpr ((mem_ball.mp t).mono h))

lemma ratio_le (B : Plan F) (l : ℕ) : l ≤ B.K*l :=
  Nat.le_mul_of_pos_left l B.ratio

lemma average_price {X Y Z t : ℝ} (h : t ≤ W) (p : 0 < θ) (C a : ℝ) :
    1/2*(a*(X-2*Y)+t*θ+C) + 1/2*(a*(X-2*Z)+t*θ+C) ≤
      θ*W + a*(X-(Y+Z)) + C := by
  linarith only [mul_le_mul_of_nonneg_left h p.le]

end Gibbs.MultiSquare
