import Gibbs.MultiSquare.Point

/-! # The potential carried by a pair of radii -/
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

def mass (σ : State μ) (f : Site 2 → Op μ) (r : ℕ) (Q : Region 2) :=
  ∑ x ∈ Q, moment σ f r x

def potential (σ : State μ) (f : Site 2 → Op μ) (K r : ℕ) (Q : Region 2) :=
  mass σ f r Q + mass σ f (K*r) Q

lemma potential_nonneg (σ : State μ) (f : Site 2 → Op μ) (K r : ℕ) (Q : Region 2) :
    0 ≤ potential σ f K r Q :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma mass_le (p : Probe H s η f) (σ : State H.Space) (r : ℕ) (Q : Region 2) :
    mass σ f r Q ≤ (Q.card:ℝ) :=
  (sum_le_sum (s:=Q) fun x _ => moment_le p σ r x).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one])

lemma potential_le (p : Probe H s η f) (σ : State H.Space) (K r : ℕ) (Q : Region 2) :
    potential σ f K r Q ≤ 2*Q.card := by
  rw [two_mul]
  exact add_le_add (mass_le p _ _ _) (mass_le p _ _ _)

lemma one_drop (d : Drop r l ε) (q : Probe H s η f) (σ : State H.Space) (j : Covers S Q l) :
    ∑ x ∈ Q, av l (LocalAverage.cost σ f r l x) x ≤
      mass σ f r S - mass σ f l Q + Q.card*ε := by
  apply (sum_le_sum (s:=Q) fun x _ => d σ f q.small x).trans
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (sub_le_sub (upper j fun _ => sq_nonneg _) le_rfl) le_rfl

lemma two_drop (d : Drop r l ε) (t : Drop (K*r) l ε)
    (q : Probe H s η f) (σ : State H.Space) (j : Covers S Q l) :
    ∑ x ∈ Q, av l (jump σ f K r l x) x ≤
      potential σ f K r S - 2 * mass σ f l Q + Q.card*(2*ε) := by
  unfold jump
  simp only [LocalAverage.add,sum_add_distrib]
  apply (add_le_add (one_drop d q σ j) (one_drop t q σ j)).trans_eq
  unfold potential
  ring

lemma energy (σ : State H.Space) (w : ℕ) (j : Covers S Q l) :
    ∑ x ∈ Q, av l (localE H σ w) x ≤ vol 2 w * Deflection.total H σ :=
  (upper j (local_nn _ _ _)).trans (overlap _ _ _ _)

end Gibbs.MultiSquare
