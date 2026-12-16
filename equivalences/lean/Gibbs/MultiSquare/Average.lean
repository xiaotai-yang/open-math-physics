import Gibbs.MultiSquare.Extension

/-! # Control the original patch error uniformly over all exteriors -/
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

def allowance (B : Plan F) (α : ℕ) (u : ℝ) :=
  area α * B.δ + B.C*(u+loss B*area α)

lemma average (w : Bounds F R J) (g : Gap F) (B : Plan F) (α : ℕ)
    (o : ℓ ≤ B.n) (p : 0 < u) :
    ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ I : Region 2, I ⊆ H.sites → I.Nonempty → Small I (α*r) →
    ∀ E : Exterior H.sites (hood H.sites I r),
      Crossing.totalError H I r ℓ E ≤ allowance B α u*(r:ℝ)^2 := by
  have y := w.nonneg
  have k := area_pos α
  have z : 0 < 4*(J*(area α*layers R))+1 := by unfold layers;positivity
  filter_upwards [signal w g B α z p,width R B.s,eventually_gt_atTop 0] with r d t l H j I i m h E
  obtain ⟨n,v,a,e⟩ := t
  obtain ⟨f,q⟩ := B.available H j
  obtain ⟨σ,s,c⟩ := copy w j q.toProbe i m h E l v a e
  obtain ⟨x,b⟩ := m
  have w₁ := d H j f q (hood H.sites I (r/2)) x (include_set b h) σ c
  have w₂ : ((hood H.sites I (r/2)).card:ℝ) ≤ area α*(r:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card (hood_mono (by omega : r/2 ≤ r)))).trans
      (clipped h ⟨x,b⟩ i l)
  have w₃ := q.sum (Q:=hood H.sites I (r/2)) hood_sub hood_sub (double_hood (by omega)) o E
  rw [s] at w₃
  exact (w₃.trans (add_le_add (mul_le_mul_of_nonneg_right w₂ B.slack.le)
    (mul_le_mul_of_nonneg_left w₁ B.gain.le))).trans_eq (by unfold allowance;ring)

end Gibbs.MultiSquare
