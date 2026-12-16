import Gibbs.MultiSquare.Parameters
import Gibbs.Sweep.Boundary

/-! # A planar spectral gap rules out a positive density of discrepant patches -/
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

theorem select (w : Bounds F R J) (g : Gap F) (α ℓ : ℕ) (p : 0 < ε) :
    ∃ B : Plan F, ℓ ≤ B.n ∧ allowance B α B.a ≤ ε := by
  have u : Regular F := ⟨_,_,w⟩
  obtain ⟨k,θ,q,j⟩ := PatchTest.single w (g.clusters u) 4 (show (0:ℝ) < 1/64 by norm_num)
  obtain ⟨δ,d,c⟩ := choices (M:=area α) (LocalAverage.one_le _ _)
    (vol_pos 2 (ratio R)) q p
  let n := max ℓ k
  obtain ⟨C,t,m⟩ := prepare u g n d
  obtain ⟨a,z,y,l,e⟩ := c C t
  have o : 0 < (a/8)^2 := by positivity
  obtain ⟨s,h⟩ := m _ o
  have b : ∀ᶠ r : ℕ in atTop, ∃ M, Guard F n s (ratio R) (pad R) r δ C ((a/8)^2) a M := by
    filter_upwards [j,eventually_ge_atTop s,eventually_gt_atTop 0] with r j₁ j₂ j₃
    exact guard w j₁ d t z y le_rfl l j₂ j₃ (le_max_right _ _)
  exact ⟨⟨n,s,ratio R,pad R,δ,C,(a/8)^2,a,ratio_pos R,d,t,o,z,y,h,b⟩,le_max_left _ _,e⟩

theorem _root_.Gibbs.Gap.mean_agreement (g : Gap F) (u : Regular F) :
    Crossing.MeanAgreement F := by
  obtain ⟨R,J,w⟩ := u
  intro α ℓ ε p
  obtain ⟨B,l,v⟩ := select w g α ℓ p
  filter_upwards [average w g B α l B.pos] with r t H j I i n k E
  exact (t H j I i n k E).trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))

theorem _root_.Gibbs.Gap.planar_boundary (g : Gap F) (u : Regular F) : Boundary F :=
  (g.mean_agreement u).boundary u (g.clusters u)

end Gibbs.MultiSquare
