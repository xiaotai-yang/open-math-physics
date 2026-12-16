import Gibbs.Binning.Tangent
import Gibbs.Binning.Gram

/-! # A cellwise lower estimate for the Gram integral -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


def reward (f : ℝ → Op μ) (u v : ℝ) :=
  (B.cell u).indicator (fun t => affineAt (∫ w in B.cell u, f w) (f t)) v

lemma reward_int {f : ℝ → Op μ} (h : Integrable f)
    (s : volume (B.cell u) ≠ ⊤) : Integrable (reward B f u) :=
  (integrable_indicator_iff (B.measurable u)).mpr (affine_int h s _)

lemma reward_ge {f : ℝ → Op μ} (h : Integrable f)
    (s : volume (B.cell u) ≠ ⊤) (p : volume.real (B.cell u) ≤ 1) :
    (∫ t in B.cell u, f t)ᴴ * (∫ t in B.cell u, f t) ≤ ∫ t, reward B f u t := by
  unfold reward
  rw [integral_indicator (B.measurable u)]
  exact above h s p rfl

lemma no_double (f : ℝ → Op μ) (v : ℝ) :
    ∑ u ∈ B.points, reward B f u v ≤ (f v)ᴴ*(f v) := by
  by_cases q : ∃ u ∈ B.points, v ∈ B.cell u
  · obtain ⟨u,i,k⟩ := q
    rw [sum_eq_single_of_mem u i]
    · unfold reward
      rw [Set.indicator_of_mem k]
      exact below _ _
    exact fun t h e => Set.indicator_of_notMem (fun a => e (B.unique h i a k)) _
  push Not at q
  rw [sum_eq_zero (fun u i => show reward B f u v = 0 from Set.indicator_of_notMem (q u i) _)]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

end Gibbs.Binning
