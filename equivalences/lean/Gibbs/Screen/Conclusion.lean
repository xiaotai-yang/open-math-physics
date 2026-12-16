import Gibbs.Screen.Conditions

/-! # Uniform choice of all analytic tolerances before the geometric construction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
theorem criterion (h : Gibbs.Bounds F R J) (k : Clusters F) (t : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ A : ℕ, ∃ b N : ℕ, 0 < b ∧ 0 < N ∧
      Criterion F R J ε η δ A b N := by
  obtain ⟨z,p,q⟩ := Transport.criterion t
  refine ⟨z^3,z^2/6,by positivity,by positivity,fun A => ?_⟩
  obtain ⟨b,N,g,w,u⟩ := plans h k A (show 0 < z^2/6 by positivity)
  refine ⟨b,N,g,w,?_⟩
  rintro H U V Z S L E v i m ⟨e,l,f,y,r,a,c,d⟩
  obtain ⟨k₁,k₂⟩ := u v (i.trans m) a y m c
  rw [show 6*(z^2/6) = z^2 by ring] at k₁ k₂
  exact q i m E ⟨r,k₁,k₂,d⟩ (h.range H v) (h.incident H v) e l f

end Gibbs.Screen
