import Gibbs.Screen.List

/-! # Two exchange plans from one geometric cover -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
open Pieces

def good (H : Sample d) (E : Exterior H.sites S) (ℓ : ℕ) (δ : ℝ) (x : Site d) :=
  discrepancy ℓ (changed H E) H.target x ≤ δ

theorem plans (a : Gibbs.Bounds F R J) (k : Clusters F) (A : ℕ) (z : 0 < δ) :
    ∃ b N : ℕ, 0 < b ∧ 0 < N ∧
    ∀ {L : ℕ} {H : Sample d} {U S : Region d} {E : Exterior H.sites S}
      {l : List (Region d)}, H ∈ F → ∀ j : U ⊆ H.sites, cover l ⊆ U →
      hood H.sites U (radius A b L) ⊆ S → S ⊆ H.sites →
      Separated A b N L (good H E (radius A b L) δ) l →
      Plan (Marginals.sub H.target j) (Marginals.sub (changed H E) j) (fun _ => 6*δ) l ∧
      Plan (Marginals.sub (changed H E) j) (Marginals.sub (changed H E) j) (fun _ => 6*δ) l := by
  obtain ⟨C,c,p,q,w⟩ := k
  obtain ⟨b,N,r,t,h⟩ := parameters d A R a.nonneg p q z
  refine ⟨b,N,r,t,?_⟩
  intro L H U S E l v j m y u g
  have f (x) (x' : good H E (radius A b L) δ x) : Close H E (patch H.sites (radius A b L) x) δ :=
    close E (Subset.refl _) x'
  have l₁ : Extends H (Exterior.none H.sites S 0) j H.target :=
    fun X => (Exterior.none_value _ _ _).symm
  have l₂ : Extends H E j (changed H E) := fun X => changed_mean _ _ _
  have k₁ : Decays H C c := w H v
  refine ⟨g.plan k₁ p a v h z.le le_rfl j m y u l₁ f ?_,g.plan k₁ p a v h z.le le_rfl j m y u l₂ f f⟩
  intro x _ V _ d A
  rw [Exterior.none_value]
  change ‖H.target.mean _ - H.target.mean _‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

end Gibbs.Screen
