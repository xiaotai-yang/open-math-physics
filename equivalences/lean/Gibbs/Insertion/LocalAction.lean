import Gibbs.Insertion.Track
import Gibbs.Conditioning.Region

/-! # A local commutator evolution preserves its whole support -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {z ζ : ℂ} {φ : Op μ →L[ℂ] ℂ} {H₀ D₀ : Energy μ}


lemma run_embed {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : Op μ →⋆ₐ[ℂ] Op κ) (z : ℂ) (P A : Op μ) :
    run (f P) z (f A) = f (run P z A) := by
  have g : ∀ X, embedding f ((z • brack P) X) = (z • brack (f P)) (embedding f X) := by
    intro X
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,embedding_apply,
      embedding_apply,brack_embed,map_smul]
  exact (exp_intertwine _ g A).symm

lemma run_local (i : S ⊆ Λ) (h : Supported S H) (p : Supported S A) (z : ℂ) :
    Supported S (run H z A) := by
  obtain ⟨H',rfl⟩ := Central.support h i
  obtain ⟨A',rfl⟩ := Central.support p i
  rw [run_embed]
  exact Supported.of_local _ _

lemma rotate_local {G : Energy (Bits Λ)} (i : X ⊆ S) (j : S ⊆ Λ) (l : Y ⊆ Λ)
    (h : Supported S G.mat) (p : Supported (X ∪ Y) A) (u : ℝ) :
    Supported (S ∪ Y) (G.rotate u A) := by
  rw [←run_rotate]
  exact run_local (union_subset j l) (h.weaken subset_union_left)
    (p.weaken (union_subset_union i (Subset.refl _))) _

end Gibbs.Insertion

