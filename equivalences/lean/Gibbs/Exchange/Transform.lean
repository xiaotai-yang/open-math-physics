import Gibbs.Exchange.Permutation

/-! # The exchange inside an arbitrary common Hilbert space -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g b)

def switch (W : Region d) := see v (Subset.refl Λ) (Patch.perm (Patch.exchange Λ W))

lemma switch_unit (W : Region d) : switch v W ∈ unitary (Op μ) :=
  Recovery.map_unitary _ (Patch.perm_unitary _)

def transform (W : Region d) := act (switch_unit v W)

lemma switch_near (i : I ⊆ Λ) (a : W ⊆ I) : ∃ X, switch v W = see v i X := by
  obtain ⟨X,h⟩ := confined i a
  refine ⟨X,?_⟩
  rw [switch,h,←StarAlgHom.comp_apply,see_sub]

lemma transform_off (i : I ⊆ Λ) (a : W ⊆ I) {V : Op μ}
    (k : ∀ X, Commute V (see v i X)) : transform v W V = V := by
  obtain ⟨X,h⟩ := switch_near v i a
  exact fixed _ (by rw [h]; exact k X)

lemma transform_full (W : Region d) (X : Op (Twin Λ)) :
    transform v W (see v (Subset.refl Λ) X) =
      see v (Subset.refl Λ) (Patch.flip Λ W X) := by
  rw [Patch.flip,← Patch.permute, map_mul, map_mul,embed_star]
  rfl

lemma transform_local (i : I ⊆ Λ) (X : Op (Twin I)) (W : Region d) :
    transform v W (see v i X) = see v i (Patch.flip I W X) := by
  have a (Z : Op (Twin I)) :
      see v i Z = see v (Subset.refl Λ) (inclusion i Z) := by
    rw [← StarAlgHom.comp_apply,see_sub]
  rw [a,transform_full,exchange_inclusion,a]

end Gibbs.Exchange
