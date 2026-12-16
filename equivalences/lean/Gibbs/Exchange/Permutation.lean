import Gibbs.Exchange.Conjugate
import Gibbs.Patch.Naturality

/-! # Locality of the interior exchange permutation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

lemma exchange_inclusion (i : I ⊆ Λ) (X : Op (Twin I)) :
    Patch.flip Λ W (inclusion i X) = inclusion i (Patch.flip I W X) :=
  Patch.exchange_sites i X

lemma perm_disjoint (i : I ⊆ Λ) (a : Disjoint I W) (X : Op (Twin I)) :
    Commute (Patch.perm (Patch.exchange Λ W)) (inclusion i X) := by
  let P := Patch.perm (Patch.exchange Λ W)
  have c : P * inclusion i X * Pᴴ = inclusion i X :=
    (Patch.permute (Patch.exchange Λ W) _).trans
      ((exchange_inclusion i X).trans (congrArg _ (Patch.exchange_off a X)))
  have k : Pᴴ * P = 1 := (Patch.perm_unitary _).1
  have e := congrArg (fun Y => Y*P) c
  change P*inclusion i X*Pᴴ*P = inclusion i X*P at e
  rw [Matrix.mul_assoc,k,mul_one] at e
  exact e

lemma confined (i : I ⊆ Λ) (a : W ⊆ I) :
    ∃ X, Patch.perm (Patch.exchange Λ W) = inclusion i X := by
  have h := paired_outside (sdiff_subset : Λ\I ⊆ Λ)
    (perm_disjoint _ (sdiff_disjoint.mono_right a))
  have u : Λ\(Λ\I) = I := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => not_not.mp (fun k => h.2 ⟨h.1,k⟩),fun h => ⟨i h,fun v => v.2 h⟩⟩
  have k : ∃ (j : Λ\(Λ\I) ⊆ Λ), ∃ X, Patch.perm (Patch.exchange Λ W) = inclusion j X :=
    ⟨sdiff_subset,h⟩
  rw [u] at k
  exact k.choose_spec

end Gibbs.Exchange
