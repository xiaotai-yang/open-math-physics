import Gibbs.Radical.Entropy
import Gibbs.Patch.Vector
import Gibbs.Entropy.MemoryCost

/-! # Entropy on every subregion of a finite lattice -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
def sub (ρ : State (Bits Λ)) (i : I ⊆ Λ) := ρ.onAlgebra (localOp i)

lemma sub_test (ρ : State (Bits Λ)) (i : I ⊆ Λ) (A : Op (Bits I)) :
    (sub ρ i).mean A = ρ.mean (localOp i A) := ρ.onAlgebra_mean _ _

lemma nested (ρ : State (Bits Λ)) (a : I ⊆ F) (w : F ⊆ Λ) :
    (sub (sub ρ w) a).mat = (sub ρ (a.trans w)).mat := by
  apply State.mat_ext
  intro A
  rw [sub_test,sub_test,sub_test,localOp_trans]

def H (ρ : State (Bits Λ)) (I : Region d) :=
  (sub ρ (inter_subset_left : Λ ∩ I ⊆ Λ)).vonNeumann

lemma entropy (ρ : State (Bits Λ)) (i : I ⊆ Λ) : H ρ I = (sub ρ i).vonNeumann := by
  have e (J : Region d) (j : J ⊆ Λ) (h : J = I) :
      (sub ρ j).vonNeumann = (sub ρ i).vonNeumann := by subst J;rfl
  exact e _ inter_subset_left (inter_eq_right.mpr i)

lemma full (ρ : State (Bits Λ)) : H ρ Λ = ρ.vonNeumann := by
  rw [entropy ρ (Subset.refl Λ)]
  apply State.vonNeumann_congr
  apply State.mat_ext
  intro A
  rw [sub_test,localOp_id]

lemma restrict (ρ : State (Bits Λ)) (w : F ⊆ Λ) (a : I ⊆ F) :
    H (sub ρ w) I = H ρ I := by
  rw [entropy _ a,entropy _ (a.trans w)]
  exact State.vonNeumann_congr (nested _ _ _)

lemma relabel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : State α) (e : β ≃ α) : (ρ.relabel e).vonNeumann = ρ.vonNeumann := by
  rw [State.vonNeumann,State.vonNeumann,State.negEntropy,State.negEntropy]
  exact congrArg Neg.neg (Equiv.sum_comp e (fun x => ρ.p x * log (ρ.p x)))

end Gibbs.Marginals
