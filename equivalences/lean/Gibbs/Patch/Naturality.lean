import Gibbs.Patch.Swap

/-! # Partial swaps preserve each local two-copy algebra -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma sites_entry (i : I ⊆ Λ) (X : Op (Rep I)) (p q : Rep Λ) [Decidable (Match I p q)] :
    sites i X p q = if Match I p q then X (sel i p) (sel i q) else 0 := by
  classical
  induction X using tensor_induction with
  | zero => simp
  | add A B u v => rw [map_add,Matrix.add_apply,u,v];split <;> simp
  | tensor A B =>
    rw [sites,both,tensor_test,kronecker_apply,kronecker_apply,localOp_entry,localOp_entry]
    unfold Match sel
    split_ifs <;> simp_all

lemma exchange_sites (i : I ⊆ Λ) (X : Op (Rep I)) :
    flip Λ W (sites i X) = sites i (flip I W X) := by
  classical
  ext x y : 1
  change sites i X (exchange Λ W x) (exchange Λ W y) = _
  rw [sites_entry,sites_entry]
  simp only [match_exchange,select_exchange]
  rfl

lemma exchange_off (h : Disjoint I W) (X : Op (Rep I)) : flip I W X = X := by
  have u (p : Rep I) : exchange I W p = p := by
    apply Prod.ext <;> funext i <;>
      simp [exchange,takeBits,Finset.disjoint_left.mp h i.property]
  ext x y : 1
  change X (exchange I W x) (exchange I W y) = _
  rw [u,u]

lemma exchange_on (h : I ⊆ W) (X : Op (Rep I)) :
    flip I W X = renameOp (Equiv.prodComm (Bits I) (Bits I)) X := by
  have u (p : Rep I) : exchange I W p = p.swap := by
    apply Prod.ext <;> funext i <;> simp [exchange,takeBits,h i.property]
  ext x y : 1
  change X (exchange I W x) (exchange I W y) = _
  rw [u,u]
  rfl

lemma exchange_local (i : I ⊆ Λ) (h : Disjoint I W) (X : Op (Rep I)) :
    flip Λ W (sites i X) = sites i X := by rw [exchange_sites,exchange_off h]

end Patch
end Gibbs
