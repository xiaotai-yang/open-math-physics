import Gibbs.Patch.Footprint

/-! # Implement the exchange by an involutive unitary -/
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

abbrev exchangeOp (Λ W : Region d) := perm (switch Λ W)

lemma self_adjoint : (exchangeOp Λ W).IsHermitian := by
  rw [IsHermitian,exchangeOp,perm_adjoint,perm]
  ext x y : 1
  change (1 : Op (Rep Λ × Rep Λ)) x (switch Λ W y) =
    (1 : Op (Rep Λ × Rep Λ)) (switch Λ W x) y
  rw [one_apply,one_apply]
  have e : x = switch Λ W y ↔ switch Λ W x = y :=
    (switch Λ W).eq_symm_apply
  simp only [e]

lemma turn_intertwines (Z : Op (Rep Λ × Rep Λ)) :
    exchangeOp Λ W * Z = turn Λ W Z * exchangeOp Λ W := by
  have u : (exchangeOp Λ W)ᴴ * exchangeOp Λ W = 1 := (perm_unitary _).1
  rw [turn,← permute,← show exchangeOp Λ W = perm (switch Λ W) from rfl,
    Matrix.mul_assoc (_*_) _ _,u,mul_one]

lemma switch_fixed (i : I ⊆ Λ) (h : Disjoint I W) : Fixed (region i) (exchangeOp Λ W) := by
  intro X
  rw [Commute,SemiconjBy,turn_intertwines,unmoved i h]

lemma switch_returns (D : Energy (Rep H.sites)) :
    Within ((vector H (D.relabel (exchange _ W))).conjBy (perm_unitary (switch H.sites W)))
      (vector H D) 0 := by
  apply within_of
  intro Z
  rw [State.mean,State.mean,State.mat,State.eval_conjBy,← State.mat,permute,vector_swap]
  have v : renameOp (switch H.sites W) (((vector H D).relabel (switch H.sites W)).mat) =
      (vector H D).mat := by
    rw [State.relabel_mat]
    exact turn_twice (Λ := H.sites) (W := W) (vector H D).mat
  rw [v]

end Patch
end Gibbs
