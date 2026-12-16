import Gibbs.Layer.Pullback

/-! # Regrouping idle spins with the external bath -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

abbrev count (μ : Type) [Fintype μ] := (Fintype.card μ).pred

def bath (μ : Type) [Fintype μ] [Nonempty μ] : μ ≃ Bath (count μ) :=
  Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm

def rotate (e : μ ≃ κ × ν) (ι : Type) [Fintype ι] [Nonempty ι] [Nonempty ν] :
    μ × ι ≃ κ × Bath (count (ν × ι)) :=
  (e.prodCongr (Equiv.refl ι)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr (bath (ν × ι))))

lemma reorder [Nonempty ι] [Nonempty ν] (e : μ ≃ κ × ν) (A : Op κ) :
    renameOp (rotate e ι) (leftOp _ _ A) = leftOp _ _ (onFactor e A) := by
  ext u v : 1
  change (A ⊗ₖ (1 : Op (Bath (count (ν × ι))))) (rotate e ι u) (rotate e ι v) =
    (onFactor e A ⊗ₖ (1 : Op ι)) u v
  simp [onFactor_apply,rotate,kroneckerMap_apply,one_apply,ite_and]
  split_ifs <;> rfl

lemma regroup (i : Λ.map φ ⊆ Q) (m : ℕ) (A : Op (Bits Λ)) :
    renameOp (rotate (order i) (Bath m)) (leftOp _ _ A) =
      leftOp _ (Bath m) (put i A) := by
  rw [reorder]
  rfl

lemma return_op (e : μ ≃ κ) (X : Op μ) : renameOp e (renameOp e.symm X) = X :=
  Replica.rename_back e.symm X


end Gibbs.Layer
