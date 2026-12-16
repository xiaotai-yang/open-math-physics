import Gibbs.Layer.Reindex

/-! # Naturality of local operators and the induced tensor factor -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def put (i : Λ.map φ ⊆ Q) : Op (Bits Λ) →⋆ₐ[ℂ] Op (Bits Q) :=
  (localOp i).comp (renameOp (bits φ Λ))

def order (i : Λ.map φ ⊆ Q) : Bits Q ≃ Bits Λ × Bits (Q \ Λ.map φ) :=
  (Gibbs.split i).trans ((bits φ Λ).prodCongr (Equiv.refl _))

lemma left (i : Λ.map φ ⊆ Q) (A : Op (Bits Λ)) :
    put i A = (A ⊗ₖ (1 : Op (Bits (Q \ Λ.map φ)))).submatrix (order i) (order i) := rfl

lemma right (i : Λ.map φ ⊆ Q) (A : Op (Bits (Q \ Λ.map φ))) :
    localOp sdiff_subset A = ((1 : Op (Bits Λ)) ⊗ₖ A).submatrix (order i) (order i) := by
  rw [localOp_complement i]
  ext t u : 1
  simp [order,Matrix.kroneckerMap_apply,one_apply]

lemma local_reindex (φ : Site d ↪ Site n) (h : X ⊆ Λ) (A : Op (Bits X)) :
    renameOp (bits φ Λ) (localOp h A) =
      localOp (map_subset_map.mpr h) (renameOp (bits φ X) A) := by
  classical
  change (localOp h A).submatrix (bits φ Λ) (bits φ Λ) = _
  ext t u : 1
  rw [submatrix_apply,localOp_entry,localOp_entry,agree,restrict,restrict]
  rfl

lemma local_put (i : Λ.map φ ⊆ Q) (h : X ⊆ Λ) (A : Op (Bits X)) :
    put i (localOp h A) = put ((map_subset_map.mpr h).trans i) A := by
  rw [put,StarAlgHom.comp_apply,local_reindex,localOp_trans]
  rfl


end Gibbs.Layer
