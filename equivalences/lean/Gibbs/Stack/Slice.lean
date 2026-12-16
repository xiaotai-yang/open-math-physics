import Gibbs.Stack.Placement

/-! # Reindexing a whole doubled region, in either direction -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

lemma duplicate (e : ι ≃ μ) (A : Op (μ × μ)) :
    Alignment.both (renameOp e) A = renameOp (e.prodCongr e) A := by
  induction A using tensor_induction with
  | zero => simp
  | add A B a b => rw [map_add,map_add,a,b]
  | tensor X Y => rw [Alignment.both,tensor_test];rfl

lemma ordered {φ : Site d ↪ Site (d+1)} (l : Λ.map φ ⊆ Q)
    (i : I ⊆ Λ) (A : Op (Patch.Rep I)) :
    Alignment.both (put l) (sites i A) =
      sites ((map_subset_map.mpr i).trans l)
        (renameOp ((bits φ I).prodCongr (bits φ I)) A) := by
  have u : (put l).comp (localOp i) = put ((map_subset_map.mpr i).trans l) := by
    ext X : 1
    exact local_put l i X
  rw [sites,←StarAlgHom.comp_apply,←both_comp,u,put,both_comp,StarAlgHom.comp_apply,duplicate]

lemma reverse {φ : Site d ↪ Site (d+1)} (l : Λ.map φ ⊆ Q) (i : I ⊆ Λ)
    {A : Op (Patch.Rep Q)} (h : Here ((map_subset_map.mpr i).trans l) A) :
    ∃ X, Here i X ∧ Alignment.both (put l) X = A := by
  obtain ⟨B,g⟩ := h
  let e := (bits φ I).prodCongr (bits φ I)
  refine ⟨sites i (renameOp e.symm B),⟨_,rfl⟩,?_⟩
  rw [ordered,Layer.return_op]
  exact g


end Gibbs.Stack
