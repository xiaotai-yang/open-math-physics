import Magnets.Islands.Parts
import Gibbs.Copy.Blocks
import Gibbs.Double.Union
import Gibbs.Purity.Flip

/-! # Controlled decomposition into a component basis and bounded coefficients -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

omit [DecidableEq μ] in
lemma block_sum (X : Op (μ × ι)) :
    X = ∑ a, ∑ b, blockMap a b X ⊗ₖ Matrix.single a b (1 : ℂ) := by
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and]

lemma expand (i : I ⊆ Λ) (X : Op (Bits Λ)) :
    ∃ Y : Bits I → Bits I → Op (Bits (Λ \ I)),
      X = ∑ a, ∑ b, localOp i (Matrix.single a b (1:ℂ)) * localOp sdiff_subset (Y a b) ∧
      ∀ a b, ‖Y a b‖ ≤ ‖X‖ := by
  let e := (Gibbs.split i).symm
  let q := Equiv.prodComm (Bits (Λ \ I)) (Bits I)
  let V := renameOp q (renameOp e X)
  refine ⟨fun a b => blockMap a b V,?_,fun a b =>
    (Copy.block_norm V a b).trans ((embed_norm _ _).trans (embed_norm _ _))⟩
  have k : X = renameOp (Gibbs.split i) (renameOp q.symm V) := by
    ext x y : 1
    change X x y = X (e (q (q.symm (Gibbs.split i x)))) (e (q (q.symm (Gibbs.split i y))))
    simp [e]
  conv_lhs => rw [k,block_sum V]
  simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change renameOp _ (renameOp (Equiv.prodComm _ _) _) = _
  rw [Purity.swap_tensor,Double.split_tensor]

lemma split_induction (i : I ⊆ Λ) (X : Op (Bits Λ)) (T L : Generator (Bits Λ))
    (e : ∀ A B, T (localOp i A * localOp (sdiff_subset : Λ \ I ⊆ Λ) B) =
      L (localOp i A * localOp sdiff_subset B)) : T X = L X := by
  obtain ⟨Y,r,_⟩ := expand i X
  rw [r]
  simp only [map_sum,e]

end Magnets.Islands
