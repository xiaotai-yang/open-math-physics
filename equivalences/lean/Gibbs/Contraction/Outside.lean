import Gibbs.Contraction.Commutant
import Gibbs.Entropy.AmplifiedReset

/-! # Operators that may act on the outer system and the bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

lemma comm_central {B : Op (Bits Λ)} (a : S ⊆ Λ) (h : ∀ L, Commute B (localOp a L)) :
    Central S B := by
  intro x hx
  let y : S := ⟨x.val,hx⟩
  have k (r : Axis) : localOp a (onsite S (y,r)) = onsite Λ (x,r) := by
    unfold onsite atSite
    rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,localOp_trans]
  unfold CentralAt
  rw [← k 0, ← k 2]
  exact ⟨h _,h _⟩

lemma on_complement {B : Op (Bits Λ)} (a : S ⊆ Λ) (h : ∀ L, Commute B (localOp a L)) :
    ∃ Y, localOp (sdiff_subset : Λ \ S ⊆ Λ) Y = B := by
  apply Central.support
  intro x hx
  exact comm_central a h x (by
    by_contra v
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨x.property,v⟩))

lemma exterior_inside (a : S ⊆ Λ) {V : Op (Bits Λ × Bath m)}
    (h : Outside S V) (t : V.IsHermitian) :
    ∃ Y : Op (Bits (Λ \ S) × Bath m), Y.IsHermitian ∧
      levels (Bath m) (localOp (sdiff_subset : Λ \ S ⊆ Λ)) Y = V := by
  have v (i l : Bath m) := on_complement a (B := blockMap i l V)
    (fun L => through_block (h a L) i l)
  choose y k using v
  let Y : Op (Bits (Λ \ S) × Bath m) := Matrix.of fun i j => y i.2 j.2 i.1 j.1
  let f := levels (Bath m) (localOp (sdiff_subset : Λ \ S ⊆ Λ))
  have q : f Y = V := block_ext fun i l => k i l
  refine ⟨(2:ℂ)⁻¹ • (Y + Yᴴ),by simp [Matrix.IsHermitian,add_comm],?_⟩
  change f _ = V
  rw [map_smul,map_add,embed_star,q,t.eq,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

lemma across (a : S ⊆ Λ) (i : I ⊆ Λ) (b : Disjoint S I) (X : Op (Bits S))
    (Y : Op (Bits I × Bath m)) :
    Commute (leftOp (Bits Λ) (Bath m) (localOp a X)) (levels (Bath m) (localOp i) Y) := by
  rw [Commute,SemiconjBy]
  apply block_ext
  intro p q
  have t := localOp_disjoint a i b X (blockMap p q Y)
  let W := levels (Bath m) (localOp i) Y
  exact (block_left p q W (localOp a X)).trans (t.eq.trans
    (block_right p q W (localOp a X)).symm)

end Contraction
end Gibbs
