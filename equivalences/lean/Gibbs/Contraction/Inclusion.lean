import Gibbs.Contraction.Outside

/-! # The retained subsystem includes the whole bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

abbrev keep (m : ℕ) (i : I ⊆ Λ) := levels (Bath m) (localOp i)
abbrev view (m : ℕ) (i : I ⊆ Λ) := (leftOp (Bits Λ) (Bath m)).comp (localOp i)

lemma keep_trans (i : I ⊆ Q) (q : Q ⊆ Λ) :
    (keep m q).comp (keep m i) = keep m (i.trans q) := by
  ext X : 1
  apply block_ext
  intro a b
  simp only [keep,StarAlgHom.comp_apply,block_levels,localOp_trans]

lemma keep_left (i : I ⊆ Λ) (X : Op (Bits I)) :
    keep m i (leftOp (Bits I) (Bath m) X) = leftOp (Bits Λ) (Bath m) (localOp i X) :=
  levels_tensor _ _ _

lemma keep_right (i : I ⊆ Λ) (Y : Op (Bath m)) :
    keep m i ((1 : Op (Bits I)) ⊗ₖ Y) = (1 : Op (Bits Λ)) ⊗ₖ Y := by
  rw [keep,levels_tensor,map_one]

lemma keep_frame (i : I ⊆ Λ) : Frame i (leftOp (Bits Λ) (Bath m)) (keep m i) := by
  refine ⟨⟨leftOp _ _,fun Z => (keep_left i Z).symm⟩,fun B b W => ?_⟩
  obtain ⟨X,rfl⟩ := Central.support b sdiff_subset
  exact across sdiff_subset i sdiff_disjoint X W

lemma keep_layer (i : I ⊆ Q) (q : Q ⊆ Λ) :
    Layer (keep m i) (keep m q)
      (view m ((sdiff_subset : Q \ I ⊆ Q).trans q)) := by
  constructor
  · intro Y A
    rw [← StarAlgHom.comp_apply,keep_trans]
    exact across _ _ sdiff_disjoint Y A
  intro B b
  have k (X : Op (Bath m)) : Commute B ((1 : Op (Bits Q)) ⊗ₖ X) := by
    rw [← keep_right i X]
    exact b _
  obtain ⟨C,c⟩ := drop_register k
  have a (L : Op (Bits I)) : Commute C (localOp i L) := by
    have h := b (leftOp _ (Bath m) L)
    rw [c,keep_left] at h
    exact tensor_commutes (ι := Bath m) h
  obtain ⟨Y,y⟩ := on_complement i a
  refine ⟨Y,?_⟩
  rw [c,← y,keep,levels_tensor,localOp_trans]
  rfl

end Contraction
end Gibbs
