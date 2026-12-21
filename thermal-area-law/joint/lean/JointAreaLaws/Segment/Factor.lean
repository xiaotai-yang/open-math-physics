import JointAreaLaws.Segment.Positions

/-! The three cases for an on-site operator in a split interval. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Conditioning
variable {I X Y Z T : Type} [LinearOrder I] [Fintype I] (i : I)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

abbrev L (i : I) (T : Type) := Past i → T
abbrev R (i : I) (T : Type) := Future i → T
abbrev S (i : I) (X Y Z : Type) := Full (L i (X × Y × Z)) (R i (X × Y × Z)) X Y Z

def cut (i : I) (X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] : Op (I → X × Y × Z) →⋆ₐ[ℂ] Op (S i X Y Z) :=
  renameOp (config i)

theorem cut_tensor (M : I → Op (X × Y × Z)) (a a' : L i (X × Y × Z)) (b b' : R i (X × Y × Z))
    (t t' : X × Y × Z) :
    cut i X Y Z (tensor M) (((a,b),t.1),t.2) (((a',b'),t'.1),t'.2) =
      tensor (fun j : Past i => M j.val) a a' * tensor (fun j : Future i => M j.val) b b' *
      M i t t' := by
  rw [cut,Stitch.relabel_entry,tensor_entry,split_prod i,tensor_entry,tensor_entry]
  have ha (j : Past i) (v : S i X Y Z) : config i v j.val = v.1.1.1 j := by
    simp [config,j.property]
  have hb (j : Future i) (v : S i X Y Z) : config i v j.val = v.1.1.2 j := by
    simp [config,j.property,j.property.not_gt]
  have ht (v : S i X Y Z) : config i v i = (v.1.2,v.2) := by simp [config]
  simp only [ha,hb,ht]

theorem cut_here (M : Op (X × Y × Z)) :
    cut i X Y Z (oneFactor i M) = CC _ _ _ _ _ M := by
  ext ⟨⟨⟨a,b⟩,x⟩,y⟩ ⟨⟨⟨a',b'⟩,x'⟩,y'⟩
  rw [oneFactor,cut_tensor i _ a a' b b' (x,y) (x',y'),CC_entry _ a a' b b' (x,y) (x',y')]
  simp only [fun j : Past i => j.property.ne,fun j : Future i => j.property.ne',
    tensor_one,if_true,if_false]

theorem cut_past (j : Past i) (M : Op (X × Y × Z)) :
    cut i X Y Z (oneFactor j.val M) = farL _ _ _ _ _ (oneFactor j M) := by
  ext ⟨⟨⟨a,b⟩,x⟩,y⟩ ⟨⟨⟨a',b'⟩,x'⟩,y'⟩
  rw [oneFactor,cut_tensor i _ a a' b b' (x,y) (x',y'),farL_entry _ a a' b b' (x,y) (x',y')]
  have hn (t : Future i) : t.val ≠ j.val := (lt_trans j.property t.property).ne'
  simp only [oneFactor,hn,if_false,tensor_one,if_neg j.property.ne',
    Subtype.val_inj]

theorem cut_future (j : Future i) (M : Op (X × Y × Z)) :
    cut i X Y Z (oneFactor j.val M) = farR _ _ _ _ _ (oneFactor j M) := by
  ext ⟨⟨⟨a,b⟩,x⟩,y⟩ ⟨⟨⟨a',b'⟩,x'⟩,y'⟩
  rw [oneFactor,cut_tensor i _ a a' b b' (x,y) (x',y'),farR_entry _ a a' b b' (x,y) (x',y')]
  have hn (t : Past i) : t.val ≠ j.val := (lt_trans t.property j.property).ne
  simp only [oneFactor,hn,if_false,tensor_one,if_neg j.property.ne,
    Subtype.val_inj]


end JointAreaLaws.Segment
