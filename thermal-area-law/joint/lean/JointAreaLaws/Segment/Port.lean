import JointAreaLaws.Segment.Exterior

/-! Arbitrary classical exterior controls leave the window entrance local. The exterior Hamiltonian used in the radius estimate includes all removal penalties. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Cells Stitch Conditioning Search
variable {I X Y Z A B C D : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] {b : ℝ}

def Port (e : Y ≃ A × B) (O : Op (X × Y)) (b : ℝ) :=
  (∃ N : Op (X × A),N.IsHermitian ∧ O = extend X e N) ∧
  ∃ E : Energy X,‖O-leftOp X Y E.mat‖ ≤ b

def coupled (e : Y ≃ A × B) (E : I → Op X) (U : Op (X × A)) (i : I) :=
  leftOp X Y (E i) + extend X e U

omit [Fintype I] [DecidableEq I] in
theorem coupled_h (e : Y ≃ A × B) {E : I → Op X} {U : Op (X × A)}
    (h : ∀ i,(E i).IsHermitian) (hu : U.IsHermitian) (i : I) :
    (coupled e E U i).IsHermitian :=
  (embed_hermitian _ (h i)).add (embed_hermitian _ hu)

def front (I : Type) [Fintype I] [DecidableEq I] (U : Op (X × A)) :=
  renameOp (prodAssoc I X A) (rightOp I _ U)

theorem coupled_eq (e : Y ≃ A × B) (E : I → Op X) (U : Op (X × A)) :
    env (coupled e E U) = leftOp (I × X) Y (Decode.block E) + extend _ e (front I U) := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
  simp only [env_entry,coupled,Matrix.add_apply,extend,onFactor_apply,submatrix_apply,front,
    relabel_entry,right_eq,left_eq,Decode.block_entry,Equiv.trans_apply,prodAssoc_symm_apply,
    prodAssoc_apply,prodCongr_apply,Prod.map_apply,Equiv.refl_apply,kroneckerMap_apply]
  by_cases h : i = j
  · subst j;simp
  simp [h,one_apply]

theorem port (e : Y ≃ A × B) {E : I → Op X} {U : Op (X × A)}
    (h : ∀ i,(E i).IsHermitian) (hu : U.IsHermitian) (hb : ‖U‖ ≤ b) :
    Port e (env (coupled e E U)) b := by
  have ht := Decode.block_hermitian h
  rw [coupled_eq]
  refine ⟨⟨leftOp _ A (Decode.block E) + front I U,
    (embed_hermitian _ ht).add (embed_hermitian _ (embed_hermitian _ hu)),?_⟩,
    ⟨Energy.ofHermitian _ ht,?_⟩⟩
  · rw [map_add,extend_left]
  rw [Energy.ofHermitian_mat,add_sub_cancel_left]
  exact (embed_norm _ _).trans ((embed_norm _ _).trans ((embed_norm _ _).trans hb))

theorem outside_ref (U : Op X) (V : Op C) :
    outside (leftOp X Y U) (leftOp C Z V) = leftOp _ _ (combine U V) := by
  ext ⟨⟨a,b⟩,x,y⟩ ⟨⟨a',b'⟩,x',y'⟩
  simp only [outside,combine,left_eq,right_eq,relabel_entry,interchange,prodProdProdComm_apply,
    kroneckerMap_apply,Matrix.add_apply,add_mul]
  simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,← ite_and,
    and_comm,and_assoc]

theorem outside_diff (L L' : Op (X × Y)) (R R' : Op (C × Z)) :
    outside L R - outside L' R' = outside (L-L') (R-R') := by
  simp only [outside,combine,map_sub,map_add];abel

variable [Nonempty X] [Nonempty C] [Nonempty Y] [Nonempty Z] [Nonempty D]

omit [Nonempty Y] [Nonempty Z] [Nonempty D] in
theorem chamber {L : Op (X × Y)} {R : Op (C × Z)} {K : Op (D × Y × Z)}
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {e : Y ≃ A × B} {f : Z ≃ A' × B'} (hl : Port e L b) (hr : Port f R b)
    {c : ℝ} (hk : ‖K‖ ≤ c) :
    ∃ E : Energy (X × C), 2*radius (outside L R) K E (zeroEnergy D) ≤
      4*(2*b+c+log (Fintype.card (Y × Z))) := by
  obtain ⟨U,hu⟩ := hl.2
  obtain ⟨V,hv⟩ := hr.2
  have hmat : (U.pair V).mat = combine U.mat V.mat := by
    rw [Energy.pair_mat,combine,left_eq,right_eq]
  have hn : ‖outside L R - leftOp (X × C) (Y × Z) (U.pair V).mat‖ ≤ 2*b := by
    rw [hmat,← outside_ref,outside_diff,outside]
    exact (embed_norm _ _).trans ((norm_combine _ _).trans
      ((add_le_add hu hv).trans_eq (two_mul _).symm))
  refine ⟨U.pair V,?_⟩
  rw [radius,zeroEnergy_mat,map_zero,sub_zero];linarith


end JointAreaLaws.Segment
