import ThermalSeparability.Signals.Pair

/-! Four contiguous blocks in strip order. Each half is written
as its exterior register followed by its untouched center. -/
noncomputable section
namespace ThermalSeparability.Signals
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Columns Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b ε : ℝ}
  {ρ : State Λ.Config}

variable {S T U : Λ.Region} (h : S ⊆ U) (g : T ⊆ Uᶜ)

def part (h : S ⊆ U) := Λ.partition (union_sdiff_of_subset h) disjoint_sdiff_self_right

def blocks (h : S ⊆ U) (g : T ⊆ Uᶜ) :=
  ((part h).prodCongr (part g)).trans (Λ.split U)

theorem joint_mean (ρ : State Λ.Config) (h : Disjoint A C)
    (X : Op (Λ.Basis A)) (Y : Op (Λ.Basis C)) :
    (joint Λ ρ h).mean (X ⊗ₖ Y) = ρ.mean (Λ.alg A X * Λ.alg C Y) := by
  let e := Λ.partition (Y:=A∪C) rfl h
  have k := (Λ.reduce ρ (A∪C)).relabel_mean e ((X ⊗ₖ Y).submatrix e.symm e.symm)
  rw [Λ.reduce_mean,lift_pair rfl h X Y] at k
  simpa [joint,e,submatrix_submatrix] using k

theorem joined_blocks (X : Op (Λ.Basis S × Λ.Basis (U \ S)))
    (Y : Op (Λ.Basis T × Λ.Basis (Uᶜ \ T))) :
    renameOp (blocks h g)
      (Λ.alg U (renameOp (part h).symm X) * Λ.alg Uᶜ (renameOp (part g).symm Y)) =
      X ⊗ₖ Y := by
  rw [←joined,joined_eq]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  change (renameOp (part h).symm X ⊗ₖ renameOp (part g).symm Y)
    ((Λ.split U).symm (Λ.split U (part h a,part g b)))
    ((Λ.split U).symm (Λ.split U (part h c,part g d))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp [kroneckerMap_apply,renameOp]

theorem local_left {I : Type} {L : I → Op Λ.Config} (hl : InRegion S L) :
    LeftLocal (blocks h g) L := by
  intro i
  obtain ⟨M,m⟩ := hl i
  refine ⟨M,?_⟩
  have x := joined_blocks h g (fstOp _ _ M) 1
  rw [map_one,map_one,mul_one] at x
  rw [m,←Λ.lift_partition (union_sdiff_of_subset h) disjoint_sdiff_self_right M,fst_eq]
  exact x

theorem local_right {J : Type} {R : J → Op Λ.Config} (hr : InRegion T R) :
    RightLocal (blocks h g) R := by
  intro i
  obtain ⟨M,m⟩ := hr i
  refine ⟨M,?_⟩
  have x := joined_blocks h g 1 (fstOp _ _ M)
  rw [map_one,map_one,one_mul] at x
  rw [m,←Λ.lift_partition (union_sdiff_of_subset g) disjoint_sdiff_self_right M,snd_eq]
  exact x

theorem middle_state (ρ : State Λ.Config)
    (d : Disjoint (U \ S) (Uᶜ \ T)) :
    (Recovery.middle (ρ.relabel (blocks h g))).mat = (joint Λ ρ d).mat := by
  apply mean_product_equality
  intro X Y
  rw [Recovery.middle,memory_test,joint_mean]
  have k := joined_blocks h g (sndOp _ _ X) (sndOp _ _ Y)
  have y : renameOp (blocks h g) (Λ.alg _ X * Λ.alg _ Y) =
      sndOp (Λ.Basis S) _ X ⊗ₖ sndOp (Λ.Basis T) _ Y := by
    rw [show Λ.alg _ X = Λ.alg U (renameOp (part h).symm (sndOp _ _ X)) from by
      rw [snd_eq];exact (lift_partition_right (union_sdiff_of_subset h) disjoint_sdiff_self_right X).symm,
      show Λ.alg _ Y = Λ.alg Uᶜ (renameOp (part g).symm (sndOp _ _ Y)) from by
      rw [snd_eq];exact (lift_partition_right (union_sdiff_of_subset g) disjoint_sdiff_self_right Y).symm]
    exact k
  rw [← y]
  exact ρ.relabel_mean _ _



theorem reindex_info {A C B F : Type} [Fintype A] [Fintype C] [Fintype B] [Fintype F]
    [DecidableEq A] [DecidableEq C] [DecidableEq B] [DecidableEq F] (ρ : State (A × C))
    (e : B ≃ A) (f : F ≃ C) : mutualInfo (ρ.relabel (e.prodCongr f)) = mutualInfo ρ := by
  have h₁ : (left (ρ.relabel (e.prodCongr f))).mat = ((left ρ).relabel e).mat := by
    rw [left_mat,State.relabel_mat,State.relabel_mat,left_mat]
    ext i j : 1
    exact f.sum_comp (fun y => ρ.mat (e i,y) (e j,y))
  have h₂ : (right (ρ.relabel (e.prodCongr f))).mat = ((right ρ).relabel f).mat := by
    rw [right_mat,State.relabel_mat,State.relabel_mat,right_mat]
    ext i j : 1
    exact e.sum_comp (fun x => ρ.mat (x,f i) (x,f j))
  rw [mutualInfo,S_congr h₁,S_congr h₂,S_relabel,S_relabel,S_relabel]
  rfl

theorem joint_info (ρ : State Λ.Config) (dis : Disjoint A C) :
    mutualInfo (joint Λ ρ dis) =
    Λ.regionEntropy ρ A + Λ.regionEntropy ρ C - Λ.regionEntropy ρ (A ∪ C) := by
  rw [mutualInfo,joint,S_congr (Λ.reduce_partition ρ rfl dis),
    S_congr (partition_right ρ rfl dis),S_relabel]
  rfl

theorem center_loss (hp : ρ.Faithful) :
    mutualInfo (ρ.relabel (blocks h g)) -
    mutualInfo (Recovery.middle (ρ.relabel (blocks h g))) ≤
      Λ.cmi ρ S Uᶜ + Λ.cmi ρ T U := by
  have m : mutualInfo (ρ.relabel (blocks h g)) = Λ.mi ρ U := by
    apply Eq.trans _ (reindex_info (Λ.onCut U ρ) (part h) (part g))
    apply mi_congr
    rw [State.relabel_mat,State.relabel_mat,Box.onCut,State.relabel_mat,submatrix_submatrix]
    rfl
  have d : Disjoint (U \ S) (Uᶜ \ T) := disjoint_compl_right.mono sdiff_subset sdiff_subset
  have u : (S ∪ Uᶜ)ᶜ = U \ S := by ext;simp;tauto
  have v : (T ∪ U)ᶜ = Uᶜ \ T := by ext;simp;tauto
  have w : (S ∪ T)ᶜ = U \ S ∪ (Uᶜ \ T) := by
    ext i
    have a : i ∈ S → i ∈ U := fun e => h e
    have b : i ∈ T → i ∉ U := fun e => mem_compl.mp (g e)
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  have hv := cmi_pos ρ hp (disjoint_compl_right.mono h g)
  rw [m,Λ.mi_eq,mi_congr (middle_state h g ρ d),joint_info,cmi,cmi,u,v,compl_compl]
  rw [cmi,w] at hv
  linarith only [hv]

end ThermalSeparability.Signals
