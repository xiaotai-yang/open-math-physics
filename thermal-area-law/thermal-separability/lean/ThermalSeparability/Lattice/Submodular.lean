import ThermalSeparability.Lattice.Ends
import ThermalSeparability.Quantum.Processing

/-! Conditional entropy decreases when more sites are available.
All subregions are permitted, including empty intermediate blocks. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset

variable {D d : ℕ} {Λ : Box D d} {A B C U V W : Λ.Region}

theorem join_assoc (hu : A ∪ B = U) (hd : Disjoint A B) (hv : B ∪ C = V) (hg : Disjoint B C)
    (hw : U ∪ C = W) (hf : Disjoint U C) (he : A ∪ V = W) (ha : Disjoint A V)
    (x : Λ.Basis A) (y : Λ.Basis B) (z : Λ.Basis C) :
    Λ.partition hw hf (Λ.partition hu hd (x,y),z) =
    Λ.partition he ha (x,Λ.partition hv hg (y,z)) := by
  funext i
  by_cases h : i.val ∈ A
  · have k : i.val ∈ U := hu ▸ mem_union_left _ h
    simp only [Box.partition,Equiv.coe_fn_mk,dif_pos k,dif_pos h]
  by_cases e : i.val ∈ B
  · have k : i.val ∈ U := hu ▸ mem_union_right _ e
    simp only [Box.partition,Equiv.coe_fn_mk,dif_pos k,dif_neg h,dif_pos e]
  have k : i.val ∉ U := by rw [←hu,mem_union];tauto
  simp only [Box.partition,Equiv.coe_fn_mk,dif_neg k,dif_neg h,dif_neg e]

theorem local_SSA (ρ : State Λ.Config)
    (hu : A ∪ B = U) (hd : Disjoint A B) (hv : B ∪ C = V) (hg : Disjoint B C)
    (hw : U ∪ C = W) (hf : Disjoint U C) (he : A ∪ V = W) (ha : Disjoint A V) :
    Λ.regionEntropy ρ W + Λ.regionEntropy ρ B ≤ Λ.regionEntropy ρ U + Λ.regionEntropy ρ V := by
  let σ := (Λ.reduce ρ W).relabel (Λ.partition hw hf)
  let χ := σ.relabel ((Λ.partition hu hd).prodCongr (Equiv.refl _))
  let η := ((Λ.reduce ρ W).relabel (Λ.partition he ha)).relabel
    ((Equiv.refl _).prodCongr (Λ.partition hv hg))
  have hχ : S χ = Λ.regionEntropy ρ W := by unfold χ σ;rw [S_relabel,S_relabel];rfl
  have hx : (left χ).mat = ((Λ.reduce ρ U).relabel (Λ.partition hu hd)).mat := by
    rw [State.relabel_mat,← Λ.reduce_partition ρ hw hf,left_mat]
    unfold χ σ
    rw [left_mat,State.relabel_mat]
    rfl
  have hz : (right (left χ)).mat = (Λ.reduce ρ B).mat := by
    rw [right_mat,hx,←right_mat]
    exact partition_right ρ _ _
  have hy : (ungroup χ).mat = η.mat := by
    unfold ungroup χ σ η
    simp only [State.relabel_mat,submatrix_submatrix]
    ext ⟨a,b,c⟩ ⟨e,f,g⟩ : 1
    exact congrArg₂ (Λ.reduce ρ W).mat (join_assoc hu hd hv hg hw hf he ha a b c)
      (join_assoc hu hd hv hg hw hf he ha e f g)
  have her : (right (ungroup χ)).mat = ((Λ.reduce ρ V).relabel (Λ.partition hv hg)).mat := by
    conv_rhs => rw [State.relabel_mat,← partition_right ρ he ha,right_mat]
    rw [right_mat,hy]
    unfold η
    rw [State.relabel_mat]
    rfl
  have m := conditional_all χ
  rw [conditional,hχ,S_congr hx,S_congr hz,S_congr her,S_relabel,S_relabel] at m
  change S (Λ.reduce ρ W) + S (Λ.reduce ρ B) ≤ S (Λ.reduce ρ U) + S (Λ.reduce ρ V)
  change 0 ≤ _ + _ - _ - S (Λ.reduce ρ W) at m
  linarith

theorem conditional_decreasing (ρ : State Λ.Config) (h : A ⊆ U) (g : U ⊆ W) :
    Λ.regionEntropy ρ W - Λ.regionEntropy ρ (W \ A) ≤
    Λ.regionEntropy ρ U - Λ.regionEntropy ρ (U \ A) := by
  have v : U \ A ∪ (W \ U) = W \ A := by
    ext i
    simp only [mem_union,mem_sdiff]
    have h₁ : i ∈ A → i ∈ U := fun e => h e
    have h₂ : i ∈ U → i ∈ W := fun e => g e
    tauto
  have hs := local_SSA ρ (union_sdiff_of_subset h) disjoint_sdiff_self_right v
    (disjoint_sdiff_self_right.mono_left sdiff_subset)
    (union_sdiff_of_subset g) disjoint_sdiff_self_right
    (union_sdiff_of_subset (h.trans g)) disjoint_sdiff_self_right
  linarith only [hs]

theorem cmi_mono_right (ρ : State Λ.Config) (h : Disjoint A C) (g : B ⊆ C) :
    Λ.cmi ρ A B ≤ Λ.cmi ρ A C := by
  have u : A ⊆ Cᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp h hi)
  have v : Cᶜ ⊆ Bᶜ := fun _ hi => mem_compl.mpr fun hj => mem_compl.mp hi (g hj)
  have eq (X : Λ.Region) : (A ∪ X)ᶜ = Xᶜ \ A := by ext;simp;tauto
  rw [Box.cmi,Box.cmi,eq,eq]
  linarith only [conditional_decreasing ρ u v]

theorem cmi_mono (ρ : State Λ.Config) (h : Disjoint A C) (hu : U ⊆ A) (hv : V ⊆ C) :
    Λ.cmi ρ U V ≤ Λ.cmi ρ A C := by
  apply (cmi_mono_right ρ (h.mono_left hu) hv).trans
  rw [cmi_swap,cmi_swap ρ (A:=A)]
  exact cmi_mono_right ρ h.symm hu

end ThermalSeparability
