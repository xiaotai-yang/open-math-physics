import JointAreaLaws.Overlap.Subsets

/-! Strong subadditivity in the coordinates of the lattice. Enlarging the outer region at the expense of the buffer can only increase conditional information. -/
noncomputable section
namespace JointAreaLaws.Overlap
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D d : ℕ} {Λ : Box D d} {A B C U : Λ.Region}

theorem triple_ssa (ρ : State Λ.Config) (h₁ : Disjoint A B)
    (h₂ : Disjoint (A ∪ B) C) (he : (A ∪ B) ∪ C = U) :
    Λ.regionEntropy ρ U + Λ.regionEntropy ρ B ≤
      Λ.regionEntropy ρ (A ∪ B) + Λ.regionEntropy ρ (B ∪ C) := by
  obtain ⟨e,ha,hb,hc⟩ := triple h₁ h₂ he
  let τ := (Λ.reduce ρ U).relabel e.symm
  have hl : S (left τ) = Λ.regionEntropy ρ (A ∪ B) := by
    have ht := subsystem ρ he h₂ e (Equiv.refl _)
      (fun u v => by rw [same_union,ha,hb];exact Prod.ext_iff.symm) hc
    have hm : (left (τ.relabel (Equiv.refl _).symm)).mat = (left τ).mat := by
      rw [left_mat,left_mat,State.relabel_mat];rfl
    exact (S_congr hm).symm.trans ht
  have hAC := (disjoint_union_left.mp h₂).1
  have hBC := (disjoint_union_left.mp h₂).2
  have hr : S (right (orient τ)) = Λ.regionEntropy ρ (B ∪ C) := by
    have hv : (B ∪ C) ∪ A = U := by rw [← he];ext;simp only [mem_union];tauto
    have hd : Disjoint (B ∪ C) A := disjoint_union_left.mpr ⟨h₁.symm,hAC.symm⟩
    exact (S_congr (outer_left τ)).symm.trans (subsystem ρ hv hd e Plane.outer
      (fun u v => by rw [same_union,hb,hc,Prod.ext_iff];rfl) ha)
  have hm : S (right (left τ)) = Λ.regionEntropy ρ B := by
    have hv : B ∪ (A ∪ C) = U := by rw [← he];ext;simp only [mem_union];tauto
    have hd : Disjoint B (A ∪ C) := disjoint_union_right.mpr ⟨h₁.symm,hBC⟩
    exact (S_congr (middle_left τ)).symm.trans (subsystem ρ hv hd e Plane.middle hb
      (fun u v => by rw [same_union,ha,hc,Prod.ext_iff];rfl))
  have hs := Decode.ssa τ
  rw [hl,hr,hm,show S τ = Λ.regionEntropy ρ U from S_relabel _ _] at hs
  exact hs

theorem submodular (ρ : State Λ.Config) (X Y : Λ.Region) :
    Λ.regionEntropy ρ (X ∪ Y) + Λ.regionEntropy ρ (X ∩ Y) ≤
      Λ.regionEntropy ρ X + Λ.regionEntropy ρ Y := by
  have he : X \ Y ∪ X ∩ Y = X := by ext;simp only [mem_sdiff,mem_union,mem_inter];tauto
  have hh : X ∩ Y ∪ Y \ X = Y := by ext;simp only [mem_sdiff,mem_union,mem_inter];tauto
  have ha : Disjoint (X \ Y) (X ∩ Y) := by
    rw [disjoint_left];simp only [mem_sdiff,mem_inter];tauto
  have hb : Disjoint (X \ Y ∪ X ∩ Y) (Y \ X) := by
    rw [he,disjoint_left];simp only [mem_sdiff];tauto
  have hu : (X \ Y ∪ X ∩ Y) ∪ Y \ X = X ∪ Y := by rw [he];ext;simp only [mem_sdiff,mem_union];tauto
  have ht := triple_ssa ρ ha hb hu
  rwa [he,hh] at ht

theorem nonneg (ρ : State Λ.Config) (hd : Disjoint A C) : 0 ≤ Λ.cmi ρ A C := by
  have hu : Cᶜ ∪ Aᶜ = univ := by
    ext i;have hn : i ∈ A → i ∈ C → False := fun h => disjoint_left.mp hd h
    simp only [mem_union,mem_compl,mem_univ];tauto
  have hi : Cᶜ ∩ Aᶜ = (A ∪ C)ᶜ := by ext;simp only [mem_inter,mem_compl,mem_union];tauto
  have hs := submodular ρ Cᶜ Aᶜ
  rw [hu,hi,Box.region_univ] at hs
  rw [Box.cmi];linarith

theorem enlarge (ρ : State Λ.Config) (hd : Disjoint A U) (hc : C ⊆ U) :
    Λ.cmi ρ A C ≤ Λ.cmi ρ A U := by
  have hu : Uᶜ ∪ (A ∪ C)ᶜ = Cᶜ := by
    ext i;have hn : i ∈ A → i ∈ U → False := fun h => disjoint_left.mp hd h
    have he : i ∈ C → i ∈ U := fun h => hc h
    simp only [mem_union,mem_compl];tauto
  have hi : Uᶜ ∩ (A ∪ C)ᶜ = (A ∪ U)ᶜ := by
    ext i;have he : i ∈ C → i ∈ U := fun h => hc h
    simp only [mem_union,mem_inter,mem_compl];tauto
  have hs := submodular ρ Uᶜ (A ∪ C)ᶜ
  rw [hu,hi] at hs
  rw [Box.cmi,Box.cmi];linarith


end JointAreaLaws.Overlap
