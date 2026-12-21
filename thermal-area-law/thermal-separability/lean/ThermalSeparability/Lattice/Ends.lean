import ThermalSeparability.TimeZero
import ThermalSeparability.Restriction

/-!
# Identifying the entropies

These equalities connect the three-factor calculation with the exact
indexed lattice reductions used by the area-law project.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {D d : ℕ} {Λ : Box D d} {A G : Λ.Region}

def ab (dis : Disjoint A G) : Λ.Basis A × Λ.Basis (Gᶜ \ A) ≃ Λ.Basis Gᶜ :=
  Λ.partition (union_sdiff_of_subset (show A ⊆ Gᶜ from fun _ hx =>
    mem_compl.mpr (disjoint_left.mp dis hx))) disjoint_sdiff_self_right

def bg (dis : Disjoint A G) : Λ.Basis (Gᶜ \ A) × Λ.Basis G ≃ Λ.Basis Aᶜ :=
  Λ.partition (by
    ext i
    simp only [mem_union,mem_sdiff,mem_compl]
    have h : i ∈ A → i ∉ G := fun hi => disjoint_left.mp dis hi
    tauto) (disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp h).1)

theorem ends_apply (dis : Disjoint A G) (a b g) :
    endSplit Λ dis ((a,b),g) = Λ.split G (g,ab dis (a,b)) := rfl

theorem ends_apply' (dis : Disjoint A G) (a b g) :
    endSplit Λ dis ((a,b),g) = Λ.split A (a,bg dis (b,g)) := by
  rw [ends_apply]
  funext i
  by_cases h : i ∈ G
  · have ha := disjoint_right.mp dis h
    rw [Λ.split_in _ _ _ h,Λ.split_out _ _ _ ha]
    symm
    exact dif_neg (show ¬ i ∈ Gᶜ \ A from fun hi =>
      mem_compl.mp (mem_sdiff.mp hi).1 h)
  rw [Λ.split_out _ _ _ h]
  by_cases e : i ∈ A
  · rw [Λ.split_in _ _ _ e]
    exact dif_pos e
  · rw [Λ.split_out _ _ _ e]
    simp only [ab,bg,Box.partition,Equiv.coe_fn_mk,dif_neg e,
      dif_pos (show i ∈ Gᶜ \ A from mem_sdiff.mpr ⟨mem_compl.mpr h,e⟩)]

variable (ρ : State Λ.Config) (dis : Disjoint A G)

theorem ends_N :
    (left (ends Λ ρ dis)).mat = ((Λ.reduce ρ Gᶜ).relabel (ab dis)).mat := by
  rw [left_mat,ends,State.relabel_mat,State.relabel_mat]
  change _ = ((left (Λ.onCut Gᶜ ρ)).mat).submatrix _ _
  rw [← Λ.right_complement ρ G,right_mat,Box.onCut,State.relabel_mat]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [matPtrace2,matPtrace1,submatrix_apply,ends_apply]

theorem ends_G : (right (ends Λ ρ dis)).mat = (Λ.reduce ρ G).mat := by
  rw [right_mat,ends,State.relabel_mat,Box.reduce,left_mat,Box.onCut,State.relabel_mat]
  ext g k : 1
  unfold matPtrace1 matPtrace2
  rw [← Equiv.sum_comp (ab dis)]
  exact sum_congr rfl fun i _ => rfl

theorem ends_A : (left (ungroup (ends Λ ρ dis))).mat = (Λ.reduce ρ A).mat := by
  rw [left_mat,ungroup,State.relabel_mat,ends,State.relabel_mat,Box.reduce,left_mat,
    Box.onCut, State.relabel_mat]
  ext i j : 1
  unfold matPtrace2
  rw [← Equiv.sum_comp (bg dis)]
  refine sum_congr rfl fun ⟨b,g⟩ _ => ?_
  simp only [submatrix_apply,Equiv.prodAssoc_symm_apply,ends_apply']

theorem ends_BG :
    (right (ungroup (ends Λ ρ dis))).mat = ((Λ.reduce ρ Aᶜ).relabel (bg dis)).mat := by
  rw [right_mat,ungroup,State.relabel_mat,ends,State.relabel_mat,State.relabel_mat]
  change _ = ((left (Λ.onCut Aᶜ ρ)).mat).submatrix _ _
  rw [← Λ.right_complement ρ A,right_mat,Box.onCut,State.relabel_mat]
  ext ⟨b,g⟩ ⟨k,l⟩ : 1
  simp only [matPtrace1,submatrix_apply,Equiv.prodAssoc_symm_apply,ends_apply']

theorem partition_right {Y U V : Λ.Region} (h : U ∪ V = Y) (hd : Disjoint U V) :
    (right ((Λ.reduce ρ Y).relabel (Λ.partition h hd))).mat = (Λ.reduce ρ V).mat := by
  apply State.mat_ext
  intro L
  let e := Λ.partition h hd
  have he := (Λ.reduce ρ Y).relabel_mean e
    (((1 : Op (Λ.Basis U)) ⊗ₖ L).submatrix e.symm e.symm)
  rw [Λ.reduce_mean,lift_partition_right h hd L] at he
  rw [right_mean,Λ.reduce_mean]
  simpa [e,submatrix_submatrix] using he

theorem ends_B :
    (right (left (ends Λ ρ dis))).mat = (Λ.reduce ρ (Gᶜ \ A)).mat := by
  rw [right_mat,ends_N, ← right_mat]
  exact partition_right ρ _ _

theorem ends_cmi : conditional (ends Λ ρ dis) = Λ.cmi ρ A G := by
  have he : (A ∪ G)ᶜ = Gᶜ \ A := by ext; simp; tauto
  rw [conditional,S_congr (ends_N ρ dis), S_congr (ends_BG ρ dis),
    S_congr (ends_B ρ dis), S_relabel,S_relabel,ends,S_relabel,Box.cmi,he]
  rfl

theorem ends_min :
    smallerInfo (ends Λ ρ dis) = min (Λ.mi ρ A) (Λ.mi ρ G) := by
  rw [smallerInfo,mutualInfo,mutualInfo,S_congr (ends_N ρ dis), S_congr (ends_BG ρ dis),
    S_congr (ends_A ρ dis), S_congr (ends_G ρ dis), S_relabel,S_relabel,ungroup,S_relabel,
    ends,S_relabel,Λ.mi_eq,Λ.mi_eq, add_comm (S (Λ.reduce ρ Gᶜ))]
  rfl

theorem cmi_swap : Λ.cmi ρ A G = Λ.cmi ρ G A := by
  rw [Box.cmi,Box.cmi,union_comm,add_comm]

theorem cmi_pos (hp : ρ.Faithful) (hd : Disjoint A G) : 0 ≤ Λ.cmi ρ A G := by
  rw [← ends_cmi ρ hd]
  exact conditional_nonneg (faithful_relabel hp _)

theorem mi_positive (hp : ρ.Faithful) (A : Λ.Region) : 0 ≤ Λ.mi ρ A :=
  mi_nonneg (faithful_relabel hp _)

theorem ends_error (hp : ρ.Faithful) (hd : Disjoint A G) :
    kms (ends Λ ρ hd) ≤ zeroConstant *
      (Λ.cmi ρ A G * min (Λ.mi ρ A) (Λ.mi ρ G)) ^ (1/4:ℝ) := by
  rw [← ends_cmi ρ hd, ← ends_min ρ hd]
  exact kms_time_zero (faithful_relabel hp _)

end ThermalSeparability
