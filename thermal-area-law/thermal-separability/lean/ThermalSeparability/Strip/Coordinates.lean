import ThermalSeparability.Typical.Limit
import ThermalSeparability.Strip.Interactions

/-! Every buffer uses the same ambient space B = Aᶜ. The smaller
support includes A and the buffer. The larger one adds the mirror of A. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

open Typical
variable {G T : Λ.Region}

abbrev frame (h : Disjoint A G) : Powers.Site (Λ.Basis Aᶜ) where
  L := Λ.Basis (Gᶜ \ A)
  R := Λ.Basis G
  split := bg h

abbrev splitAt (Λ : Box D d) (A : Λ.Region) := renameOp (Λ.split A)

theorem split_inj (Λ : Box D d) (A : Λ.Region) : Function.Injective (splitAt Λ A) := by
  intro X Y h
  ext i j : 1
  obtain ⟨i,rfl⟩ := (Λ.split A).surjective i
  obtain ⟨j,rfl⟩ := (Λ.split A).surjective j
  exact congrArg (fun M => M i j) h

theorem split_right (A : Λ.Region) (M : Op (Λ.Basis Aᶜ)) :
    splitAt Λ A (Λ.alg Aᶜ M) = sndOp (Λ.Basis A) (Λ.Basis Aᶜ) M := by
  have k := joined_eq A 1 M
  rw [joined,map_one,one_mul] at k
  rw [k,snd_eq]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  change (matKron (1:Op (Λ.Basis A)) M) ((Λ.split A).symm (Λ.split A (a,b)))
    ((Λ.split A).symm (Λ.split A (c,d))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply];rfl

theorem add_coords (h : Disjoint A G) (a : Λ.Basis A) (b : Λ.Basis (Gᶜ \ A))
    (g : Λ.Basis G) :
    Λ.split A (((frame h).add (Λ.Basis A)).split ((a,b),g)) = Λ.split G (g,ab h (a,b)) :=
  (ends_apply' h a b g).symm

theorem add_inc (h : Disjoint A G) (N : Op (Λ.Basis Gᶜ)) :
    ((frame h).add (Λ.Basis A)).inc (renameOp (ab h) N) = splitAt Λ A (Λ.alg Gᶜ N) := by
  let Q := (frame h).add (Λ.Basis A)
  ext x y : 1
  obtain ⟨⟨⟨a,b⟩,g⟩,rfl⟩ := Q.split.surjective x
  obtain ⟨⟨⟨c,d⟩,t⟩,rfl⟩ := Q.split.surjective y
  change (renameOp (ab h) N ⊗ₖ (1:Op (Λ.Basis G))) (Q.split.symm (Q.split _))
    (Q.split.symm (Q.split _)) = Λ.alg Gᶜ N (Λ.split A (Q.split _)) (Λ.split A (Q.split _))
  rw [Q.split.symm_apply_apply,Q.split.symm_apply_apply]
  have e := congrArg (fun X => X (g,ab h (a,b)) (t,ab h (c,d))) (split_right G N)
  change Λ.alg Gᶜ N (Λ.split G (g,ab h (a,b))) (Λ.split G (t,ab h (c,d))) = _ at e
  dsimp only at e
  rw [snd_eq,kroneckerMap_apply] at e
  unfold Q
  erw [kroneckerMap_apply,add_coords,add_coords,e,mul_comm]
  rfl

theorem add_range (h : Disjoint A G) (X : Op Λ.Config) :
    ((frame h).add (Λ.Basis A)).Contains (splitAt Λ A X) ↔ Λ.Supported Gᶜ X := by
  constructor
  · rintro ⟨N,e⟩
    let T := N.submatrix (ab h).symm (ab h).symm
    have k : renameOp (ab h) T = N := by ext; simp [T,renameOp]
    refine ⟨T,(split_inj Λ A) ?_⟩
    exact e.symm.trans ((congrArg ((frame h).add (Λ.Basis A)).inc k.symm).trans (add_inc h T))
  · rintro ⟨M,rfl⟩
    exact ⟨_,add_inc h M⟩

theorem add_outside (h : Disjoint A G) {X : Op Λ.Config} (hx : Λ.Supported G X) :
    ((frame h).add (Λ.Basis A)).Outside (splitAt Λ A X) := by
  intro N
  let T := N.submatrix (ab h).symm (ab h).symm
  have k : renameOp (ab h) T = N := by ext; simp [T,renameOp]
  rw [←k,add_inc]
  exact Commute.map (show Commute X (Λ.alg Gᶜ T) from
    hx.comm ⟨_,rfl⟩ disjoint_compl_right) _

theorem frame_before (h : Disjoint A G) (g : Disjoint A T) (k : T ⊆ G) :
    (frame h).Before (frame g) := by
  intro M
  have hi (Z : Λ.Region) (hz : Disjoint A Z) (L : Op (frame hz).L) :
      Λ.alg Aᶜ ((frame hz).inc L) = Λ.alg (Zᶜ \ A) L :=
    Λ.lift_partition (show (Zᶜ \ A) ∪ Z = Aᶜ by
      ext x; simp only [mem_union,mem_sdiff,mem_compl]
      have he : x ∈ A → x ∉ Z := fun hi => disjoint_left.mp hz hi
      tauto) (disjoint_left.mpr fun _ hk => mem_compl.mp (mem_sdiff.mp hk).1) L
  have hs : Λ.Supported (Tᶜ \ A) (Λ.alg Aᶜ ((frame h).inc M)) := by
    rw [hi]
    exact (show Λ.Supported (Gᶜ \ A) (Λ.alg _ M) from ⟨_,rfl⟩).mono
      (sdiff_subset_sdiff (fun _ hv => mem_compl.mpr fun ht => mem_compl.mp hv (k ht)) (Subset.refl _))
  obtain ⟨L,hL⟩ := hs
  have hinj : Function.Injective (Λ.alg Aᶜ) := by
    intro R Y e
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (by rw [←alg_norm,map_sub,e,sub_self,norm_zero])
  exact ⟨L,hinj ((hi _ g L).trans hL.symm)⟩

theorem frame_big (h : Disjoint A G) (ρ : State Λ.Config) :
    (((frame h).add (Λ.Basis A)).red (Λ.onCut A ρ)).mat = (left (ends Λ ρ h)).mat := by
  rw [Powers.Site.red_mat,Box.onCut,State.relabel_mat]
  have eq : (Λ.split A) ∘ ((frame h).add (Λ.Basis A)).split = endSplit Λ h := by
    funext x
    exact (ends_apply' h x.1.1 x.1.2 x.2).symm
  rw [restrictTo,submatrix_submatrix,eq]
  conv_rhs => rw [left_mat,ends,State.relabel_mat]
  rfl

theorem frame_buffer (h : Disjoint A G) (ρ : State Λ.Config) :
    (left ((right (Λ.onCut A ρ)).relabel (bg h))).mat = (Λ.reduce ρ (Gᶜ \ A)).mat := by
  rw [left_mat,State.relabel_mat,Λ.right_complement]
  have t : (Gᶜ \ A) ∪ G = Aᶜ := by
    ext x; simp only [mem_union,mem_sdiff,mem_compl]
    have he : x ∈ A → x ∉ G := fun hi => disjoint_left.mp h hi
    tauto
  have v := Λ.reduce_partition ρ t (disjoint_left.mpr fun _ hk => mem_compl.mp (mem_sdiff.mp hk).1)
  rw [left_mat, State.relabel_mat] at v
  exact v

theorem buffer_label {U B L V : Type} [Fintype U] [Fintype B] [Fintype L] [Fintype V]
    [DecidableEq U] [DecidableEq B] [DecidableEq L] [DecidableEq V] [Nonempty L] [Nonempty V]
    (μ : State (U × B)) (e : L × V ≃ B) :
    bufferEntropy μ {L:=L,R:=V,split:=e} = S (left ((right μ).relabel e)) := rfl

theorem residue_eq (h : Disjoint A G) (ρ : State Λ.Config) :
    residue (Λ.onCut A ρ) (frame h) + S (right (Λ.onCut A ρ)) - S (Λ.onCut A ρ)
      = Λ.cmi ρ A G := by
  have e₁ : prefixEntropy (Λ.onCut A ρ) (frame h) = S (left (ends Λ ρ h)) :=
    S_congr (frame_big h ρ)
  have e₂ : bufferEntropy (Λ.onCut A ρ) (frame h) = S (right (left (ends Λ ρ h))) :=
    (buffer_label (Λ.onCut A ρ) (bg h)).trans
      ((S_congr (frame_buffer h ρ)).trans (S_congr (ends_B ρ h)).symm)
  have e₃ : S (right (ungroup (ends Λ ρ h))) = S (right (Λ.onCut A ρ)) :=
    (S_congr (ends_BG ρ h)).trans ((S_relabel _ _).trans
      (S_congr (Λ.right_complement ρ A)).symm)
  have e₄ : S (ends Λ ρ h) = S (Λ.onCut A ρ) :=
    (S_relabel ρ (endSplit _ h)).trans (S_relabel ρ (Λ.split A)).symm
  rw [residue,e₁,e₂,←ends_cmi ρ h,conditional,e₃,e₄]
  ring

end ThermalSeparability.Strip
