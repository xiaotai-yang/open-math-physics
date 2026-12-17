import Magnets.Current.Vector
import Gibbs.Remote.Embedding

/-! # Passing between an annulus and the ambient matrix algebra -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}

lemma local_iso (i : S ⊆ Λ) (Y : Op (Bits S)) : ‖localOp i Y‖ = ‖Y‖ := by
  apply le_antisymm (localOp_norm _ _)
  have h := Remote.norm_of (localOp i)
    (embed_hermitian _ (isHermitian_conjTranspose_mul_self Y))
  rw [map_mul,embed_star] at h
  change ‖star Y * Y‖ ≤ ‖star (localOp i Y) * localOp i Y‖ at h
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self] at h
  nlinarith only [h,norm_nonneg (localOp i Y)]

lemma raise_site (i : S ⊆ Λ) (x : S) (a : Axis) :
    localOp i (onsite S (x,a)) = onsite Λ (⟨x.val,i x.property⟩,a) := by
  simp only [onsite,atSite,StarAlgHom.comp_apply,localOp_trans]

lemma raise_turn (i : S ⊆ Λ) (Y Z : Op (Bits S)) :
    localOp i (Y ◃ₘ Z) = localOp i Y ◃ₘ localOp i Z := by
  simp only [turn,map_smul,map_sub,map_mul]

lemma raise_joint (i : S ⊆ Λ) (Y Z : Op (Bits S)) :
    localOp i (Y ◇ₘ Z) = localOp i Y ◇ₘ localOp i Z := by
  simp only [joint,map_smul,map_add,map_mul]

lemma raise_spin (i : S ⊆ Λ) (a : Axis) (f : Profile) (Y : Op (Bits S)) :
    localOp i (spin S a f ◃ₘ Y) = spin Λ a f ◃ₘ localOp i Y := by
  rw [turn_inside (Supported.of_local i Y),spin_def,turn_sumL,map_sum]
  refine sum_bij' (fun j _ => ⟨j.val,i j.property⟩)
    (fun j h => ⟨j.val,(mem_filter.mp h).2⟩)
    (fun j _ => mem_filter.mpr ⟨mem_univ _,j.property⟩) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun j _ => ?_)
  rw [turn_smulL,map_smul,raise_turn,raise_site]

lemma supported_pull (i : S ⊆ Λ) {Y : Op (Bits S)} (p : Supported T (localOp i Y)) :
    Supported T Y := by
  intro j m
  have b := p.off (⟨j.val,i j.property⟩ : Λ) (mem_sdiff.mp m).2
  have e (a : Axis) : Commute Y (onsite S (j,a)) := by
    apply Remote.injective (localOp i)
    rw [map_mul,map_mul,raise_site]
    exact (all_axis _ b a).eq
  exact ⟨e _,e _⟩

lemma pull_vector (i : S ⊆ Λ) {G : Axis → Op (Bits S)}
    (p : SpinVector (fun a => localOp i (G a))) : SpinVector G where
  same a := by
    apply Remote.injective (localOp i)
    rw [raise_spin,map_zero]; exact p.same _
  other h := by
    apply Remote.injective (localOp i)
    rw [raise_spin,map_smul]; exact p.other h
  herm a := by
    apply Remote.injective (localOp i)
    rw [embed_star]; exact p.herm _

end Magnets.Ward
