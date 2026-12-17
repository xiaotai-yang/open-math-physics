import Magnets.Current.Symmetry
import Magnets.Current.Twirl
import Magnets.Current.Local

/-! # Local approximations that transform as a spin vector -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}

structure SpinVector (F : Axis → Op (Bits Λ)) : Prop extends Polar F where
  herm : ∀ a, (F a)ᴴ = F a

lemma SpinVector.sub (p : SpinVector F) (q : SpinVector H) :
    SpinVector (F - H) where
  same a := by simp only [Pi.sub_apply,turn_subR,p.same,q.same,sub_zero]
  other h := by simp only [Pi.sub_apply,turn_subR,p.other h,q.other h,smul_sub]
  herm a := by simp only [Pi.sub_apply,conjTranspose_sub,p.herm,q.herm]

lemma SpinVector.smeared (p : SpinVector F) (q : ∀ a, spin Λ a 1 ◃ₘ D.mat = 0) :
    SpinVector (fun a => smear D 2 (F a)) where
  same a := by rw [smear_turn (q a),p.same,map_zero]
  other h := by rw [smear_turn (q _),p.other h,map_smul]
  herm a := by rw [smear_star,p.herm]

lemma SpinVector.twirl (p : SpinVector F) (i : Λ) :
    SpinVector (fun a => Gibbs.twirl i (F a)) where
  same a := by rw [← twirl_spin,p.same,map_zero]
  other h := by rw [← twirl_spin,p.other h,map_smul]
  herm a := by rw [twirl_star,p.herm]

theorem SpinVector.trim (p : SpinVector F) (Z : Region 2) (h : Z ⊆ Λ) :
    ∃ H : Axis → Op (Bits Λ), SpinVector H ∧ ∀ a, Central Z (H a) ∧
      ‖H a‖ ≤ ‖F a‖ ∧ ‖F a - H a‖ ≤ ∑ x ∈ Z, ‖osc Λ x (F a)‖ := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨F,p,fun _ => ⟨fun _ k => (notMem_empty _ k).elim,le_rfl,by simp⟩⟩
  | @insert i Z hi ih =>
    obtain ⟨H,v,e⟩ := ih (subset_trans (subset_insert _ _) h)
    let x : Λ := ⟨i,h (mem_insert_self _ _)⟩
    refine ⟨_,v.twirl x,fun a => ⟨?_,(twirl_norm x _).trans (e a).2.1,?_⟩⟩
    · intro y hy
      rcases mem_insert.mp hy with g|g
      · rw [show y = x from Subtype.ext g]
        exact twirl_central _ _
      · exact ((e a).1 y g).twirl_other (fun k => hi (show x.val ∈ Z from k.symm ▸ g))
    · rw [sum_insert hi, osc_apply x]
      apply (norm_sub_le_norm_sub_add_norm_sub (F a) (Gibbs.twirl x (F a)) _).trans
      rw [← map_sub]
      exact add_le_add le_rfl ((twirl_norm _ _).trans (e a).2.2)

end Magnets.Ward
