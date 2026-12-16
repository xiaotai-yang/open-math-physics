import Gibbs.Replica.Inclusions

/-! # A retained flag leaves the separating layer unchanged -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

open Contraction
lemma flagged_layer (h : Layer j f e) :
    Layer (levels Bool j) (levels Bool f) ((leftOp μ Bool).comp e) := by
  constructor
  · intro Y A
    rw [← StarAlgHom.comp_apply (levels Bool f) (levels Bool j),level_comp]
    exact level_commute (f:=f.comp j) (X:=e Y) (fun Z => h.distant Y Z) A
  intro B b
  obtain ⟨C,q⟩ := drop_register (W:=B) (fun X => by
    have t := b ((1:Op ι) ⊗ₖ X)
    rwa [levels_tensor,map_one] at t)
  have c (L : Op ι) : Commute C (j L) := by
    have w := b (L ⊗ₖ (1:Op Bool))
    rw [q,levels_tensor] at w
    exact tensor_commutes w
  obtain ⟨A,a⟩ := h.full C c
  refine ⟨A,?_⟩
  rw [q,levels_tensor,a]
  rfl

lemma flagged_frame {d : ℕ} {Λ I : Region d} {i : I ⊆ Λ}
    {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (h : Frame i g f) :
    Frame i ((leftOp μ Bool).comp g) (levels Bool f) := by
  obtain ⟨l,c⟩ := h.inside
  refine ⟨⟨(leftOp κ Bool).comp l,fun X => ?_⟩,fun A k => level_commute (h.remote A k)⟩
  rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,left_map,c]

lemma flagged_kept {d : ℕ} {Λ I : Region d} {i : I ⊆ Λ}
    {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (h : Frame i g (f.comp j)) :
    Frame i ((leftOp μ Bool).comp g) ((levels Bool f).comp (levels Bool j)) := by
  rw [level_comp]
  exact flagged_frame h

end Gibbs.Replica
