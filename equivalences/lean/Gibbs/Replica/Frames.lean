import Gibbs.Replica.Paired
import Gibbs.Replica.Transfer

/-! # Both replica frames have the same separating layer -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g₁ g₂)

lemma see_first (i : I ⊆ Λ) : Frame i g₁ (see v i) := by
  refine ⟨⟨leftOp _ _,fun X => (see_left v i X).symm⟩,?_⟩
  intro B h
  exact see_off v i ((basic_frame i g₁).remote B h) (fun _ => v _ _)

lemma see_second (i : I ⊆ Λ) : Frame i g₂ (see v i) := by
  refine ⟨⟨rightOp _ _,fun X => (see_right v i X).symm⟩,?_⟩
  intro B h
  exact see_off v i (fun _ => (v _ _).symm) ((basic_frame i g₂).remote B h)

lemma see_disjoint (i : I ⊆ Λ) (q : Q ⊆ Λ) (h : Disjoint I Q) (X Y) :
    Commute (see v i X) (see v q Y) := by
  apply see_off
  · intro Z
    exact ((see_first v i).out q (Supported.of_local q Z) h.symm X).symm
  · intro Z
    exact ((see_second v i).out q (Supported.of_local q Z) h.symm X).symm

lemma shell (i : I ⊆ Q) (q : Q ⊆ Λ) :
    Contraction.Layer (inclusion i) (see v q)
      (see v ((sdiff_subset : Q\I ⊆ Q).trans q)) := by
  constructor
  · intro X Y
    rw [← StarAlgHom.comp_apply (see v q),see_sub]
    exact see_disjoint v _ _ sdiff_disjoint X Y
  intro B h
  obtain ⟨C,rfl⟩ := paired_outside i h
  exact ⟨C,by rw [← StarAlgHom.comp_apply (see v q),see_sub]⟩

end Gibbs.Replica
