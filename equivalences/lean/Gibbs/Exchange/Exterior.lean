import Gibbs.Exchange.Registers

/-! # A product of Gibbs states with completely arbitrary exterior terms -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {L : Interaction d} {B C : Exterior Λ S}

abbrev ambient (B : Exterior Λ S) := Bits Λ × Bath B.m
abbrev enter (B : Exterior Λ S) := leftOp (Bits Λ) (Bath B.m)
abbrev join (B C : Exterior Λ S) := same_pair (enter B) (enter C)

def initial (B C : Exterior Λ S) (D : Energy (Bits Λ)) := (B.energy D).pair (C.energy D)

lemma start_background (B C : Exterior Λ S) (a : S ⊆ Λ) {D : Energy (Bits Λ)}
    (l : D.mat = total Λ L) : Background (join B C) (initial B C D) L a := by
  let f := leftOp (ambient B) (ambient C)
  let g := rightOp (ambient B) (ambient C)
  refine ⟨f B.V + g C.V,(embed_hermitian f B.herm).add (embed_hermitian g C.herm),?_,?_⟩
  · apply see_off
    · intro X
      exact ((B.off a X).map f).add_left (apart _ C.V).symm
    · intro X
      exact (apart B.V _).add_left ((C.off a X).map g)
  · rw [initial,Energy.pair_mat]
    have m (B : Exterior Λ S) : (B.energy D).mat = enter B (total Λ L) + B.V := by
      rw [Exterior.energy_mat,l]
      rfl
    change f (B.energy D).mat + _ = (f (enter B (total Λ L)) +
      g (enter C (total Λ L))) + (f B.V + g C.V)
    rw [←right_test,m B,m C,map_add,map_add]
    unfold g
    abel

lemma initial_first (B C : Exterior Λ S) (D : Energy (Bits Λ)) (A : Op (Bits Λ)) :
    (initial B C D).gibbs.mean (leftOp (ambient B) (ambient C) (enter B A)) = B.value D A :=
  left_pair _ _ _

lemma initial_second (B C : Exterior Λ S) (D : Energy (Bits Λ)) (A : Op (Bits Λ)) :
    (initial B C D).gibbs.mean (rightOp (ambient B) (ambient C) (enter C A)) = C.value D A :=
  right_pair _ _ _

end Gibbs.Exchange
