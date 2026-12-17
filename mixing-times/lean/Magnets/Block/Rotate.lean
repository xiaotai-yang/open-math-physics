import Magnets.Barrier.Kinetic
import Gibbs.Entropy.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Exact changes of basis in the presence of auxiliary spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


abbrev Gate (μ : Type) [Fintype μ] [DecidableEq μ] := ↥(unitary (Op μ))

def turn (u : Gate μ) : Op μ ≃⋆ₐ[ℂ] Op μ := Unitary.conjStarAlgAut ℂ (Op μ) u

lemma turn_eq (u : Gate μ) (A : Op μ) : turn u A = u.val * A * u.valᴴ := rfl

lemma turn_inv (u : Gate μ) (A : Op μ) : turn u⁻¹ A = u.valᴴ * A * u.val := by
  rw [←Unitary.star_eq_inv,turn,Unitary.conjStarAlgAut_star_apply];rfl

lemma turn_mul (u w : Gate μ) (A : Op μ) : turn (u*w) A = turn u (turn w A) :=
  Unitary.conjStarAlgAut_mul_apply ..

@[simp] lemma turn_one (A : Op μ) : turn (1 : Gate μ) A = A := by rw [turn,map_one];rfl

@[simp] lemma turn_undo (u : Gate μ) (A : Op μ) : turn u (turn u⁻¹ A) = A := by
  rw [←turn_mul,mul_inv_cancel,turn_one]

@[simp] lemma undo_turn (u : Gate μ) (A : Op μ) : turn u⁻¹ (turn u A) = A := by
  rw [←turn_mul,inv_mul_cancel,turn_one]

@[simp] lemma turn_norm (u : Gate μ) (A : Op μ) : ‖turn u A‖ = ‖A‖ := by
  rw [turn_eq,←Matrix.star_eq_conjTranspose,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.property),
    CStarRing.norm_mem_unitary_mul _ u.property]

lemma turn_star (u : Gate μ) (A : Op μ) : turn u Aᴴ = (turn u A)ᴴ := map_star _ _

lemma turn_brack (u : Gate μ) (A B : Op μ) : turn u (brack A B) = brack (turn u A) (turn u B) := by
  rw [brack_apply,brack_apply,map_sub,map_mul,map_mul]

lemma turn_positive (u : Gate μ) (h : A.PosSemidef) : (turn u A).PosSemidef :=
  h.mul_mul_conjTranspose_same _

def frame (u : Gate μ) (D : Energy μ) : Energy μ where
  U := u.val * D.U
  unit := (unitary _).mul_mem u.property D.unit
  E := D.E

lemma frame_mat (u : Gate μ) (D : Energy μ) : (frame u D).mat = turn u D.mat := by
  simp only [frame,Energy.mat,turn_eq,conjTranspose_mul,Matrix.mul_assoc]

lemma frame_gibbs [Nonempty μ] (u : Gate μ) (D : Energy μ) :
    (frame u D).gibbs = D.gibbs.conjBy u.property := rfl

lemma turn_mean (u : Gate μ) (ρ : State μ) (A : Op μ) :
    (ρ.conjBy u.property).mean (turn u A) = ρ.mean A := by
  rw [push_conjugation u.property,conjugation_apply,←turn_inv,undo_turn]

lemma frame_mean [Nonempty μ] (u : Gate μ) (D : Energy μ) (A : Op μ) :
    (frame u D).gibbs.mean (turn u A) = D.gibbs.mean A :=
  by rw [frame_gibbs,turn_mean]

lemma size_turn [Nonempty μ] (u : Gate μ) (D : Energy μ) (A : Op μ) :
    Barrier.size (frame u D) (turn u A) = Barrier.size D A := by
  apply (sq_eq_sq₀ (Barrier.size_nn _ _) (Barrier.size_nn _ _)).mp
  rw [Barrier.size_sq,Barrier.size_sq,←turn_star,←map_mul,frame_mean]

end Chiral
end Magnets
