import Magnets.Ward.Pair
import Magnets.Ward.Local

/-! # A vector current and the second-order quantities it defines -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}


abbrev Stream (Λ : Region 2) := Axis → Profile →ₗ[ℂ] Op (Bits Λ)

structure Polar (Y : Axis → Op (Bits Λ)) : Prop where
  same : ∀ a, spin Λ a 1 ◃ₘ Y a = 0
  other : ∀ {a b c z}, Frame a b c z → spin Λ a 1 ◃ₘ Y b = z • Y c

structure IsCurrent (X : Stream Λ) : Prop where
  zero : ∀ a, X a 1 = 0
  real : ∀ a f, (X a f)ᴴ = X a (star f)
  vector : ∀ f, Polar (fun a => X a f)

variable {X : Stream Λ}

def src (X : Stream Λ) (a : Axis) (f : Profile) : Source (Bits Λ) :=
  (spin Λ a f,X a f)

def Z (X : Stream Λ) (a b : Axis) (f : Profile) :=
  score (src X a f) (src X b (star f))
def L (X : Stream Λ) (a b : Axis) (f : Profile) (A : Op (Bits Λ)) :=
  action (src X a f) (src X b (star f)) A
def responseTerm (X : Stream Λ) (a : Axis) (f : Profile) :=
  spin Λ a f ◃ₘ X a f

lemma Z_eq (X : Stream Λ) (a b : Axis) (f : Profile) :
    Z X a b f = X a f ◇ₘ X b (star f) - spin Λ a f ◃ₘ X b (star f) := rfl

lemma L_eq (X : Stream Λ) (a b : Axis) (f : Profile) (A : Op (Bits Λ)) :
    L X a b f A = spin Λ b (star f) ◃ₘ spin Λ a f ◃ₘ A -
      X b (star f) ◃ₘ X a f ◃ₘ A := rfl

lemma L_smul (X : Stream Λ) (a b : Axis) (f : Profile) (z : ℂ) (A : Op (Bits Λ)) :
    L X a b f (z • A) = z • L X a b f A := by simp only [L_eq,turn_smulR,smul_sub]

lemma L_add (X : Stream Λ) (a b : Axis) (f : Profile) (A B : Op (Bits Λ)) :
    L X a b f (A+B) = L X a b f A + L X a b f B := by
  simp only [L_eq,turn_addR]
  module

lemma L_sub (X : Stream Λ) (a b : Axis) (f : Profile) (A B : Op (Bits Λ)) :
    L X a b f (A-B) = L X a b f A - L X a b f B := by
  simp only [L_eq,turn_subR]
  module

lemma L_sum {κ : Type*} (X : Stream Λ) (a b : Axis) (f : Profile) (I : Finset κ)
    (A : κ → Op (Bits Λ)) :
    L X a b f (∑ i ∈ I, A i) = ∑ i ∈ I, L X a b f (A i) := by
  simp only [L_eq,turn_sumR,sum_sub_distrib]

lemma IsCurrent.same (p : IsCurrent X) (a : Axis) (f : Profile) :
    spin Λ a 1 ◃ₘ X a f = 0 := (p.vector f).same a

lemma IsCurrent.other (p : IsCurrent X) (y : Frame a b c z) (f : Profile) :
    spin Λ a 1 ◃ₘ X b f = z • X c f := (p.vector f).other y

lemma IsCurrent.Z_star (p : IsCurrent X) (a b : Axis) (f : Profile) :
    (Z X a b f)ᴴ = Z X a b (star f) := by
  simp only [Z_eq,conjTranspose_sub,joint_star,turn_star,p.real,spin_star]

lemma IsCurrent.L_star (p : IsCurrent X) (a b : Axis) (f : Profile) (A : Op (Bits Λ)) :
    (L X a b f A)ᴴ = L X a b (star f) Aᴴ := by
  simp only [L_eq,conjTranspose_sub,turn_star,p.real,spin_star]

lemma IsCurrent.first (p : IsCurrent X) (e : Frame a b c z) (f : Profile) :
    spin Λ a 1 ◃ₘ Z X a b f = z • Z X a c f := by
  rw [Z_eq,Z_eq,turn_subR,turn_joint,jacobi,p.same,spin_same,joint_zeroL,turn_zeroL,
    zero_add,zero_add,p.other e,joint_smulR,turn_smulR,smul_sub]

lemma IsCurrent.second (p : IsCurrent X) (e : Frame a b c z) (f : Profile) :
    spin Λ b 1 ◃ₘ Z X a b f = (-z) • Z X c b f := by
  rw [Z_eq,Z_eq,turn_subR,turn_joint,jacobi,p.same,turn_zeroR,joint_zeroR,
    add_zero,add_zero,p.other e.flip,e.flip.rotate,joint_smulL,turn_smulL,smul_sub]

lemma IsCurrent.diagonal (p : IsCurrent X) (e : Frame a b c z) (f : Profile) :
    spin Λ b 1 ◃ₘ spin Λ a 1 ◃ₘ Z X a b f =
      Z X a a f - Z X c c f := by
  rw [p.first e,turn_smulR,Z_eq,Z_eq,Z_eq,turn_subR,turn_joint,jacobi,
    p.other e.flip,p.other e.cycle,e.flip.rotate,joint_smulR,turn_smulR,joint_smulL,
    turn_smulL,smul_sub,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_neg,e.sq,neg_smul,neg_smul,one_smul,one_smul,one_smul,one_smul]
  module

end Magnets.Ward
