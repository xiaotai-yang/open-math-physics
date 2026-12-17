import Magnets.Ward.Algebra
import Gibbs.Locality.Supported
import Gibbs.Geometry.Distance

/-! # Spin charges with an arbitrary spatial profile -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}


structure Frame (a b c : Axis) (z : ℂ) : Prop where
  first : pauli a ◃ₘ pauli b = z • pauli c
  second : pauli b ◃ₘ pauli c = z • pauli a
  third : pauli c ◃ₘ pauli a = z • pauli b
  sq : z*z = 1

lemma Frame.cycle (p : Frame a b c z) : Frame b c a z :=
  ⟨p.second,p.third,p.first,p.sq⟩

lemma Frame.flip (p : Frame a b c z) : Frame b a c (-z) := by
  refine ⟨?_,?_,?_,by rw [neg_mul_neg,p.sq]⟩
  · rw [turn_opp,p.first,neg_smul]
  · rw [turn_opp,p.third,neg_smul]
  · rw [turn_opp,p.second,neg_smul]

lemma Frame.norm (p : Frame a b c z) : ‖z‖ = 1 := by
  have e := congrArg Norm.norm p.sq
  rw [norm_mul,norm_one] at e
  nlinarith [norm_nonneg z]

lemma standard : Frame 0 1 2 1 := by
  refine ⟨?_,?_,?_,by simp⟩ <;>
    ext i j : 1 <;> cases i <;> cases j <;>
      norm_num [turn,pauli,Matrix.mul_apply,Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

abbrev Profile := Site 2 → ℂ

def spin (Λ : Region 2) (a : Axis) : Profile →ₗ[ℂ] Op (Bits Λ) where
  toFun f := ∑ i : Λ, f i.val • onsite Λ (i,a)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]; rfl

variable {f g h : Profile}

lemma spin_def (f : Profile) : spin Λ a f = ∑ i : Λ, f i.val • onsite Λ (i,a) := rfl

lemma spin_star (f : Profile) : (spin Λ a f)ᴴ = spin Λ a (star f) := by
  simp only [spin_def,conjTranspose_sum,conjTranspose_smul,(onsite_hermitian _ _).eq,Pi.star_apply]

lemma turn_single (i : Λ) (a b : Axis) (f : Profile) :
    spin Λ a f ◃ₘ onsite Λ (i,b) = f i.val • atSite i (pauli a ◃ₘ pauli b) := by
  rw [spin_def,turn_sumL,sum_eq_single i]
  · rw [turn_smulL]
    simp only [turn,onsite,map_smul,map_sub,map_mul]
  · intro j _ e
    rw [turn_smulL,turn_comm (onsite_commute (x := j) (y := i)
      (fun h => e (Subtype.ext h)) a b),smul_zero]
  · simp

lemma turn_spin (a b : Axis) (f g : Profile) :
    spin Λ a f ◃ₘ spin Λ b g =
      ∑ i : Λ, (f i.val * g i.val) • atSite i (pauli a ◃ₘ pauli b) := by
  rw [spin_def g,turn_sumR]
  exact sum_congr rfl fun i _ => by rw [turn_smulR,turn_single,smul_smul,mul_comm]

lemma Frame.spin_pair (p : Frame a b c z) (f g : Profile) :
    spin Λ a f ◃ₘ spin Λ b g = z • spin Λ c (f*g) := by
  rw [turn_spin,p.first,spin_def,Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_comm]; rfl

lemma spin_same (a : Axis) (f g : Profile) :
    spin Λ a f ◃ₘ spin Λ a g = 0 := by
  simp [turn_spin,turn_comm (Commute.refl (pauli a))]

lemma Frame.rotate (p : Frame a b c z) (g : Profile) :
    spin Λ a 1 ◃ₘ spin Λ b g = z • spin Λ c g := by rw [p.spin_pair,one_mul]

end Magnets.Ward
