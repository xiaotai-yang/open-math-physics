import Magnets.Current.Vector
import Magnets.Spin.Induced

/-! # Spin conservation on one isotropic exchange bond -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}

lemma turn_mul {ι : Type} [Fintype ι] (A B C : Op ι) :
    A ◃ₘ (B*C) = (A ◃ₘ B)*C+B*(A ◃ₘ C) := by
  simp only [turn,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc]
  module

lemma turn_site (i : Λ) (a : Axis) :
    spin Λ a 1 ◃ₘ onsite Λ (i,a) = 0 := by
  rw [turn_single,turn_comm (Commute.refl _),map_zero,smul_zero]

lemma Frame.site (p : Frame a b c z) (i : Λ) :
    spin Λ a 1 ◃ₘ onsite Λ (i,b) = z • onsite Λ (i,c) := by
  rw [turn_single,p.first,map_smul,Pi.one_apply,one_smul];rfl

lemma bond_invariant (p : Frame a b c 1) (e : Edge 2) :
    spin (ends e) a 1 ◃ₘ (two e a + two e b + two e c) = 0 := by
  simp only [two,turn_addR,turn_mul,turn_site,p.site,p.cycle.cycle.flip.site,
    one_smul,neg_smul,Matrix.neg_mul,Matrix.mul_neg,zero_mul,mul_zero]
  abel

def uniformBond (j : Edge 2 → ℝ) : Coupling 2 := fun e _ => j e
def bondOp (j : Edge 2 → ℝ) (e : Edge 2) := pairTerm (uniformBond j) e

lemma bond_rotation (a : Axis) (j : Edge 2 → ℝ) (e : Edge 2) :
    spin (ends e) a 1 ◃ₘ bondOp j e = 0 := by
  simp only [bondOp,pairTerm,uniformBond,Axis,Fin.sum_univ_three,← smul_add,turn_smulR]
  suffices h : spin (ends e) a 1 ◃ₘ (two e 0 + two e 1 + two e 2) = 0 by rw [h,smul_zero]
  fin_cases a
  · exact bond_invariant standard _
  · rw [show two e 0 + two e 1 + two e 2 = two e 1 + two e 2 + two e 0 by abel]
    exact bond_invariant standard.cycle _
  · rw [show two e 0 + two e 1 + two e 2 = two e 2 + two e 0 + two e 1 by abel]
    exact bond_invariant standard.cycle.cycle _

lemma spin_pair (a : Axis) (e : Edge 2) (f : Profile) :
    spin (ends e) a f = f e.1 • spin (ends e) a 1 +
      (f e.2 - f e.1) • onsite (ends e) (rsite e,a) := by
  rw [← sub_eq_iff_eq_add',← map_smul,← map_sub,spin_def,sum_eq_single (rsite e)]
  · simp [rsite]
  · intro i _ h
    have b := (mem_ends.mp i.property).resolve_right (fun k => h (Subtype.ext k))
    simp [b]
  · simp

end Magnets.Ward
