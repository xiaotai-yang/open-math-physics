import Magnets.PairVac.Table
import Magnets.Device.Embed

/-! # The singlet is a nonzero real projection -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double

namespace PairVac
variable {i k : Bool} {a b : Axis}

def singlet : Op Two := (1/4:ℂ) • mat p4

lemma singlet_eq : singlet = (1/4:ℂ) • (1 - couple (finger false) (finger true)) := by
  rw [singlet,p4,mat_sub,mat_id,mat_dot _ _ _ _ (mat_leg _) (mat_leg _)]

lemma real : Lee.Plain singlet := by
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (mat_plain p4).scale (1/4)

lemma nonzero : singlet ≠ 0 := by
  intro h
  have e := congrArg (fun M : Op Two => M a₁ a₁) h
  have t : p4 a₁ a₁ = 2 := by decide +kernel
  norm_num [singlet,entry,t] at e

lemma proj : Projection singlet := by
  constructor
  · have h := congrArg mat self_adj
    rw [mat_adj] at h
    rw [IsHermitian,singlet,conjTranspose_smul,h]
    simp
  have h := congrArg mat square
  rw [mat_mul,mat_times] at h
  rw [singlet,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,smul_smul]
  norm_num

lemma no_signal (i : Bool) (a : Axis) :
    singlet * finger i (pauli a) * singlet = 0 := by
  have h := congrArg mat (vanishes i a)
  rw [mat_mul,mat_mul,mat_leg,mat_axis,map_smul,Matrix.mul_smul,Matrix.smul_mul,mat_zero] at h
  have f := (smul_eq_zero.mp h).resolve_left (by split <;> simp)
  rw [singlet,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,f,smul_zero,smul_zero]

end PairVac
end Chiral.Tiny
end Magnets
