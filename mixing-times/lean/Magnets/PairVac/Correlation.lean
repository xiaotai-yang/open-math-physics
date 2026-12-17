import Magnets.PairVac.Project

/-! # Unit anticorrelation across the singlet, with all mixed axes zero -/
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

lemma factor (i k : Bool) (a b : Axis) :
    (entry2 i k a b:ℂ) =
      (if a=1 then Complex.I else 1)*(if b=1 then Complex.I else 1) *
        (4 * (if a=b then (parity i k:ℂ) else 0)) := by
  by_cases h : a=b
  · subst b
    by_cases h : a=1 <;> simp [entry2,h,Complex.I_mul_I]
  simp [entry2,h]

lemma signal (i k : Bool) (a b : Axis) :
    singlet * (finger i (pauli a) * finger k (pauli b)) * singlet =
      (if a=b then (parity i k:ℂ) else 0) • singlet := by
  have h := congrArg mat (pair i k a b)
  have k₀ (c d : ℂ) (A B : Op Two) : c • A * d • B = (c*d) • (A*B) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mat_mul,mat_mul,mat_mul,mat_leg,mat_leg,mat_axis,mat_axis,map_smul,map_smul,
    k₀,Matrix.mul_smul,Matrix.smul_mul,
    mat_times,factor,←smul_smul _ _ (mat p4)] at h
  have u (a : Axis) : (if a=1 then Complex.I else 1) ≠ 0 := by split <;> simp
  have t := smul_right_injective (Op Two) (mul_ne_zero (u a) (u b)) h
  rw [singlet,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,t]
  module

end PairVac
end Chiral.Tiny
end Magnets
