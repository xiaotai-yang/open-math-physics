import Magnets.Tiny.Excitation
import Magnets.Tiny.Spectrum

/-! # A vector insertion from the singlet doublet -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


lemma zero_from (R : Sq Four) (i : Two) (a : Axis)
    (h : mul R (mul (port i (atAxis a)) singlets) = zeros Four Bool) :
    mat R * tap i (pauli a) * coreP = 0 := by
  have e := congrArg mat h
  rw [mat_zero,mat_mul,mat_mul,mat_port,mat_axis,map_smul,Matrix.smul_mul,
    Matrix.mul_smul] at e
  have r : (if a = 1 then Complex.I else 1) ≠ 0 := by
    split <;> simp
  have g := (smul_eq_zero.mp e).resolve_left r
  rw [coreP,p6,mat_mul,mat_mul,Matrix.mul_smul,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,Matrix.mul_assoc (mat R) _ (mat singlets),g,Matrix.zero_mul,
    Matrix.zero_mul,smul_zero]

lemma port_zero (i : Two) (a : Axis) :
    coreP * tap i (pauli a) * coreP = 0 := by
  nth_rw 1 [coreP]
  rw [Matrix.smul_mul,Matrix.smul_mul,zero_from _ _ _ (p6_spin i a),smul_zero]

lemma port_triplet (i : Two) (a : Axis) :
    coreD * tap i (pauli a) * coreP = tap i (pauli a) * coreP := by
  have h : coreQ * tap i (pauli a) * coreP = 0 := by
    rw [coreQ,Matrix.smul_mul,Matrix.smul_mul,zero_from _ _ _ (q12_spin i a),smul_zero]
  rw [spectral,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.smul_mul,h,port_zero,smul_zero,sub_zero,add_zero]

lemma core_real : Lee.Plain coreD := by
  simpa only [coreD,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    using (mat_plain d4).scale (1/4)

lemma core_cap : ‖coreD‖ ≤ 3 := by
  rw [spectral]
  refine (norm_add_le _ _).trans ((add_le_add projP.other.bound ?_).trans
    (show 1+(2:ℝ) ≤ 3 by norm_num))
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) projQ.bound).trans (by norm_num)

end Chiral.Tiny
end Magnets
