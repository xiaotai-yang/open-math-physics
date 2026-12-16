import Gibbs.Rows.Integral

/-! # Scalar detailed balance and the two transformed coefficients -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def half (u : ℝ) := (exp (u/2):ℂ)
def kernelC (ν ω : ℝ) := (kernel ν ω:ℂ)
def gainC (ν ω : ℝ) := (coeff ν ω:ℂ) * (exp ((ν+ω)/4):ℂ)

lemma half_star (ν : ℝ) : star (half ν) = half ν := Complex.conj_ofReal _

lemma half_cancel (ν : ℝ) : half ν * half (-ν) = 1 := by
  rw [half,half,←Complex.ofReal_mul,←exp_add,neg_div,add_neg_cancel,exp_zero,
    Complex.ofReal_one]

lemma reflect (ν ω : ℝ) : kernelC (-ω) (-ν) = kernelC ν ω * half ν * half ω := by
  rw [kernelC,kernel,reflect_coeff,coeff_symm ω ν,
    show -ν - -ω = ω-ν by ring,add_div,exp_add,half,half,kernelC,kernel]
  push_cast
  ring

lemma swap_kernel (ν ω : ℝ) : kernelC ω ν = kernelC ν ω := by
  rw [kernelC,kernelC,kernel,kernel,coeff_symm ω ν,sechWeight,sechWeight,neg_sub,neg_sub,
    add_comm (exp ((ν-ω)/4))]

lemma gain_from_pair (ν ω : ℝ) :
    kernelC ν ω * (half ω + half ν) = gainC ν ω := by
  have b : exp (ω/2) + exp (ν/2) =
      (exp ((ω-ν)/4) + exp (-(ω-ν)/4)) * exp ((ν+ω)/4) := by
    rw [add_mul,←exp_add,←exp_add]
    ring_nf
  rw [kernelC,kernel,half,half,←Complex.ofReal_add,b,←Complex.ofReal_mul,gainC,
    ←Complex.ofReal_mul, mul_assoc,sechWeight,inv_mul_cancel_left₀ (by positivity)]

lemma loss_from_pair (ν ω : ℝ) : lossCoeff ν ω =
    kernelC ν ω * (exp ((ν-ω)/4):ℂ) := by
  rw [lossCoeff,shift_coeff,kernelC,kernel]
  push_cast
  ring

lemma loss_star (ν ω : ℝ) : star (lossCoeff ν ω) = lossCoeff ν ω :=
  Complex.conj_ofReal _

end Rows
end Gibbs
