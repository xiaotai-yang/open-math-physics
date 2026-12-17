import Magnets.AxisOrder.Entries

/-! # Removal of the additive scalar in the energy -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

lemma exp_scalar (μ : Type) [Fintype μ] [DecidableEq μ] (a : ℝ) :
    NormedSpace.exp ((a:ℂ) • (1 : Op μ)) = (exp a:ℂ) • (1 : Op μ) := by
  rw [← diagonal_one,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_one,Complex.ofReal_exp,
    Complex.exp_eq_exp_ℂ]

variable [Nonempty μ] {D : Energy μ}

lemma shifted (h : H + D.mat = (a:ℂ) • (1 : Op μ)) :
    NormedSpace.exp H = ((exp a * D.Z:ℝ):ℂ) • D.gibbs.mat := by
  rw [eq_add_neg_of_add_eq h,Matrix.exp_add_of_commute _ _
    ((Commute.one_left _).smul_left _),exp_scalar,←D.boltzmann,
    Matrix.smul_mul,one_mul,smul_smul,Complex.ofReal_mul]

lemma normalize (h : H + D.mat = (a:ℂ) • (1 : Op μ))
    (k : tr (P * NormedSpace.exp H) ≤ b * tr (NormedSpace.exp H)) :
    (D.gibbs.mean P).re ≤ b := by
  have t := mul_pos (exp_pos a) D.Z_pos
  rw [tr_mul,shifted h,Matrix.smul_mul,tr,tr,trace_smul,trace_smul,
    State.trace_mat,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,mul_one,
    Complex.ofReal_re,mul_comm b] at k
  exact le_of_mul_le_mul_left k t

end Magnets.AxisOrder
