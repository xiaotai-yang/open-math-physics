import Gibbs.Rows.Square
import Gibbs.Spectral.Form
import Gibbs.Fourier.Loss

/-! # Move Gibbs quarter-powers through single spectral components -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def factorQ (ν : ℝ) := (exp (ν/4):ℂ)

lemma factorQ_star (ν : ℝ) : star (factorQ ν) = factorQ ν := Complex.conj_ofReal _

lemma factorQ_mul (ν ω : ℝ) : factorQ ν * factorQ ω = factorQ (ν+ω) := by
  rw [factorQ,factorQ,factorQ,←Complex.ofReal_mul,←exp_add,add_div]

lemma factorQ_inv (ν : ℝ) : factorQ ν * factorQ (-ν) = 1 := by
  rw [factorQ_mul,add_neg_cancel,factorQ,zero_div,exp_zero,Complex.ofReal_one]

lemma factorQ_loss (ν ω : ℝ) :
    lossCoeff ν ω * factorQ (-ν) * factorQ ω = kernelC ν ω := by
  rw [loss_from_pair,←factorQ, mul_assoc,mul_assoc,factorQ_mul,
    show -ν+ω = -(ν-ω) by ring,factorQ_inv,mul_one]

lemma factorQ_gain (ν ω : ℝ) :
    (coeff ν ω : ℂ) * factorQ ν * factorQ ω = gainC ν ω := by
  rw [mul_assoc,factorQ_mul]
  rfl

def q (D : Energy μ) := D.power (-(1/4))

lemma right_q (D : Energy μ) (P : Op μ) (i : μ × μ) :
    D.piece i P * q D = factorQ (D.freq i) • (q D * D.piece i P) := by
  have g := congrArg (fun C => q D * C) (D.power_piece i P (1/4))
  dsimp only [q] at g
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,
    Energy.power_zero,one_mul,Matrix.mul_smul,
    show 1/4*D.freq i = D.freq i/4 by ring] at g
  exact g

lemma left_q (D : Energy μ) (P : Op μ) (i : μ × μ) :
    q D * D.piece i P = factorQ (-D.freq i) • (D.piece i P * q D) := by
  rw [right_q,smul_smul,mul_comm (factorQ _),factorQ_inv,one_smul]

lemma q_star (D : Energy μ) : (q D)ᴴ = q D := D.power_star _

lemma swap_left (D : Energy μ) (P : Op μ) (i : μ × μ) :
    q D * (D.piece i P)ᴴ = factorQ (D.freq i) • ((D.piece i P)ᴴ * q D) := by
  have t := congrArg Matrix.conjTranspose (right_q D P i)
  rwa [conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,q_star,factorQ_star] at t

lemma swap_right (D : Energy μ) (P : Op μ) (i : μ × μ) :
    (D.piece i P)ᴴ * q D = factorQ (-D.freq i) • (q D * (D.piece i P)ᴴ) := by
  have t := congrArg Matrix.conjTranspose (left_q D P i)
  rwa [conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,q_star,factorQ_star] at t

end Rows
end Gibbs
