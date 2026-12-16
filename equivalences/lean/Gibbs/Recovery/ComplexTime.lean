import Gibbs.Recovery.Imaginary
import Gibbs.Recovery.Damped

/-! # Entire imaginary-time shifts by finite spectral expansion -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Energy

variable (D : Energy μ)

def move (z : ℂ) (A : Op μ) :=
  ∑ k, Complex.exp ((D.freq k:ℂ)*z) • D.piece k A

lemma move_diff (A : Op μ) : Differentiable ℂ (fun z => D.move z A) := by
  unfold move
  fun_prop

lemma move_formula (x t : ℝ) (A : Op μ) :
    D.move (x+t*Complex.I) A = D.slide x (D.rotate t A) := by
  conv_rhs => rw [← D.pieces A, D.rotate_sum, D.slide_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rotate_piece,slide,Matrix.mul_smul,Matrix.smul_mul,power_piece,smul_smul,phase,
    Complex.ofReal_exp,Complex.ofReal_mul,← Complex.exp_add]
  congr 2
  ring

lemma move_at (x : ℝ) (A : Op μ) : D.move x A = D.slide x A := by
  have z : D.rotate 0 A = A := by
    rw [rotate,flow,evolution_zero,ContinuousLinearMap.one_apply]
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,z] using D.move_formula x 0 A

lemma move_imag (t : ℝ) (A : Op μ) :
    D.move (t*Complex.I) A = D.rotate t A := by
  simpa only [Complex.ofReal_zero,zero_add,slide,neg_zero,power_zero,one_mul,mul_one]
    using D.move_formula 0 t A

def moveCost (A : Op μ) : ℝ :=
  ∑ k, Real.exp |D.freq k| * ‖D.piece k A‖

lemma moveCost_pos (A : Op μ) : 0 ≤ D.moveCost A :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma move_bound {z : ℂ} (h : |z.re| ≤ 1) (A : Op μ) : ‖D.move z A‖ ≤ D.moveCost A := by
  unfold move moveCost
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun k _ => ?_
  rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) h)

lemma rotate_mult (t : ℝ) (A B : Op μ) :
    D.rotate t (Aᴴ * B) = (D.rotate t A)ᴴ * D.rotate t B := by
  have u : (D.rotor t)ᴴ * D.rotor t = 1 := (D.rotor_unit t).1
  simp only [rotor_action,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.rotor t)ᴴ (D.rotor t),u,one_mul]

lemma slide_star (x : ℝ) (A : Op μ) :
    (D.slide x A)ᴴ = D.slide (-x) Aᴴ := by
  rw [slide,conjTranspose_mul,conjTranspose_mul,power_star,power_star,← Matrix.mul_assoc,
    slide,neg_neg]

end Energy
end Gibbs
