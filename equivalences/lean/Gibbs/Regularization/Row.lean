import Gibbs.Regularization.Compression

/-! # One residual, its product law and the partner under adjoints -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

def row (D : Energy μ) (A Y : Op μ) := A*Y-Y*D.slide (1/2) A

def move (D : Energy μ) (A : Op μ) (s t : ℝ) := D.rotate t (D.slide s A)

lemma slide_add (D : Energy μ) (s t : ℝ) (A : Op μ) :
    D.slide s (D.slide t A) = D.slide (s+t) A := by
  rw [Energy.slide,Energy.slide,Energy.slide,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc _ (D.power (-t)),Energy.power_mul,Energy.power_mul,neg_add_rev]

lemma slide_prod (D : Energy μ) (s : ℝ) (A B : Op μ) :
    D.slide s (A*B) = D.slide s A * D.slide s B := by
  simp only [Energy.slide,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (D.power (-s)),Energy.power_mul,neg_add_cancel,Energy.power_zero,one_mul]

lemma row_prod (D : Energy μ) (A B Y : Op μ) :
    row D (A*B) Y = A*row D B Y + row D A Y * D.slide (1/2) B := by
  rw [row,slide_prod,row,row]
  noncomm_ring

lemma rotate_adj (D : Energy μ) (t : ℝ) (A : Op μ) : (D.rotate t A)ᴴ = D.rotate t Aᴴ := by
  simp only [Energy.rotor_action,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma move_adj (D : Energy μ) (A : Op μ) (s t : ℝ) :
    (move D A s t)ᴴ = move D Aᴴ (-s) t := by rw [move,rotate_adj,Energy.slide_star];rfl

lemma slide_move (D : Energy μ) (A : Op μ) (r s t : ℝ) :
    D.slide r (move D A s t) = move D A (r+s) t := by
  rw [move,move,←slide_add]
  apply D.toBasis_injective
  ext i j : 1
  have v (B : Op μ) : coeff D (D.rotate t B) (i,j) =
      phase (D.freq (i,j)) t * coeff D B (i,j) := D.rotate_coord t B i j
  change coeff D (D.slide r (D.rotate t (D.slide s A))) (i,j) =
    coeff D (D.rotate t (D.slide r (D.slide s A))) (i,j)
  rw [diag_shift,v,v,diag_shift D (D.slide s A) r,mul_left_comm]

lemma flip_error (ρ : State μ) (Y : Op μ) (τ : State μ) (ε : ℝ)
    (D : Energy μ) (A : Op μ) :
    defectR ρ.spectrumLog D (compress Y τ ρ ε) A =
      (defectL ρ.spectrumLog D (compress Y τ ρ ε) (D.slide (1/2) A)ᴴ)ᴴ := by
  have z : D.slide (1/2) (D.slide (1/2) A)ᴴ = Aᴴ := by
    rw [Energy.slide_star,slide_add,add_neg_cancel,Energy.slide,neg_zero,Energy.power_zero,
      one_mul,mul_one]
  change ρ.spectrumLog.power (1/2) * D.slide (1/2) A -
    compress Y τ ρ ε A * ρ.spectrumLog.power (1/2) =
    ((D.slide (1/2) A)ᴴ * ρ.spectrumLog.power (1/2) - ρ.spectrumLog.power (1/2) *
      compress Y τ ρ ε (D.slide (1/2) (D.slide (1/2) A)ᴴ))ᴴ
  rw [z,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,compress_star,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose,Energy.power_star]

end Regularization
end Gibbs
