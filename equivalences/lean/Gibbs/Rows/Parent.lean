import Gibbs.Rows.Reverse
import Gibbs.Rows.Terms

/-! # The exact parent identity with no uncontrolled change of drift -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

variable (D : Energy μ) (P A : Op μ)

lemma drag :
    (D.modes P).loss = ∑ i, ∑ j, lossCoeff (D.freq i) (D.freq j) •
      ((D.piece i P)ᴴ * D.piece j P) := by
  simp only [Modes.loss,Modes.form,mul_one]
  rfl

lemma drag_adjoint :
    (D.modes P).lossᴴ = ∑ i, ∑ j, lossCoeff (D.freq j) (D.freq i) •
      ((D.piece i P)ᴴ * D.piece j P) := by
  rw [drag,Finset.sum_comm]
  simp only [conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose,loss_star]

lemma gain :
    Modes.pair coeff (D.modes P) (D.modes P) A =
      ∑ i, ∑ j, (coeff (D.freq i) (D.freq j):ℂ) • ((D.piece i P)ᴴ * A * D.piece j P) :=
  rfl

lemma quarter_single :
    D.quarter (CKG.single D P A) =
      q D * (Modes.pair coeff (D.modes P) (D.modes P) A) * q D -
      q D * ((D.modes P).lossᴴ * A) * q D - q D * (A * (D.modes P).loss) * q D := by
  rw [CKG.single_modes,Modes.action,Energy.quarter]
  simp only [Matrix.mul_sub,Matrix.sub_mul,q]

theorem intertwine :
    parent D P (D.quarter A) = -D.quarter (CKG.single D P A) := by
  rw [quarter_single,gain,drag_adjoint,drag]
  simp only [Finset.mul_sum,Finset.sum_mul,left_piece,right_piece,gain_piece,parent,
    transformed,sum_sub_distrib,sum_add_distrib]
  abel

theorem exact_form (p : P.IsHermitian) :
    cost D.freq (modes D P (D.quarter A)) = -(kms D.root A (CKG.single D P A)).re := by
  rw [←trace_parent D p,intertwine,pairing,Matrix.mul_neg,trace_neg,Complex.neg_re,
    Energy.quarter_inner]

end Rows
end Gibbs
