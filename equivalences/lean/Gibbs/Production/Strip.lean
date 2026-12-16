import Gibbs.Production.Path
import Gibbs.Endpoint.Slope

/-! # Boundedness of the Dirichlet interpolation on the closed strip -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma product_bound {a b : ℝ} (h : ‖A‖ ≤ a) (k : ‖C‖ ≤ b) :
    ‖A*C‖ ≤ a*b := (norm_mul_le _ _).trans
  (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

lemma app_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Op μ →L[ℂ] E) {a : ℝ} (h : ‖A‖ ≤ a) :
    ‖T A‖ ≤ ‖T‖*a :=
  (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma strip (L : Generator μ) (B S : State μ) : Endpoint.OnStrip (path L B S) := by
  obtain ⟨C,_,m⟩ := X_bound B S
  let b := ‖B.eval sqrt‖
  refine ⟨‖tr μ‖*(b*C*b*(‖L‖*C)),fun z i j => ?_⟩
  have k := m (1-z) (by simpa using sub_nonneg.mpr j)
    (by rw [Complex.sub_re,Complex.one_re]; linarith)
  rw [path,norm_neg]
  exact app_bound _ (product_bound (product_bound
    (product_bound le_rfl k) le_rfl) (app_bound _ (m z i j)))

end Gibbs.Production
