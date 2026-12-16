import Gibbs.Feedback.Pairing

/-! # Dimension-free bounds from the trace of the weight -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open CkgGap

lemma hsL (A B : Op μ) : matHsNorm (A*B) ≤ ‖A‖ * matHsNorm B :=
  matHsNorm_mul_le_opNorm_mul_hsNorm _ _

lemma hsR (A B : Op μ) : matHsNorm (A*B) ≤ matHsNorm A * ‖B‖ :=
  matHsNorm_mul_le_hsNorm_mul_opNorm _ _

lemma mass (A X Y : Op μ) :
    |m A X Y| ≤ (matHsNorm (root A))^2 * (‖X‖ * ‖Y‖) := by
  rw [m_pair]
  apply (Skew.cauchy _ _).trans
  apply (mul_le_mul (hsR _ _)
    (hsL _ _) (matHsNorm_nonneg _)
    ((matHsNorm_nonneg _).trans (hsR _ _))).trans
  exact (by ring : _ = (matHsNorm (root A))^2 * (‖X‖ * ‖Y‖)).le

lemma trace_mass (p : A.PosSemidef) : matHsNorm (root A) ^ 2 = (trace A).re := by
  rw [matHsNorm_sq,matHsNormSq,matInner,root_star,square p]

lemma m_bound (p : A.PosSemidef) (u : ‖X‖ ≤ 1) (v : ‖Y‖ ≤ 1) :
    |m A X Y| ≤ (trace A).re := by
  apply (mass A X Y).trans
  apply (mul_le_of_le_one_right (sq_nonneg _) (mul_le_one₀ u (norm_nonneg _) v)).trans
  exact (trace_mass p).le

lemma m_unit (ρ : State μ) (u : ‖X‖ ≤ 1) (v : ‖Y‖ ≤ 1) : |m ρ.mat X Y| ≤ 1 := by
  simpa only [ρ.trace_mat,Complex.one_re] using m_bound ρ.psd u v

lemma m_mean (p : A.PosSemidef) (X : Op μ) :
    m A 1 X = (trace (A * X)).re := by
  rw [m,Skew.pair,conjTranspose_one,one_mul,trace_mul_cycle,square p]

lemma m_map (f : V * root C = root A) (X Y : Op μ) :
    m C X (sandwich V Y) = m A X Y := by
  have g := congrArg Matrix.conjTranspose f
  rw [conjTranspose_mul,root_star,root_star] at g
  rw [m,m,sandwich_apply,← mul_assoc,← mul_assoc,g,mul_assoc, f]

end Gibbs.Feedback
