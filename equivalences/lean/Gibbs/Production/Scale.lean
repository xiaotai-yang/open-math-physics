import Gibbs.Production.Quarter

/-! # Absorbing the partition function into a single observable -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

variable [Nonempty μ]

lemma quarter_scale (D : Energy μ) :
    pw D.gibbs (1/4) = (exp (-(1/4) * log D.Z):ℂ) • D.power (-(1/4)) := by
  rw [show (1/4:ℂ) = ↑(1/4:ℝ) by norm_num,pw_real,State.eval,
    Energy.power,Energy.fromBasis,←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
  congr 3
  funext i
  change (exp (1/4 * log (D.gibbs.p i)):ℂ) =
    (exp (-(1/4) * log D.Z):ℂ) * (exp (-(1/4) * D.E i):ℂ)
  rw [←Complex.ofReal_mul,←exp_add,D.log_gibbs]
  congr 2
  ring

lemma rescale (D : Energy μ) (L : Generator μ) (A : Op μ) :
    ∃ C, wrap D.gibbs A = D.quarter C ∧ wrap D.gibbs (L A) = D.quarter (L C) := by
  let c : ℂ := exp (-(1/4) * log D.Z)
  refine ⟨c • c • A, ?_, ?_⟩ <;>
    simp only [wrap,quarter_scale,Energy.quarter,map_smul,Matrix.mul_smul,Matrix.smul_mul,c]

end Gibbs.Production
