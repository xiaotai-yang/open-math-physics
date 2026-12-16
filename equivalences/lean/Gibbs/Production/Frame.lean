import Gibbs.Production.Power

/-! # Evaluation at one and one half -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma pw_real (S : State μ) (x : ℝ) :
    pw S x = S.eval (fun t => exp (x * log t)) := by
  let u : (Op μ)ˣ := ⟨S.U, S.Uᴴ, S.U_mul_star, S.star_mul_U⟩
  rw [pw,State.eval, ←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
  change NormedSpace.exp ((↑u : Op μ) * diagonal
    ((x:ℂ) • (fun i => (log (S.p i):ℂ))) * ↑u⁻¹) = _
  rw [Matrix.exp_units_conj,Matrix.exp_diagonal,State.eval]
  congr 3
  funext i
  simp [Pi.coe_exp,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  rfl

lemma pw_one (h : S.Faithful) : pw S 1 = S.mat := by
  rw [←Complex.ofReal_one,pw_real,State.mat,State.eval,State.eval]
  congr 3
  funext i
  rw [one_mul,exp_log (h i)]
  rfl

lemma pw_half (h : S.Faithful) : pw S (1/2) = S.eval sqrt := by
  rw [show (1/2:ℂ) = ↑(1/2:ℝ) by norm_num,pw_real,State.eval,State.eval]
  congr 3
  funext i
  rw [sqrt_eq_rpow,Real.rpow_def_of_pos (h i),mul_comm]

end Gibbs.Production
