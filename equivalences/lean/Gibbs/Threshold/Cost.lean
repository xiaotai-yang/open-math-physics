import Gibbs.Threshold.Remainder

/-! # The remainder is controlled uniformly in matrix dimension -/
noncomputable section
open Polynomial Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Threshold
open Rotation Detector CkgGap
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y P : Op μ} {D : Energy μ}
  {ρ : State μ} {f g' : μ → ℝ}

lemma Cost.constant (c : ℝ) : Cost (Polynomial.C c) (|c|+1) := by
  refine ⟨by positivity,?_,?_,?_⟩
  · intro ι _ _ _ A _
    rw [Threshold.constant,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact le_add_of_nonneg_right zero_le_one
  · intro ι _ _ _ A B _
    rw [Threshold.constant,brack_apply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,sub_self,norm_zero]
    positivity
  intro ι _ _ _ A B _
  rw [zero_rem,norm_zero]
  positivity

lemma Cost.add (h : Cost p M) (g : Cost q L) : Cost (p+q) (M+L) := by
  refine ⟨add_pos h.pos g.pos,?_,?_,?_⟩
  · intro ι _ _ _ A j
    rw [sum_act]
    exact (norm_add_le _ _).trans (add_le_add (h.size _ j) (g.size _ j))
  · intro ι _ _ _ A B j
    rw [sum_act,add_brack,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.first _ _ j) (g.first _ _ j))
  intro ι _ _ _ A B j
  rw [add_rem,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.second _ _ j) (g.second _ _ j))

lemma times (P : Op μ) (z : ‖P‖ ≤ L) (u : ‖A‖ ≤ 1) : ‖P*A‖ ≤ L :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans z)

lemma Cost.next (h : Cost p M) : Cost (p*X) (M+M) := by
  refine ⟨add_pos h.pos h.pos,?_,?_,?_⟩
  · intro ι _ _ _ A j
    rw [step]
    exact (times _ (h.size _ j) j).trans (le_add_of_nonneg_right h.pos.le)
  · intro ι _ _ _ A B j
    rw [step,mul_brack,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (times _ (h.first _ _ j) j) ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.size _ j) (norm_nonneg _))
  intro ι _ _ _ A B j
  rw [mul_rem,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (times _ (h.second _ _ j) j) (h.first _ _ j))

theorem cost (p : ℝ[X]) : ∃ M, Cost p M := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨_,Cost.constant c⟩
  | add p q u v =>
    obtain ⟨_,h⟩ := u
    obtain ⟨_,g⟩ := v
    exact ⟨_,h.add g⟩
  | monomial n a u =>
    obtain ⟨_,h⟩ := u
    rw [pow_succ,←mul_assoc]
    exact ⟨_,h.next⟩

end Gibbs.Threshold
