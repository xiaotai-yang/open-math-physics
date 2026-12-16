import Gibbs.Equilibrium.Penalty

/-! # Turning the penalty estimate into a Gibbs state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

def residual (D : Energy μ) (ρ : State μ) := ρ.eval log + D.mat

lemma log_real (ρ : State μ) : (ρ.eval log).IsHermitian := by
  simp only [State.eval,Matrix.IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

lemma residual_real (D : Energy μ) (ρ : State μ) : (residual D ρ).IsHermitian :=
  (log_real ρ).add D.hermitian

variable [Nonempty μ]

lemma compare_entropy (D K : Energy μ) (ρ : State μ) {T : Op μ}
    (h : K.mat = D.mat - T) :
    ρ.entropy K.gibbs + K.gibbs.entropy ρ =
      avg ρ (residual D ρ-T) - avg K.gibbs (residual D ρ-T) := by
  unfold residual avg
  simp only [State.entropy, Energy.log_matrix, h, State.mean_add, State.mean_neg, State.mean_diff,
    State.mean_smul,State.mean_one,mul_one,Complex.sub_re,Complex.add_re,Complex.neg_re]
  ring

theorem exterior_energy (D : Energy μ) (p : ρ.Faithful) (ht : 0 < t)
    (h : ∀ i, (X i).IsHermitian) (j : M.IsHermitian) (c : Centered X M)
    (u : ∃ i, X i = residual D ρ)
    (q : ∑ i, avg ρ ((X i-residual D ρ)*(X i-residual D ρ)) ≤ t^2) :
    ∃ K : Energy μ, K.mat = D.mat - penalize M (variance X M) t ∧
      ρ.entropy K.gibbs + K.gibbs.entropy ρ ≤ 2*t ∧ Within ρ K.gibbs (2*sqrt t) := by
  have x := j.sub (herm_real (1/(2*t)) (variance_herm h j))
  let K := Energy.ofHermitian _ (D.hermitian.sub x)
  have m : K.mat = D.mat - penalize M (variance X M) t := Energy.ofHermitian_mat _ _
  have a := penalty ht h (residual_real D ρ) j c u q K.gibbs
  rw [←compare_entropy D K ρ m] at a
  refine ⟨K,m,a,?_⟩
  rw [Within,←State.tests_iff]
  intro A
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt ht.le]
  have g := K.gibbs.entropy_nonneg ρ p
  exact (ρ.pinsker_sharp _ K.faithful A).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Equilibrium
end Gibbs
