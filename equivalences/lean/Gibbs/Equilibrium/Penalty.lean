import Gibbs.Equilibrium.VarianceBounds

/-! # The exterior correction controls the entropy in both directions -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

def penalize (M V : Op μ) (t : ℝ) := M - (((1/(2*t):ℝ):ℂ) • V)

lemma penalty_mean (ρ : State μ) (L M V : Op μ) (t : ℝ) :
    avg ρ (L - penalize M V t) = avg ρ (L-M) + 1/(2*t) * avg ρ V := by
  rw [penalize,sub_sub_eq_add_sub,add_sub_right_comm,avg_add,avg_smul]

lemma lower_scalar {x y v : ℝ} (ht : 0 < t) (hy : y ≤ v)
    (h : 0 ≤ y+t*x+t*x+t*t) : -(t/2) ≤ x+1/(2*t)*v := by
  rw [div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

lemma upper_scalar {x y v : ℝ} (ht : 0 < t) (hy : y ≤ v) (hv : v ≤ t^2)
    (h : 0 ≤ y+(-t)*x+(-t)*x+(-t)*(-t)) : x+1/(2*t)*v ≤ 3*t/2 := by
  rw [div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

theorem penalty (ht : 0 < t) (h : ∀ i, (X i).IsHermitian)
    (l : L.IsHermitian) (j : M.IsHermitian)
    (c : Centered X M) (u : ∃ i, X i = L)
    (q : ∑ i, avg ρ ((X i-L)*(X i-L)) ≤ t^2) (σ : State μ) :
    avg ρ (L - penalize M (variance X M) t) -
    avg σ (L - penalize M (variance X M) t) ≤ 2*t := by
  have a := upper_scalar ht (variance_lower ρ h j u) (variance_upper ρ c j l q)
    (quadratic ρ (l.sub j) (-t))
  have b := lower_scalar ht (variance_lower σ h j u) (quadratic σ (l.sub j) t)
  rw [penalty_mean,penalty_mean]
  linarith only [a,b]

end Equilibrium
end Gibbs
