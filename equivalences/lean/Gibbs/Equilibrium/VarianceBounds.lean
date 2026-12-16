import Gibbs.Equilibrium.Variance

/-! # Testing the sum of squares in a second state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

lemma variance_formula (ρ : State μ) (X : α → Op μ) (L : Op μ) :
    avg ρ (variance X L) = ∑ i, avg ρ ((X i-L)*(X i-L)) :=
  avg_sum _ _

lemma variance_lower (σ : State μ) (h : ∀ i, (X i).IsHermitian) (j : M.IsHermitian)
    (u : ∃ i, X i = L) : avg σ ((L-M)*(L-M)) ≤ avg σ (variance X M) := by
  obtain ⟨i,rfl⟩ := u
  rw [variance_formula]
  exact single_le_sum (f := fun i => avg σ ((X i-M)*(X i-M)))
    (fun i _ => sq_pos σ ((h i).sub j)) (mem_univ i)

lemma variance_upper (ρ : State μ) (c : Centered X M) (j : M.IsHermitian)
    (l : L.IsHermitian) (q : ∑ i, avg ρ ((X i-L)*(X i-L)) ≤ t^2) :
    avg ρ (variance X M) ≤ t^2 := by
  rw [←variance_formula,c.split,avg_add,avg_sum] at q
  exact le_trans (le_add_of_nonneg_right (sum_nonneg
    (fun _ _ => sq_pos ρ (j.sub l)))) q

omit [DecidableEq μ] in
lemma variance_herm (h : ∀ i, (X i).IsHermitian) (j : M.IsHermitian) :
    (variance X M).IsHermitian := by
  rw [IsHermitian,variance,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by rw [conjTranspose_mul,((h i).sub j).eq]

omit [Fintype μ] [DecidableEq μ] in
lemma average_herm (h : ∀ i, (X i).IsHermitian) :
    ((Fintype.card α : ℂ)⁻¹ • ∑ i, X i).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,conjTranspose_sum,
    show star (Fintype.card α : ℂ)⁻¹ = (Fintype.card α : ℂ)⁻¹ by simp]
  exact congrArg _ (sum_congr rfl fun i _ => (h i).eq)

end Equilibrium
end Gibbs
