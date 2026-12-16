import Gibbs.Padding.Balancing

/-! # Self-adjoint real fields and uniform local bounds -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
lemma real_matrix (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) (i : ↥(ends k)) :
    (matrix r (Fields.common A t) i).IsHermitian := by
  rw [IsHermitian,matrix,diagonal_conjTranspose]
  congr 1
  funext s
  by_cases h : i ∈ A <;> simp [Fields.common,h,apply_ite (starRingEnd ℂ)]

lemma real_balanced (r : Bits (ends k)) (A : Finset ↥(ends k)) (t : ℝ) :
    HermitianOn Λ (balanced r (Fields.common A t)) :=
  (Assembly.hermitian _ _ (real_matrix r A t) _).add
    (Assembly.hermitian _ _ (fun i =>
      (embed_hermitian _ (real_matrix r A t i)).neg) _)

lemma uniform (A : Finset ↥(ends k)) (l : 0 ≤ t) (u : t ≤ K) :
    ∀ i, ‖Fields.common A t i‖ ≤ K := by
  intro i
  unfold Fields.common
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg l];exact u
  rw [norm_zero];exact l.trans u

end Gibbs.Padding
