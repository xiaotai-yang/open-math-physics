import Gibbs.CKG.Output

/-!
# Bounding observables by expectations
For our locality estimates a factor two suffices. This proof of a uniform
bound for unital positive maps uses only the spectral theorem for Hermitians.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Energy.eigenstate (D : Energy ι) (i : ι) : State ι where
  U := D.U
  unit := D.unit
  p j := if j = i then 1 else 0
  pos j := by split <;> simp
  sum := by simp

lemma Energy.mean_eigenstate (D : Energy ι) (i : ι) :
    (D.eigenstate i).mean D.mat = (D.E i : ℂ) := by
  rw [State.mean_diag]
  simp only [eigenstate, mat]
  simp only [Matrix.mul_assoc, star_mul_U, mul_one]
  simp only [← Matrix.mul_assoc, star_mul_U, one_mul, diagonal_apply_eq]
  rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma norm_of_hermitian_tests {A : Op ι} (ha : A.IsHermitian) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ ρ : State ι, ‖ρ.mean A‖ ≤ C) : ‖A‖ ≤ C := by
  let D := Energy.ofHermitian A ha
  have e : D.mat = A := Energy.ofHermitian_mat _ _
  rw [← e, Energy.mat, CStarRing.norm_mul_mem_unitary _
    (show D.Uᴴ ∈ unitary (Op ι) from Unitary.star_mem D.unit),
    CStarRing.norm_mem_unitary_mul _ D.unit, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro i
  exact (by rw [← D.mean_eigenstate, e]; exact h _)

lemma norm_of_tests {A : Op ι} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ ρ : State ι, ‖ρ.mean A‖ ≤ C) : ‖A‖ ≤ 2*C := by
  have e (ρ : State ι) : ‖ρ.mean Aᴴ‖ ≤ C := by rw [ρ.mean_star, norm_star]; exact h ρ
  have p : ‖A + Aᴴ‖ ≤ C+C := by
    apply norm_of_hermitian_tests (by simp [IsHermitian, add_comm]) (add_nonneg hc hc)
    intro ρ
    rw [State.mean_add]
    exact (norm_add_le _ _).trans (add_le_add (h ρ) (e ρ))
  have q : ‖Complex.I • (A - Aᴴ)‖ ≤ C+C := by
    apply norm_of_hermitian_tests _ (add_nonneg hc hc)
    · intro ρ
      rw [State.mean_smul, State.mean_diff, norm_mul, Complex.norm_I, one_mul]
      exact norm_sub_le_of_le (h ρ) (e ρ)
    · rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul,
        ← smul_neg, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  rw [norm_smul, Complex.norm_I, one_mul] at q
  have k := (norm_add_le _ _).trans (add_le_add p q)
  rw [show A + Aᴴ + (A - Aᴴ) = A + A by abel, ← two_smul ℂ A, norm_smul] at k
  norm_num at k
  linarith

lemma positive_bound {T : Generator ι} (p : Positive T) (hu : T 1 = 1) (A : Op ι) :
    ‖T A‖ ≤ 2*‖A‖ := by
  apply norm_of_tests (norm_nonneg A)
  intro ρ
  obtain ⟨σ,e⟩ := positive_unital_output p hu ρ
  exact (e A) ▸ σ.mean_bound A

lemma CKG.flow_bound {κ : Type*} [Fintype κ] (D : Energy ι) (P : κ → Op ι)
    {t : ℝ} (ht : 0 ≤ t) (A : Op ι) : ‖flow (CKG.generator D P) t A‖ ≤ 2*‖A‖ :=
  positive_bound (CKG.positive D P ht) (flow_unital _ (CKG.unital D P) _) _

end Gibbs
