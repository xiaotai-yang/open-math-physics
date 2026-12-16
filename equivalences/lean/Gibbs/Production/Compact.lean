import Gibbs.Production.Power

/-! # Control of complex powers on every vertical strip -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma pw_norm (S : State μ) (z : ℂ) : ‖pw S z‖ = ‖pw S z.re‖ := by
  have k := pw_unit S (z := z - z.re) (by simp)
  rw [←CStarRing.norm_mul_mem_unitary (pw S z.re) k,←pw_add,add_sub_cancel]

lemma pw_bound (S : State μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 →
    ‖pw S z‖ ≤ C := by
  have c := ((pw_diff S).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨x,_,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (show (-1:ℝ) ≤ 1 by norm_num)) c.continuousOn
  refine ⟨_,norm_nonneg (pw S x),fun z i j => ?_⟩
  rw [pw_norm]
  exact h (show z.re ∈ Set.Icc (-1:ℝ) 1 from ⟨i,j⟩)

def X (B S : State μ) (z : ℂ) := pw B (-z/2) * pw S z * pw B (-z/2)

@[simp] lemma X_zero (B S : State μ) : X B S 0 = 1 := by simp [X]

lemma X_bound (B S : State μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
    ‖X B S z‖ ≤ C := by
  obtain ⟨b,e,k⟩ := pw_bound B
  obtain ⟨s,f,l⟩ := pw_bound S
  refine ⟨b*s*b,by positivity,fun z i j => ?_⟩
  have m : (-z/2).re = -z.re/2 := by simp
  have u := k (-z/2) (by rw [m]; linarith) (by rw [m]; linarith)
  have v := l z (by linarith) j
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul u v (norm_nonneg _) e)) u (norm_nonneg _) (by positivity))

end Gibbs.Production
