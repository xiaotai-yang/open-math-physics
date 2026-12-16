import Gibbs.Shift.Bound

/-! # No interchange of improper integrals is needed -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma compare {f : ℝ → ℝ} (g : 0 < d) (h : ContinuousOn f (Set.Icc 0 1))
    (p : ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ≤ b * speed d t) :
    (∫ z in (0:ℝ)..1, f z) ≤ b * (2 / √d) := by
  let F := fun t => b * roof d t - ∫ z in (0:ℝ)..t, f z
  have v : ContinuousOn (fun t => ∫ z in (0:ℝ)..t, f z) (Set.Icc 0 1) := by
    rw [←Set.uIcc_of_le zero_le_one] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval' h.intervalIntegrable
      (Set.left_mem_uIcc)
  have m : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => b*speed d t-f t)
      (convex_Icc _ _) ((continuousOn_const.mul (roof_cont g)).sub v)
    · rw [interior_Icc]
      exact fun t k => (((roof_deriv g k).const_mul b).sub (partial_deriv h k)).hasDerivWithinAt
    rw [interior_Icc]
    exact fun t k => sub_nonneg.mpr (p t k)
  have k := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [F,roof,denom,sub_nonneg] using k

theorem integrated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (g : 0 < d) (h : ContinuousOn f (Set.Icc 0 1))
    (p : ∀ t ∈ Set.Ioo (0:ℝ) 1, gap t * (mix d t * ‖f t‖) ≤ b) :
    ‖∫ z in (0:ℝ)..1, f z‖ ≤ b * (2 / √d) := by
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (compare g h.norm (fun t v => estimate g v (p t v) (norm_nonneg _)))

end Gibbs.Shift
