import Gibbs.Endpoint.Bound

/-! # The exact sine lower bound inside the strip -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

theorem harnack (d : Differentiable ℂ f) (s : ∀ z, f (1-z) = f z)
    (a : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 ≤ (f z).re)
    (h : 0 < x) (k : x < 1) :
    sin (π*x) * (f (1/2)).re ≤ (f x).re := by
  have b : 0 ≤ (f x).re := a _ (by simpa using h.le) (by simpa using k.le)
  have z := sine h k
  by_cases p : 0 < (f (1/2)).re
  · have m := disk_in h k
    have g := ratio_bound d s a p _ m
    rw [inverse h k] at g
    have v : ‖disk x‖ < 1 := by simpa using m
    have l := ratio_lower p b (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) v.le) g
    rw [norm_disk,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+sin (π*x))] at l
    linarith only [l]
  exact (mul_nonpos_of_nonneg_of_nonpos z.le (le_of_not_gt p)).trans b

end Gibbs.Endpoint
