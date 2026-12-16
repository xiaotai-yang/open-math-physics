import Gibbs.Endpoint.Fraction

/-! # The normalized analytic form has a double zero at the disk center -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

lemma ratio_bound (d : Differentiable ℂ f) (s : ∀ z, f (1-z) = f z)
    (a : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 ≤ (f z).re)
    (j : 0 < (f (1/2)).re) (w : ℂ) (h : w ∈ Metric.ball (0:ℂ) 1) :
    ‖ratio (f (1/2)) (f (strip w))‖ ≤ ‖w‖^2 := by
  let p := f (1/2)
  let g := fun z => f (strip z)
  have r (z : ℂ) (k : z ∈ Metric.ball (0:ℂ) 1) : 0 ≤ (g z).re :=
    a _ (range_strip k).1 (range_strip k).2
  have b := Metric.mem_ball_self (x := (0:ℂ)) zero_lt_one
  have e : HasDerivAt g 0 0 := by
    have u : HasDerivAt f 0 (strip 0) := by rw [strip_zero]; exact midpoint d s
    simpa only [zero_mul] using u.comp 0 (analytic_strip b).hasDerivAt
  refine quadratic (f := fun z => ratio p (g z)) ?_ ?_ ?_
    (fun z k => ratio_le j (r _ k)) h
  · intro z k
    have y : DifferentiableAt ℂ g z := (d _).comp z (analytic_strip k)
    exact ((y.sub_const p).div (y.add_const (conj p)) (denominator j (r _ k))).differentiableWithinAt
  · simp [g,p,ratio,strip_zero]
  · simpa only [zero_mul,mul_zero,sub_zero,zero_div] using
      (e.sub_const p).div (e.add_const (conj p)) (denominator j (r _ b))

end Gibbs.Endpoint
