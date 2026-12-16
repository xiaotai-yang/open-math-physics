import Gibbs.Endpoint.Inverse

/-! # Symmetry at the midpoint supplies the second power in Schwarz's lemma -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

lemma midpoint (d : Differentiable ℂ f) (s : ∀ z, f (1-z) = f z) :
    HasDerivAt f 0 (1/2) := by
  have k := (d (1/2)).hasDerivAt
  have m : HasDerivAt (fun z => 1-z) (-1:ℂ) (1/2) :=
    (hasDerivAt_id' (1/2:ℂ)).const_sub 1
  have b : HasDerivAt f (deriv f (1/2)) ((fun z => 1-z) (1/2)) := by
    simpa only [show (1:ℂ)-1/2 = 1/2 by norm_num] using k
  have v : HasDerivAt f (deriv f (1/2)* -1) (1/2) := by
    simpa only [Function.comp_def,s] using b.comp _ m
  have e := k.unique v
  rw [mul_neg_one] at e
  rw [show deriv f (1/2) = 0 by linear_combination e / 2] at k
  exact k

lemma quadratic (d : DifferentiableOn ℂ f (Metric.ball 0 1)) (e : f 0 = 0)
    (k : HasDerivAt f 0 0) (b : ∀ z ∈ Metric.ball (0:ℂ) 1, ‖f z‖ ≤ 1)
    (m : w ∈ Metric.ball (0:ℂ) 1) : ‖f w‖ ≤ ‖w‖^2 := by
  have u : MapsTo f (Metric.ball 0 1) (closedBall (f 0) 1) := by
    intro z hz
    simpa only [mem_closedBall,e,dist_zero_right] using b z hz
  have t : (f · - f 0) =o[𝓝 0] (fun z : ℂ => ‖z-0‖^1) := by
    simpa only [smul_zero,sub_zero,pow_one] using (hasDerivAt_iff_isLittleO.mp k).norm_right
  simpa only [e,dist_zero_right,div_one,one_mul] using
    Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO d u t m

end Gibbs.Endpoint
