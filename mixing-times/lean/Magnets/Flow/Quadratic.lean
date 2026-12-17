import Magnets.Replica.Clusters
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Comparing consecutive Rayleigh differences

A change at a third site produces a quadratic nonnegative on the entire
real line. Its discriminant controls the coefficient of the mixed term,
including when the quadratic degenerates.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}

lemma cross_square (p : ∀ t : ℝ,
    0 ≤ (1+t*m)^2 * a + (1+t*m)*t*b + t^2*c) : b^2 ≤ 4*a*c := by
  have h := discrim_le_zero (a:=m^2*a+m*b+c) (b:=2*m*a+b) (c:=a)
    (fun t => (p t).trans_eq (by ring))
  unfold discrim at h
  linarith only [h]

lemma cross_size (v : 0 ≤ a) (i : 0 ≤ x) (j : 0 ≤ y) (p : ∀ t : ℝ,
    0 ≤ (1+t*m)^2 * a + (1+t*m)*t*b + t^2*(x*y)) :
    |b| ≤ 2*√a*√x*√y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow,sq_sqrt v,sq_sqrt i,sq_sqrt j]
  exact (cross_square p).trans_eq (by ring)

lemma cross_step (u : 0 < z) (v : 0 ≤ a) (i : 0 ≤ x) (j : 0 ≤ y)
    (l : |b| ≤ 2*√a*√x*√y)
    (p : z^2 * r = z^2 * a + z*t*b + t^2*(x*y)) :
    √r ≤ √a + (|t|/z)*√x*√y := by
  have k := mul_le_mul_of_nonneg_left l (show 0 ≤ z*|t| by positivity)
  have w := (le_abs_self (z*t*b))
  rw [abs_mul,abs_mul,abs_of_pos u] at w
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos u)
  rw [p,← mul_pow,mul_add z]
  rw [show z*(|t|/z*√x*√y) = |t| *√x*√y by field_simp]
  rw [add_sq,mul_pow,sq_sqrt v,mul_pow,mul_pow,sq_sqrt i,sq_sqrt j,sq_abs]
  linarith only [w,k]

end Magnets.Lee.Flow
