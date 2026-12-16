import Gibbs.Loewner.Formula

/-! # The inverse of a convex combination has the same scalar integral -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


def affine (x y t : ℝ) := (1-t)*x+t*y

lemma affine_pos (p : 0 < x) (q : 0 < y) (h : t ∈ Set.Icc (0:ℝ) 1) :
    0 < affine x y t := by
  rcases h.2.eq_or_lt with e|e
  · simpa [affine,e] using q
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) p) (mul_nonneg h.1 q.le)

lemma slope_deriv (p : 0 < x) (q : 0 < y) (n : x ≠ y) (h : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun v => log (affine x y v)/(y-x)) (affine x y t)⁻¹ t := by
  have f : HasDerivAt (affine x y) (y-x) t := by
    rw [sub_eq_neg_add]
    simpa only [neg_one_mul,one_mul] using
      ((((hasDerivAt_id' t).const_sub 1).mul_const x).add ((hasDerivAt_id' t).mul_const y))
  convert (f.log (affine_pos p q h).ne').div_const (y-x) using 1
  rw [div_right_comm,div_self (sub_ne_zero.mpr n.symm),one_div]

lemma inverse_affine (p : 0 < x) (q : 0 < y) :
    (∫ t in (0:ℝ)..1, (affine x y t)⁻¹) = slope x y := by
  by_cases h : x=y
  · subst y
    simp [show affine x x = fun _ => x by funext; unfold affine; ring,slope]
  have c : ContinuousOn (fun t => (affine x y t)⁻¹) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (show ContinuousOn (affine x y) (Set.Icc (0:ℝ) 1) by unfold affine; fun_prop).inv₀
      (fun _ g => (affine_pos p q g).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v g => slope_deriv p q h (by simpa using g)) c.intervalIntegrable,
    symmetric,slope,if_neg (Ne.symm h),←sub_div]
  simp [affine]

end Gibbs.Loewner
