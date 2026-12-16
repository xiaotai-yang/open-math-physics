import Gibbs.Loewner.Tangent

/-! # Two compact integral formulas for the divided logarithm -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


def mix (x t : ℝ) := (1-t)+t*x
def slope (x y : ℝ) := if x=y then x⁻¹ else (log x-log y)/(x-y)

lemma mix_pos (p : 0 < x) (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < mix x t := by
  rcases h.2.eq_or_lt with e|e
  · simpa [mix,e] using p
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg h.1 p.le)

lemma mix_deriv (x t : ℝ) : HasDerivAt (mix x) (x-1) t := by
  rw [sub_eq_neg_add]
  simpa only [one_mul] using
    (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const x))

lemma diagonal (p : 0 < x) (h : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun v => v / mix x v) ((mix x t)⁻¹ * (mix x t)⁻¹) t := by
  have u := mix_pos p h
  convert (hasDerivAt_id' t).div (mix_deriv x t) u.ne' using 1
  field_simp
  unfold mix
  ring

lemma different (p : 0 < x) (q : 0 < y) (n : x ≠ y) (h : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun v => (log (mix x v)-log (mix y v))/(x-y))
      ((mix x t)⁻¹ * (mix y t)⁻¹) t := by
  have u := mix_pos p h
  have v := mix_pos q h
  convert (((mix_deriv x t).log u.ne').sub ((mix_deriv y t).log v.ne')).div_const (x-y)
    using 1
  have := sub_ne_zero.mpr n
  field_simp
  unfold mix
  ring

end Gibbs.Loewner
