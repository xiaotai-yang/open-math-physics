import Gibbs.Radical.Angle

/-! # Integrating a single optimizer coefficient without an improper integral -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def coeff (p q s : ℝ) := (2/π)*(√p/√q) * angle (√p) (√q) s

lemma coeff_zero (p : ℝ) (v : 0 < q) : coeff p q 0 = 0 := by
  rw [coeff,angle_zero _ (sqrt_pos.mpr v),mul_zero]

lemma coeff_one (h : 0 < p) (q : ℝ) : coeff p q 1 = √p/√q := by
  rw [coeff,angle_one _ (sqrt_pos.mpr h)]
  field_simp [Real.pi_ne_zero]

lemma linear_den (p q s : ℝ) :
    State.denom p q (time s) = (s^2*p+(1-s)^2*q)/den s := by
  have u := den_pos s
  unfold State.denom time
  field_simp
  unfold den
  ring

lemma coeff_slope (u : 0 < p) (v : 0 < q) (h : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (coeff p q) (weight s * (p/State.denom p q (time s))) s := by
  apply ((angle_slope (sqrt_pos.mpr u) (sqrt_pos.mpr v) h).const_mul
    ((2/π)*(√p/√q))).congr_deriv
  rw [weight,linear_den,Real.sq_sqrt u.le,Real.sq_sqrt v.le,div_div_eq_mul_div,
    mul_div_assoc',←mul_assoc, mul_right_comm (2/π) (√p/√q)]
  have d := den_pos s
  have b := sqrt_pos.mpr v
  field_simp
  rw [Real.sq_sqrt u.le]

end Gibbs.Radical

