import Gibbs.Radical.Clock

/-! # An elementary primitive valid at both endpoints -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def angle (x y s : ℝ) :=
  arctan ((x*s-y*(1-s))/(x*s+y*(1-s))) + π/4

lemma angle_zero (x : ℝ) (h : 0 < y) : angle x y 0 = 0 := by
  rw [angle]
  simp only [mul_zero,sub_zero,mul_one,zero_add,zero_sub,neg_div,div_self h.ne',
    arctan_neg,arctan_one,neg_add_cancel]

lemma angle_one (y : ℝ) (h : 0 < x) : angle x y 1 = π/2 := by
  rw [angle]
  simp only [mul_one,sub_self,mul_zero,sub_zero,add_zero,div_self h.ne',arctan_one]
  ring

lemma den_line (u : 0 < x) (v : 0 < y) (h : s ∈ Set.Icc (0:ℝ) 1) :
    0 < x*s+y*(1-s) := by
  rcases h.1.eq_or_lt with l|l
  · simpa [←l] using v
  · exact add_pos_of_pos_of_nonneg (mul_pos u l) (mul_nonneg v.le (sub_nonneg.mpr h.2))

private lemma angle_value (h : 0 < x*s+y*(1-s)) :
    1/(1+((x*s-y*(1-s))/(x*s+y*(1-s)))^2)*
       (((x+y)*(x*s+y*(1-s))-(x*s-y*(1-s))*(x-y))/(x*s+y*(1-s))^2) =
    x*y/(s^2*x^2+(1-s)^2*y^2) := by
  have l : 0 < s^2*x^2+(1-s)^2*y^2 := by
    nlinarith [sq_pos_of_pos h,sq_nonneg (x*s-y*(1-s))]
  rw [div_pow,one_add_div (b := (x*s+y*(1-s))^2) (by positivity),
    show (x*s+y*(1-s))^2+(x*s-y*(1-s))^2 = 2*(s^2*x^2+(1-s)^2*y^2) by ring,
    show (x+y)*(x*s+y*(1-s))-(x*s-y*(1-s))*(x-y) = 2*x*y by ring]
  rw [one_div,inv_div,div_mul_div_comm,mul_comm ((x*s+y*(1-s))^2),
    mul_div_mul_right _ _ (pow_ne_zero _ h.ne')]
  field_simp

lemma angle_slope (u : 0 < x) (v : 0 < y) (h : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (angle x y) (x*y/(s^2*x^2+(1-s)^2*y^2)) s := by
  have dx := (hasDerivAt_id' s).const_mul x
  have dy := ((hasDerivAt_id' s).const_sub 1).const_mul y
  have z := den_line u v h
  apply ((((dx.sub dy).div (dx.add dy) z.ne').arctan).add_const (π/4)).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,mul_one,mul_neg,sub_neg_eq_add,←sub_eq_add_neg]
  exact angle_value z

end Gibbs.Radical
