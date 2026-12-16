import Gibbs.Shift.Residual

/-! # A bounded scalar primitive for the two endpoints -/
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

def denom (d t : ℝ) := √(1-t)+√d*√t
def roof (d t : ℝ) := 2*√t/denom d t
def speed (d t : ℝ) := 1 / (√t*√(1-t)*denom d t^2)

lemma denom_pos (g : 0 < d) (p : t ∈ Set.Icc (0:ℝ) 1) : 0 < denom d t := by
  unfold denom
  rcases p.1.eq_or_lt with a | a
  · simp [←a]
  positivity

lemma roof_cont (g : 0 < d) : ContinuousOn (roof d) (Set.Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (show ContinuousOn (denom d) _ by unfold denom;fun_prop)
    fun _ h => (denom_pos g h).ne'

lemma simplify (a₀ : 0 < a) (b₀ : 0 < b) (e : a^2+b^2 = 1) (c : ℝ) :
    (2 * (1/(2*a)) * (b+c*a) - 2*a*((-1)/(2*b)+c*(1/(2*a)))) = 1/(a*b) := by
  field_simp
  linarith only [e]

lemma roof_deriv (g : 0 < d) (p : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (roof d) (speed d t) t := by
  have h := p.1
  have k := sub_pos.mpr p.2
  have u := (hasDerivAt_id' t).sqrt h.ne'
  have v := ((hasDerivAt_id' t).const_sub 1).sqrt k.ne'
  have m := (u.const_mul 2).fun_div (v.add (u.const_mul (√d)))
    (denom_pos g (Set.Ioo_subset_Icc_self p)).ne'
  change HasDerivAt (roof d)
    ((2*(1/(2*√t))*denom d t - 2*√t*((-1)/(2*√(1-t))+√d*(1/(2*√t))))/denom d t^2) t at m
  have e : √t^2+√(1-t)^2 = 1 := by rw [sq_sqrt h.le,sq_sqrt k.le];ring
  unfold denom at m
  rw [simplify (sqrt_pos.mpr h) (sqrt_pos.mpr k) e, div_div] at m
  exact m

end Gibbs.Shift
