import Gibbs.Ordered.Wave

/-! # Only the modified path must be differentiated -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

lemma phase_deriv (u t : ℝ) :
    HasDerivAt (phase u) (phase u t * ((u:ℂ)*Complex.I)) t := by
  have a := ((((hasDerivAt_id' t).ofReal_comp.const_mul (u:ℂ)).mul_const Complex.I).cexp)
  simpa only [Complex.ofReal_one,mul_one] using a

def velocity (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (t : ℝ) :=
  Complex.I • (wave x y (filterModes smooth x y (combine right x y a b)) t -
    wave x y (filterModes smooth x y (combine left x y a b)) t)

lemma wave_deriv (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (t : ℝ) :
    HasDerivAt (wave x y (combine modified x y a b)) (velocity x y a b t) t := by
  unfold velocity wave
  rw [←cart_sub,←cart_mul]
  apply cart_deriv
  intro i
  rw [← sum_sub_distrib,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  convert (phase_deriv (x i + y j) t).mul_const (combine modified x y a b j i) using 1
  simp only [filterModes,combine]
  rw [mul_assoc, mul_right_comm (↑(x i + y j) : ℂ) Complex.I,scalar_diff]
  ring

end Ordered
end Gibbs
