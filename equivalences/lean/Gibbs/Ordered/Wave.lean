import Gibbs.Ordered.Scalar

/-! # Placing the two time evolutions in their prescribed order -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

def combine (f : ℝ → ℂ → ℂ → ℂ) (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ)
    (j : κ) (i : ι) := f (x i + y j) (a j i) (b j i)

def wave (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) :=
  cart fun i => ∑ j, phase (x i + y j) t * a j i

omit [Fintype ι] in
lemma wave_at (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) :
    wave x y a t = cart (fun i => phase (x i) t * signal y a t i) := by
  apply congrArg cart
  funext i
  rw [signal,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [phase_plus,mul_assoc]

lemma wave_norm (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) :
    ‖wave x y a t‖ = ‖cart (signal y a t)‖ := by
  rw [wave_at]
  exact cart_eq fun i => by rw [norm_mul,phase_norm,one_mul]

omit [Fintype ι] in
lemma wave_zero (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) :
    wave x y a 0 = cart (fun i => ∑ j, a j i) := by simp [wave,phase]

lemma wave_modified (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (t : ℝ) :
    wave x y a t - wave x y (combine modified x y a b) t =
    wave x y (filterModes fermi x y (combine left x y a b)) t := by
  rw [wave,wave,wave,←cart_sub]
  apply congrArg cart
  funext i
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [combine,modified,filterModes];ring

lemma wave_pair (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (t : ℝ) :
    wave x y a t - wave x y b t =
    wave x y (filterModes fermi x y (combine left x y a b)) t +
    wave x y (filterModes fermi x y (combine right x y a b)) t := by
  rw [wave,wave,wave,wave,←cart_sub,←cart_add]
  apply congrArg cart
  funext i
  rw [←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    rw [←mul_sub,scalar_sum (x i + y j),mul_add];rfl

end Ordered
end Gibbs
