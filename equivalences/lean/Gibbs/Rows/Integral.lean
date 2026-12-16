import Gibbs.Rows.Gram

/-! # The continuous Gram form for an arbitrary array of residuals -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def kernel (ν ω : ℝ) := coeff ν ω * sechWeight (ω-ν)

def innerCost (a : ι → ℝ) (R : ι → Op μ) (t : ℝ) :=
  ∫ u, matHsNorm (vector a R t u)^2

def cost (a : ι → ℝ) (R : ι → Op μ) := ∫ t, density t * innerCost a R t

def term (ν ω t : ℝ) (w : ℂ) :=
  coeff ν ω * (((density t:ℂ)*phase (ω-ν) t) * w).re

lemma term_int (ν ω : ℝ) (w : ℂ) : Integrable (fun t => term ν ω t w) :=
  (((density_int (ω-ν)).mul_const w).re).const_mul _

lemma term_eval (ν ω : ℝ) (w : ℂ) :
    (∫ t, term ν ω t w) = kernel ν ω * w.re := by
  have h := integral_re ((density_int (ω-ν)).mul_const w)
  change (∫ t, (((density t:ℂ)*phase (ω-ν) t) * w).re) = (∫ t,
    ((density t:ℂ)*phase (ω-ν) t) * w).re at h
  simp only [term]
  rw [integral_const_mul,h]
  erw [integral_mul_const w (fun t => (density t:ℂ)*phase (ω-ν) t), transform]
  rw [real_part,kernel,mul_assoc]

variable (a : ι → ℝ) (R : ι → Op μ)
omit [DecidableEq μ] in
theorem inner_eval (t : ℝ) :
    density t * innerCost a R t =
      ∑ i, ∑ j, term (a i) (a j) t (pairing (R i) (R j)) := by
  have h (i j : ι) := (integrand_integrable (a i) (a j)).mul_const
    (phase (a j-a i) t * pairing (R i) (R j)).re
  unfold innerCost
  simp_rw [square]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j),
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j),Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,term,mul_assoc (density t:ℂ),real_part,coeff,mul_left_comm]

omit [DecidableEq μ] in
lemma cost_finite : Integrable (fun t => density t * innerCost a R t) := by
  simp_rw [inner_eval]
  exact integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ => term_int _ _ _

omit [DecidableEq μ] in
lemma cost_eval : cost a R =
    ∑ i, ∑ j, kernel (a i) (a j) * (pairing (R i) (R j)).re := by
  unfold cost
  simp_rw [inner_eval]
  have h (i j : ι) := term_int (a i) (a j) (pairing (R i) (R j))
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => h i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h i j)]
  exact sum_congr rfl fun _ _ => term_eval _ _ _

end Rows
end Gibbs
