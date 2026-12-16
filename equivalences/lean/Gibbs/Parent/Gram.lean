import Gibbs.Parent.Transpose

/-! # Matrix-valued Gaussian integration of a finite list of modes -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable (a : ι → ℝ) (R : ι → Op μ)

def block (t u : ℝ) := (vector a R t u)ᴴ * vector a R t u
def bulk (t : ℝ) := ∫ u, block a R t u
def matrix := ∫ t, (Rows.density t:ℂ) • bulk a R t

omit [DecidableEq μ] in
lemma block_eq (t u : ℝ) : block a R t u =
    ∑ i, ∑ j, (integrand (a i) (a j) u:ℂ) •
      (phase (a j-a i) t • ((R i)ᴴ * R j)) := by
  rw [block,vector,conjTranspose_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,factor,smul_smul]

lemma block_int (t : ℝ) : Integrable (block a R t) := by
  rw [show block a R t = _ from funext (block_eq a R t)]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    ((integrand_integrable (a i) (a j)).ofReal (𝕜 := ℂ)).smul_const _

lemma bulk_eq (t : ℝ) :
    bulk a R t = ∑ i, ∑ j, (coeff (a i) (a j):ℂ) •
      (phase (a j-a i) t • ((R i)ᴴ * R j)) := by
  have p (i j : ι) := ((integrand_integrable (a i) (a j)).ofReal (𝕜 := ℂ)).smul_const
    (phase (a j-a i) t • ((R i)ᴴ * R j))
  unfold bulk
  simp_rw [block_eq]
  erw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => p i j)]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_finset_sum _ (fun j _ => p i j)]
  refine sum_congr rfl fun j _ => ?_
  erw [integral_smul_const,integral_ofReal]
  rfl

end Parent
end Gibbs
