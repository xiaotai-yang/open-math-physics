import Gibbs.Rows.Transform

/-! # Expansion of the squared residual before integrating -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def vector (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :=
  ∑ i, ((amplitude u (a i):ℂ) * phase (a i) t) • R i

def pairing (A B : Op μ) := trace (Aᴴ*B)

omit [DecidableEq μ] in
lemma square_sum (z : ι → ℂ) (R : ι → Op μ) :
    matHsNorm (∑ i, z i • R i)^2 =
      (∑ i, ∑ j, (star (z i) * z j) * pairing (R i) (R j)).re := by
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_sum,Finset.sum_mul,trace_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc,pairing]

lemma factor (u t ν ω : ℝ) :
    star ((amplitude u ν:ℂ)*phase ν t) * ((amplitude u ω:ℂ)*phase ω t) =
      (integrand ν ω u:ℂ) * phase (ω-ν) t := by
  rw [star_mul',phase_star,show star (amplitude u ν:ℂ) = (amplitude u ν:ℂ)
    from Complex.conj_ofReal _,integrand,Complex.ofReal_mul,sub_eq_add_neg,
    Ordered.phase_plus]
  ring

lemma real_part (b : ℝ) (z : ℂ) : ((b:ℂ)*z).re = b*z.re := by simp

omit [DecidableEq μ] in
lemma square (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :
    matHsNorm (vector a R t u)^2 =
      ∑ i, ∑ j, integrand (a i) (a j) u *
        (phase (a j-a i) t * pairing (R i) (R j)).re := by
  rw [vector,square_sum]
  simp only [factor,Complex.re_sum,mul_assoc,real_part]

omit [DecidableEq μ] in
lemma square_finite (a : ι → ℝ) (R : ι → Op μ) (t : ℝ) :
    Integrable (fun u => matHsNorm (vector a R t u)^2) := by
  simp_rw [square]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (integrand_integrable (a i) (a j)).mul_const _

end Rows
end Gibbs
