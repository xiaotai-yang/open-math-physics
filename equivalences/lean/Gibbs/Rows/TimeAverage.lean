import Gibbs.Rows.FrequencyAverage

/-! # The second Gaussian average restores the original frequency profile -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ)

def timeVector (s : ℝ) := ((CKG.density s:ℂ) * phase (-u) s) • flat (middle a R (t+s) u)

omit [DecidableEq μ] in
lemma timeVector_eq (s : ℝ) : timeVector a R t u s =
    ∑ i, ((CKG.density s:ℂ) * phase (a i-u) s) •
      (((overlap u (a i):ℂ) * phase (a i) t) • flat (R i)) := by
  change _ • asVector (middle a R (t+s) u) = _
  rw [middle,map_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ • ((_ * phase (a i) (t+s)) • flat (R i)) = _
  rw [smul_smul,smul_smul]
  congr 1
  rw [mul_assoc,mul_left_comm (phase (-u) _),phase_product]
  ring

omit [DecidableEq μ] in
lemma timeVector_finite : Integrable (timeVector a R t u) := by
  rw [show timeVector a R t u = _ from funext (timeVector_eq a R t u)]
  exact integrable_finset_sum _ fun i _ => (phase_integrable (a i-u)).smul_const _

omit [DecidableEq μ] in
lemma reproducing : (base:ℂ) • (∫ s, timeVector a R t u s) = flat (packet a R t u) := by
  simp_rw [timeVector_eq]
  have h (i : ι) := (phase_integrable (a i-u)).smul_const
    (((overlap u (a i):ℂ)*phase (a i) t) • flat (R i))
  erw [integral_finset_sum _ (fun i _ => h i)]
  change _ = asVector (packet a R t u)
  rw [packet,map_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_smul_const,gaussian_identity]
  rw [smul_smul,smul_smul,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,mul_assoc base,
    overlap_square]
  rfl

end Rows
end Gibbs
