import Gibbs.Rows.Packet

/-! # The first Gaussian average takes a square root of the frequency profile -/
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
def freqVector (v : ℝ) := (bare v u:ℂ) • flat (packet a R t v)

omit [DecidableEq μ] in
lemma freqVector_eq (v : ℝ) : freqVector a R t u v =
    ∑ i, (((bare v u * bare v (a i):ℝ):ℂ) * phase (a i) t) • flat (R i) := by
  change (bare v u:ℂ) • asVector (packet a R t v) = _
  unfold packet
  rw [map_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul,mul_assoc,←smul_smul (bare v u:ℂ)]
  rfl

omit [DecidableEq μ] in
lemma freqVector_finite : Integrable (freqVector a R t u) := by
  have e : freqVector a R t u = fun v =>
      ∑ i, (((bare v u * bare v (a i):ℝ):ℂ) * phase (a i) t) • flat (R i) :=
    funext (freqVector_eq _ _ _ _)
  rw [e]
  exact integrable_finset_sum _ fun i _ =>
    (((bare_integrable u (a i)).ofReal (𝕜 := ℂ)).mul_const _).smul_const _

omit [DecidableEq μ] in
lemma freqVector_integral : (∫ v, freqVector a R t u v) = flat (middle a R t u) := by
  simp_rw [freqVector_eq]
  have c (i : ι) := (((bare_integrable u (a i)).ofReal (𝕜 := ℂ)).mul_const
    (phase (a i) t)).smul_const (flat (R i))
  erw [integral_finset_sum _ (fun i _ => c i)]
  change _ = asVector (middle a R t u)
  rw [middle,map_sum]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_smul_const,integral_mul_const,integral_ofReal,bare_overlap]
  rfl

end Rows
end Gibbs
