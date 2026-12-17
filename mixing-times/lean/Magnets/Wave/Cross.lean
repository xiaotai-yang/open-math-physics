import Magnets.Wave.Positive

/-! # Positivity of the mixed term in a shifted Gram form -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}


def window (f : ι → ℝ) := fun i j => kernel (f j-f i)

lemma expand_sum (K : ι → ι → ℝ) (w : ι → ℝ) (V : ι → Op μ) :
    gram K (fun i => ((1+w i:ℝ):ℂ) • V i) = gram K V +
    gram (fun i j => K i j*(w i+w j)) V + gram K (fun i => (w i:ℂ) • V i) := by
  rw [gram_scale,gram_scale]
  simp only [gram,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma contraction (f g : ι → ℝ) (V : ι → Op μ) (a : 0 ≤ x)
    (p : Positive (fun i j => window f i j * (g i + g j))) :
    let U := fun i => ((1+x*g i:ℝ):ℂ) • V i
    gram (window f) V ≤ gram (window f) U ∧
      gram (window f) (fun i => ((x*g i:ℝ):ℂ) • V i) ≤ gram (window f) U := by
  have q : gram (fun i j => window f i j * (x*g i+x*g j)) V =
      x * gram (fun i j => window f i j * (g i+g j)) V := by
    simp only [gram,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  dsimp only
  rw [expand_sum,q]
  have r := mul_nonneg a (p μ V)
  have w : Positive (window f) := positive_kernel f
  exact ⟨(le_add_of_nonneg_right r).trans (le_add_of_nonneg_right (w μ _)),
    le_add_of_nonneg_left (add_nonneg (w μ V) r)⟩

lemma cost_integral (f : ι → ℝ) (V : ι → Op μ) :
    let g := fun t => weight t * matHsNorm (∑ i, phase (f i) t • V i)^2
    Integrable g ∧ (∫ t, g t) = gram (window f) V := by
  simpa only [gram_one,oscillate,one_mul,window] using
    weighted_gram (fun _ _ => 1) V f

end Magnets.Wave
