import Gibbs.Fourier.Parseval

/-!
# Pairs with complex coefficients

A shift in the Gaussian variable is a frequency displacement. Evolution
by a common time adds the corresponding relative phase.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG.Modes
variable {ι κ : Type*} [Fintype ι]

def form (k : ℝ → ℝ → ℂ) (X Y : Modes ι) (A : Op ι) : Op ι :=
  ∑ i, ∑ j, k (X.ν i) (Y.ν j) • ((X.part i)ᴴ * A * Y.part j)

lemma pair_form (k : ℝ → ℝ → ℝ) (X Y : Modes ι) (A : Op ι) :
    pair k X Y A = form (fun ν μ => (k ν μ : ℂ)) X Y A := rfl

lemma shifted_form (k : ℝ → ℝ → ℝ) (X Y : Modes ι) (a b t : ℝ) (A : Op ι) :
    pair k (X.shifted a t) (Y.shifted b t) A =
      form (fun ν μ => (k (ν+a) (μ+b) : ℂ) * phase (μ-ν) t) X Y A := by
  unfold pair form
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [shifted, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, phase_sub]

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma form_embed (k : ℝ → ℝ → ℂ) (X Y : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) :
    form k (X.embed f) (Y.embed f) (f A) = f (form k X Y A) := by
  simp only [form, embed, map_sum, map_smul, map_mul, embed_star]
  rfl

lemma shifted_embed (X : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) (a t : ℝ) :
    (X.embed f).shifted a t = (X.shifted a t).embed f := by
  simp only [embed, shifted, map_smul]

end Gibbs.CKG.Modes
