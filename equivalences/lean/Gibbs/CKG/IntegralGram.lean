import Gibbs.Quantum.State
import Gibbs.CKG.Filter
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gram matrices of real-valued functions

The same elementary identity treats the accepted and rejected parts of
the filter. All frequency lists are finite, with repetitions allowed.
-/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.CKG

def feature (b : ℝ → ℝ → ℝ) (ν μ u : ℝ) := b u ν * b u μ

structure GramFormula (c : ℝ → ℝ → ℝ) (b : ℝ → ℝ → ℝ) : Prop where
  finite : ∀ ν μ, Integrable (feature b ν μ)
  pair : ∀ ν μ, c ν μ = ∫ u, feature b ν μ u

def gram {ι : Type*} (c : ℝ → ℝ → ℝ) (ν : ι → ℝ) : Op ι :=
  Matrix.of fun i j => (c (ν i) (ν j) : ℂ)

variable {ι : Type*} [Fintype ι] {c b : ℝ → ℝ → ℝ}

lemma GramFormula.symm (h : GramFormula c b) (x y : ℝ) : c x y = c y x := by
  rw [h.pair, h.pair]
  exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)

lemma GramFormula.quadratic (h : GramFormula c b) (ν : ι → ℝ) (x : ι → ℂ) :
    star x ⬝ᵥ gram c ν *ᵥ x =
      ∫ u, star (∑ i, (b u (ν i) : ℂ) * x i) * ∑ i, (b u (ν i) : ℂ) * x i := by
  have e (u : ℝ) : star (∑ i, (b u (ν i) : ℂ) * x i) * ∑ i, (b u (ν i) : ℂ) * x i =
      ∑ ij : ι × ι, star (x ij.1) * (feature b (ν ij.1) (ν ij.2) u : ℂ) * x ij.2 := by
    rw [star_sum, Fintype.sum_prod_type, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [feature, Complex.ofReal_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hi (a : ι × ι) : Integrable (fun u =>
      star (x a.1) * (feature b (ν a.1) (ν a.2) u : ℂ) * x a.2) :=
    (((h.finite (ν a.1) (ν a.2)).ofReal (𝕜 := ℂ)).const_mul _).mul_const _
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => hi i), Fintype.sum_prod_type]
  simp only [dotProduct, mulVec, gram, of_apply, Pi.star_apply, Finset.mul_sum, h.pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  erw [integral_mul_const (x j) (fun u => star (x i) * (feature b (ν i) (ν j) u : ℂ)),
    integral_const_mul, integral_complex_ofReal, mul_assoc]

theorem GramFormula.psd (h : GramFormula c b) (ν : ι → ℝ) : (gram c ν).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    ext i j : 1
    rw [conjTranspose_apply]
    simp only [gram, of_apply, Complex.star_def, Complex.conj_ofReal, h.symm (ν j) (ν i)]
  intro x
  rw [h.quadratic]
  exact integral_nonneg (fun _ => star_mul_self_nonneg _)

end Gibbs.CKG
