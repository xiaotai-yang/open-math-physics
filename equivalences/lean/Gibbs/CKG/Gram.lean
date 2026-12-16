import Gibbs.CKG.IntegralGram

/-!
# The filter kernel is positive on every finite list of Bohr frequencies

An integral of squared moduli yields a finite Gram matrix, hence an exact
finite Kraus representation, with no frequency discretization.
-/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.CKG
variable {ι : Type*} [Fintype ι]

def kernel (ν : ι → ℝ) : Op ι := gram coeff ν

theorem accepted_gram : GramFormula coeff amplitude :=
  ⟨integrand_integrable, fun _ _ => rfl⟩

theorem kernel_psd (ν : ι → ℝ) : (kernel ν).PosSemidef := accepted_gram.psd ν

lemma psd_factor {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (h : A.PosSemidef) :
    ∃ R, A = Rᴴ * R := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

theorem kernel_factor (ν : ι → ℝ) : ∃ R : Op ι, kernel ν = Rᴴ * R :=
  psd_factor (kernel_psd ν)

end Gibbs.CKG
