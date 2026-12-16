import Gibbs.Ordered.Pair
import Gibbs.Equilibrium.Correction

/-! # Euclidean coordinates for the Hilbert–Schmidt norm -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

def flat (A : Matrix ι κ ℂ) : E (ι × κ) := cart fun i => A i.1 i.2

lemma flat_norm (A : Matrix ι κ ℂ) : ‖flat A‖ = matHsNorm A := by
  rw [flat,EuclideanSpace.norm_eq,matHsNorm,matHsNormSq_eq_sum,Fintype.sum_prod_type]
  rfl

lemma hs_add (A B : Matrix ι κ ℂ) :
    matHsNorm (A+B) ≤ matHsNorm A + matHsNorm B := by
  rw [←flat_norm,←flat_norm,←flat_norm]
  exact norm_add_le (flat A) (flat B)

lemma hs_sub (A B : Matrix ι κ ℂ) :
    matHsNorm (A-B) ≤ matHsNorm A + matHsNorm B := by
  rw [←flat_norm,←flat_norm,←flat_norm]
  exact norm_sub_le (flat A) (flat B)

lemma hs_rev (A B : Matrix ι κ ℂ) : matHsNorm (A-B) = matHsNorm (B-A) := by
  rw [←flat_norm,←flat_norm]
  exact norm_sub_rev (flat A) (flat B)

lemma hs_tri (A B C : Matrix ι κ ℂ) :
    matHsNorm (A-C) ≤ matHsNorm (A-B) + matHsNorm (B-C) := by
  rw [←flat_norm,←flat_norm,←flat_norm]
  exact norm_sub_le_norm_sub_add_norm_sub (flat A) (flat B) (flat C)

lemma hs_smul (z : ℂ) (A : Matrix ι κ ℂ) : matHsNorm (z • A) = ‖z‖ * matHsNorm A := by
  rw [←flat_norm,←flat_norm]
  exact norm_smul z (flat A)

lemma basis_norm (X : Energy μ) (A : Op μ) : matHsNorm (X.toBasis A) = matHsNorm A := by
  rw [Energy.toBasis,matHsNorm_mul_unitary_right X.unit,
    matHsNorm_mul_unitary_left (show X.Uᴴ ∈ unitary _ from Unitary.star_mem X.unit)]

def coeff (X : Energy μ) (A : Op μ) (i : μ × μ) := X.toBasis A i.1 i.2

lemma coeff_norm (X : Energy μ) (A : Op μ) : ‖cart (coeff X A)‖ = matHsNorm A :=
  (flat_norm _).trans (basis_norm X A)

lemma coeff_dist (X : Energy μ) (A B : Op μ) :
    ‖cart (coeff X A) - cart (coeff X B)‖ = matHsNorm (A-B) := by
  rw [←coeff_norm X (A-B)]
  congr 1
  ext i
  change X.toBasis A i.1 i.2 - X.toBasis B i.1 i.2 = X.toBasis (A-B) i.1 i.2
  rw [Energy.toBasis_sub]
  rfl

end Ordered
end Gibbs
