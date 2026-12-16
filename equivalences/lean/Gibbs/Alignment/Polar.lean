import Gibbs.Alignment.Normalized

/-!
# Maximizing a trace functional on a commutant

For invertible data the polar unitary belongs to the commutant.
Compactness then removes the invertibility condition.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

def Fixed (f : Op ι →⋆ₐ[ℂ] Op μ) (U : Op μ) := ∀ X, Commute U (f X)

variable {f : Op ι →⋆ₐ[ℂ] Op μ} {A B W : Op μ}

lemma Fixed.adjoint (h : Fixed f A) : Fixed f Aᴴ := by
  intro X
  apply Commute.star_left
  rw [← map_star]
  exact h _

lemma Fixed.mul (h : Fixed f A) (k : Fixed f B) : Fixed f (A*B) :=
  fun X => (h X).mul_left (k X)

lemma Fixed.shift (h : Fixed f A) (z : ℂ) :
    Fixed f (A - algebraMap ℂ (Op μ) z) := by
  intro X
  rw [Algebra.algebraMap_eq_smul_one]
  exact (h X).sub_left ((Commute.one_left _).smul_left _)

section
local instance : CStarAlgebra (Op μ) where

lemma Fixed.absolute (h : Fixed f A) : Fixed f (matAbs A) := by
  have e : matAbs A = CFC.sqrt (Aᴴ*A) :=
    ((CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self A).nonneg
      (matAbs_posSemidef A).nonneg).mpr (matAbs_sq A)).symm
  rw [e]
  intro X
  erw [CFC.sqrt_eq_cfc (a := Aᴴ*A)]
  exact ((h.adjoint.mul h) X).cfc_nnreal _

end

lemma Fixed.polar (h : Fixed f A) (p : IsUnit A) (k : ‖W‖ ≤ 1) :
    ∃ U ∈ Matrix.unitaryGroup μ ℂ, Fixed f U ∧ (trace (W*A)).re ≤ (trace (U*A)).re := by
  obtain ⟨V,u,l,r⟩ := exists_polar_decomp A
  have t : IsUnit (matAbs A) := isUnit_of_mul_isUnit_right (l ▸ p : IsUnit (V * matAbs A))
  have c : Fixed f V := by
    intro X
    apply t.mul_right_cancel
    rw [Matrix.mul_assoc,← (h.absolute X).eq,← Matrix.mul_assoc,← l,
      Matrix.mul_assoc,← l]
    exact (h X).eq
  refine ⟨Vᴴ,unitaryGroup_conjTranspose u,c.adjoint,?_⟩
  rw [← r,← trNorm_eq_trace_matAbs,Complex.ofReal_re]
  exact (Complex.re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm W A).trans
    (mul_le_of_le_one_left (trNorm_nonneg _) k))

end Alignment
end Gibbs
