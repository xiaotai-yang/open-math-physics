import Gibbs.Shift.Theorem
import Gibbs.Multiplier.Estimate

/-! # A joint eigenbasis in the amplitude space -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

omit [Fintype μ] [DecidableEq μ] in
lemma swap (A : Op μ) : Aᵀᴴ = Aᴴᵀ := by rw [transpose_conjTranspose,conjTranspose_transpose]

def joint (L : Energy μ) (R : Energy κ) : Energy (μ × κ) where
  U := (L.Uᴴ ⊗ₖ R.Uᵀ)ᴴ
  unit := by
    apply Unitary.star_mem
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,conjTranspose_kronecker,←mul_kronecker_mul,
      conjTranspose_conjTranspose,swap,←transpose_mul,Energy.star_mul_U,Energy.star_mul_U,
      transpose_one,one_kronecker_one]
  E x := L.E x.1 + R.E x.2

lemma tensor (L : Energy μ) (R : Energy κ) (A : Op μ) (B : Op κ) :
    (joint L R).toBasis (A ⊗ₖ Bᵀ) = L.toBasis A ⊗ₖ (R.toBasis B)ᵀ := by
  simp only [Energy.toBasis,joint,conjTranspose_conjTranspose,conjTranspose_kronecker,
    ←mul_kronecker_mul,swap,←transpose_mul,Matrix.mul_assoc]

lemma spectrum (L : Energy μ) (R : Energy κ) :
    (joint L R).mat = LogBound.sum L.mat R.mat := by
  apply (joint L R).toBasis_injective
  rw [Energy.toBasis_mat,LogBound.sum,left_test,right_test,Energy.toBasis_add,
    ←transpose_one (n := κ) (α := ℂ),tensor,tensor,Energy.toBasis_one,Energy.toBasis_mat,
    Energy.toBasis_mat,Energy.toBasis_one,transpose_one,diagonal_transpose]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases m : i=k <;> by_cases n : j=l <;> simp [joint,m,n]

end Gibbs.Twins
