import Gibbs.Cross.Residual

/-! # Time-independent error and its integrable envelope -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}
variable {ω : Op (Bits S × Bits S) →L[ℂ] ℂ}

lemma defect_nonneg (d R : ℕ) (j : 0 ≤ J) (p : 0 < K) (e : 0 ≤ ε)
    (s : ℕ) (Z : Region d) (t : ℝ) : 0 ≤ defect d R J K ε s Z t := by
  have a := base_pos
  have b := leak_nonneg d R J p s
  unfold defect
  positivity

lemma defect_le (d R : ℕ) (J K : ℝ) (e : 0 ≤ ε) (s : ℕ) (Z : Region d) (t : ℝ) :
    defect d R J K ε s Z t ≤ defect d R J K ε s Z 0 * exp |t| := by
  rw [defect,defect,abs_zero,exp_zero,mul_one,mul_assoc (2 * _),add_mul,mul_assoc J]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (le_mul_of_one_le_right (mul_nonneg e base_pos.le)
      (one_le_exp (abs_nonneg _))) _) (by positivity)

def charge (Λ Z : Region d) (R n s : ℕ) (J K ε : ℝ) :=
  2 * exp (2 * size Λ Z (n^4)) * defect d R J K ε s Z 0

lemma charge_nonneg (Λ Z : Region d) (R n s : ℕ) (j : 0 ≤ J) (p : 0 < K) (e : 0 ≤ ε) :
    0 ≤ charge Λ Z R n s J K ε :=
  mul_nonneg (by positivity) (defect_nonneg d R j p e _ _ _)

end Gibbs.Cross
