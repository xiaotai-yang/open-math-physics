import Gibbs.Regularization.Dilation

/-! # Compression of the two columns and the identity for the copied subsystem -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}

def branch (V : Op μ) :=
  (LinearMap.mulRight ℂ Vᴴ).comp (LinearMap.mulLeft ℂ V)

def compress (Y : Op μ) (τ ρ : State μ) (ε : ℝ) :=
  branch (arm ρ (major ε Y)) + branch (arm ρ (minor ε τ))

lemma compress_apply (Y : Op μ) (τ ρ : State μ) (ε : ℝ) (A : Op μ) :
    compress Y τ ρ ε A = arm ρ (major ε Y)*A*(arm ρ (major ε Y))ᴴ +
      arm ρ (minor ε τ)*A*(arm ρ (minor ε τ))ᴴ := rfl

lemma compress_star (Y : Op μ) (τ ρ : State μ) (ε : ℝ) (A : Op μ) :
    (compress Y τ ρ ε A)ᴴ = compress Y τ ρ ε Aᴴ := by
  simp only [compress_apply,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma Mix.sandwich (m : Mix Y τ ρ ε) (U : Op μ) :
    ρ.eval sqrt * compress Y τ ρ ε U * ρ.eval sqrt =
      ((1-ε:ℝ):ℂ) • (Y*U*Yᴴ) + (ε:ℂ) • (τ.eval sqrt * U * τ.eval sqrt) := by
  rw [compress_apply,Matrix.mul_add,Matrix.add_mul]
  have b (A : Op μ) : ρ.eval sqrt * (arm ρ A*U*(arm ρ A)ᴴ)*ρ.eval sqrt = A*U*Aᴴ := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,unpack m.full,Matrix.mul_assoc _ _ (ρ.eval sqrt),
      repack m.full]
  rw [b,b,major,minor,scalar_both (sub_nonneg.mpr m.small),scalar_both m.pos.le,
    τ.sqrt_hermitian.eq]

variable [Nonempty μ]

lemma column_norm (h : A*Aᴴ+B*Bᴴ = 1) : ‖A‖ ≤ 1 := by
  have p : ‖A‖^2 ≤ 1 := by
    apply Ordered.norm_sq zero_le_one
    rw [Complex.ofReal_one,one_smul,←h,add_sub_cancel_left]
    exact posSemidef_self_mul_conjTranspose B
  exact le_of_sq_le_sq (by simpa only [one_pow] using p) zero_le_one

lemma Mix.left_bound (m : Mix Y τ ρ ε) : ‖arm ρ (major ε Y)‖ ≤ 1 := column_norm m.frame

lemma Mix.right_bound (m : Mix Y τ ρ ε) : ‖arm ρ (minor ε τ)‖ ≤ 1 :=
  column_norm ((add_comm _ _).trans m.frame)

omit [Nonempty μ] in
lemma branch_bound (h : ‖A‖ ≤ 1) (B : Op μ) : ‖A*B*Aᴴ‖ ≤ ‖B‖ := by
  have e : ‖Aᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).le.trans h
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) e).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)))

lemma Mix.bounded (m : Mix Y τ ρ ε) (B : Op μ) : ‖compress Y τ ρ ε B‖ ≤ 2*‖B‖ := by
  rw [compress_apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (branch_bound m.left_bound B)
    (branch_bound m.right_bound B))

end Regularization
end Gibbs
