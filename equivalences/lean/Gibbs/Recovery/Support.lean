import Gibbs.Recovery.Canonical

/-! # Moving a vector toward another marginal even if the two supports differ -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

variable (ρ σ : State μ)

def invRoot (ρ : State μ) := ρ.eval fun a => (Real.sqrt a)⁻¹

lemma invRoot_hermitian : (invRoot ρ).IsHermitian := by
  simp only [invRoot,State.eval,Matrix.IsHermitian,conjTranspose_mul,
    conjTranspose_conjTranspose,diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

lemma invRoot_mat : invRoot ρ * ρ.mat = ρ.eval Real.sqrt := by
  rw [invRoot,State.mat,State.eval,State.eval,State.eval]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ρ.Uᴴ ρ.U,State.star_mul_U,one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _),diagonal_mul_diagonal]
  congr 3
  funext i
  have e : (Real.sqrt (ρ.p i))⁻¹ * ρ.p i = Real.sqrt (ρ.p i) := by
    conv_lhs => rhs;rw [← Real.mul_self_sqrt (ρ.pos i)]
    by_cases h : Real.sqrt (ρ.p i) = 0
    · simp [h]
    · rw [inv_mul_cancel_left₀ h]
  rw [id_eq,← Complex.ofReal_mul,e]

lemma support_complement : (1 - ρ.eval Real.sqrt * invRoot ρ).PosSemidef := by
  rw [invRoot,State.eval,State.eval]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ρ.Uᴴ ρ.U,State.star_mul_U,one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _),diagonal_mul_diagonal]
  have k (D : Op μ) :
      1 - ρ.U * (D * ρ.Uᴴ) = ρ.U * (1-D) * ρ.Uᴴ := by
    rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,State.U_mul_star,Matrix.mul_assoc]
  rw [k]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [← diagonal_one,diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  simp only [Complex.ofReal_inv]
  by_cases h : (↑(Real.sqrt (ρ.p i)) : ℂ) = 0
  · simp [h]
  · simp [mul_inv_cancel₀ h]

def transferRoot := σ.eval Real.sqrt * invRoot ρ

lemma transfer_mat : transferRoot ρ σ * ρ.mat = σ.eval Real.sqrt * ρ.eval Real.sqrt := by
  rw [transferRoot,Matrix.mul_assoc,invRoot_mat]

lemma transfer_bound :
    (σ.mat - transferRoot ρ σ * ρ.mat * (transferRoot ρ σ)ᴴ).PosSemidef := by
  rw [transfer_mat,transferRoot,conjTranspose_mul,(invRoot_hermitian ρ).eq,
    σ.sqrt_hermitian.eq]
  have p := (support_complement ρ).mul_mul_conjTranspose_same (σ.eval Real.sqrt)
  rw [σ.sqrt_hermitian.eq,Matrix.mul_sub,mul_one,Matrix.sub_mul,σ.sqrt_square] at p
  simp only [Matrix.mul_assoc] at p ⊢
  exact p

end Gibbs.Recovery
