import Gibbs.Recovery.Contraction

/-! # Least squares for a Hermitian observable on a subsystem -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

lemma lyapunov {σ : State κ} (s : σ.Faithful) {B : Op κ} (b : B.IsHermitian) :
    ∃ Y : Op κ, Y.IsHermitian ∧ σ.mat * Y + Y * σ.mat = B+B := by
  let D := σ.spectrumLog
  let r := fun i => (σ.p i : ℂ)
  let M := D.toBasis B
  let K := Matrix.of fun i j => (M i j + M i j) / (r i + r j)
  have k : K.IsHermitian := by
    ext i j : 1
    have m : star (M j i) = M i j := congrArg (fun A : Op κ => A i j)
      (D.toBasis_hermitian b).eq
    simp only [K,conjTranspose_apply,of_apply,star_div₀,star_add,m]
    simp [r,add_comm]
  refine ⟨D.fromBasis K,?_,?_⟩
  · apply D.toBasis_injective
    rw [Energy.toBasis_star,Energy.to_from,k.eq]
  · have e : D.toBasis σ.mat = diagonal r := D.to_from _
    apply D.toBasis_injective
    rw [Energy.toBasis_add,Energy.toBasis_add, Energy.toBasis_mul,Energy.toBasis_mul,
      Energy.to_from,e]
    ext i j : 1
    have z : r i + r j ≠ 0 := by
      rw [show r i + r j = ↑(σ.p i + σ.p j) by simp [r]]
      exact Complex.ofReal_ne_zero.mpr (add_pos (s i) (s j)).ne'
    rw [Matrix.add_apply,Matrix.add_apply,diagonal_mul,mul_diagonal,
      mul_comm (K i j),← add_mul]
    exact mul_div_cancel₀ _ z

end Contraction
end Gibbs
