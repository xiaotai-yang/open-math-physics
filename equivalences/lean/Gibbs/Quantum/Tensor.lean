import Gibbs.Quantum.Gibbs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor products, marginal tests and relabelling
-/
noncomputable section
open Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_relabel (e : κ ≃ ι) (A : Op ι) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp (fun i => A i i)

namespace State
variable (ρ σ : State ι) (η ζ : State κ)

def relabel (e : κ ≃ ι) : State κ where
  U := ρ.U.submatrix e e
  unit := by
    constructor
    · change (ρ.U.submatrix e e)ᴴ * ρ.U.submatrix e e = 1
      rw [conjTranspose_submatrix, submatrix_mul_equiv, star_mul_U, submatrix_one_equiv]
    · change ρ.U.submatrix e e * (ρ.U.submatrix e e)ᴴ = 1
      rw [conjTranspose_submatrix, submatrix_mul_equiv, U_mul_star, submatrix_one_equiv]
  p i := ρ.p (e i)
  pos _ := ρ.pos _
  sum := (e.sum_comp ρ.p).trans ρ.sum

lemma relabel_eval (e : κ ≃ ι) (f : ℝ → ℝ) :
    (ρ.relabel e).eval f = (ρ.eval f).submatrix e e := by
  rw [eval, eval, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e,
    submatrix_diagonal_equiv, ← conjTranspose_submatrix]
  rfl

@[simp] lemma relabel_mat (e : κ ≃ ι) : (ρ.relabel e).mat = ρ.mat.submatrix e e :=
  ρ.relabel_eval e id

lemma relabel_mean (e : κ ≃ ι) (A : Op ι) :
    (ρ.relabel e).mean (A.submatrix e e) = ρ.mean A := by
  rw [mean, relabel_mat, submatrix_mul_equiv, trace_relabel, mean]

lemma relabel_entropy (e : κ ≃ ι) :
    (ρ.relabel e).entropy (σ.relabel e) = ρ.entropy σ := by
  rw [entropy, relabel_eval, relabel_eval]
  exact congrArg Complex.re (ρ.relabel_mean e (ρ.eval log - σ.eval log))

lemma relabel_cancel (e : κ ≃ ι) : (ρ.relabel e).relabel e.symm = ρ := by
  cases ρ
  simp [relabel, submatrix_submatrix]

def prod : State (ι × κ) where
  U := ρ.U ⊗ₖ η.U
  unit := by
    constructor
    · change (ρ.U ⊗ₖ η.U)ᴴ * (ρ.U ⊗ₖ η.U) = 1
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, star_mul_U, star_mul_U,
        one_kronecker_one]
    · change (ρ.U ⊗ₖ η.U) * (ρ.U ⊗ₖ η.U)ᴴ = 1
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, U_mul_star, U_mul_star,
        one_kronecker_one]
  p x := ρ.p x.1 * η.p x.2
  pos x := mul_nonneg (ρ.pos _) (η.pos _)
  sum := by simp [Fintype.sum_prod_type, ← mul_sum, sum]

lemma prod_faithful (h : ρ.Faithful) (k : η.Faithful) : (ρ.prod η).Faithful :=
  fun x => mul_pos (h x.1) (k x.2)

@[simp] lemma prod_mat : (ρ.prod η).mat = ρ.mat ⊗ₖ η.mat := by
  simp only [prod, mat, eval, id, conjTranspose_kronecker, mul_kronecker_mul,
    diagonal_kronecker_diagonal, Complex.ofReal_mul]

@[simp] lemma prod_mean (A : Op ι) (B : Op κ) :
    (ρ.prod η).mean (A ⊗ₖ B) = ρ.mean A * η.mean B := by
  rw [mean, prod_mat, ← mul_kronecker_mul, trace_kronecker, mean, mean]

/-- Equality of the memory marginal tested against its whole observable algebra. -/
def Marginal (ω : State (ι × κ)) (η : State κ) : Prop :=
  ∀ B : Op κ, ω.mean ((1 : Op ι) ⊗ₖ B) = η.mean B

lemma prod_marginal : (ρ.prod η).Marginal η := by
  intro B
  simp

end State
end Gibbs
