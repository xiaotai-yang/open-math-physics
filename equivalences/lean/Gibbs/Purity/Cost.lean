import Gibbs.Purity.Compression

/-! # Failure on the reference costs just the original trace error -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {x : Ket μ} {σ τ : State ι} {δ : ℝ}
  {P : Op ι} {T : Matrix ι μ ℂ}

omit [DecidableEq ι] in
lemma vec_norm (A : Op ι) : matHsNorm (Alignment.vec A) = matHsNorm A := by
  rw [matHsNorm,matHsNormSq,matInner,vec_inner]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vec_difference (A B : Op ι) :
    Alignment.vec (A-B) = Alignment.vec A - Alignment.vec B := rfl

lemma projection_loss (h : Projection P) (a : Renders x ρ)
    (b : unitVec (T*x)) :
    (ρ.mean (1-accepts P T)).re = matHsNorm ((1-P)*(T*x)) ^ 2 := by
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,h.other.herm.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc (T*x)ᴴ,h.other.sq,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,show trace ((T*x)ᴴ*(T*x)) = 1 from b,
    mean_difference,State.mean_one,a.mean,accepts,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma projection_close {P : Op ι} {x y : Ket ι} (h : Projection P) (a : (1-P)*y = 0) :
    matHsNorm ((1-P)*x) ≤ matHsNorm (x-y) := by
  have t := matHsNorm_mul_le_opNorm_mul_hsNorm (1-P) (x-y)
  rw [Matrix.mul_sub,a,sub_zero] at t
  exact t.trans (mul_le_of_le_one_left (matHsNorm_nonneg _) h.other.bound)

lemma reference_cost [Nonempty ι] [Nonempty κ] (f : Op (ι × κ) →⋆ₐ[ℂ] Op μ)
    (a : Renders x ρ) (σ : State ι) (τ : State κ)
    (k : Within (ρ.onAlgebra f) (σ.prod τ) δ) :
    (ρ.mean (1-accepts (success σ κ) (normalized f x ρ)ᴴ)).re ≤ δ := by
  have z : unitVec ((normalized f x ρ)ᴴ*x) := by rw [normalized_pull f a];exact vec_unit _
  rw [projection_loss (is_projection σ) a z,normalized_pull f a]
  have e := projection_close (x := Alignment.vec ((ρ.onAlgebra f).eval Real.sqrt))
    (is_projection σ) (exact_pass σ τ)
  rw [← vec_difference,vec_norm] at e
  exact (pow_le_pow_left₀ (matHsNorm_nonneg _) (e.trans k.root) 2).trans_eq
    (Real.sq_sqrt k.nonneg)

end Purity
end Gibbs
