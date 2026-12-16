import Gibbs.Alignment.Orbit

/-!
# A normalized orbit recovers the square root of the marginal

It is a contraction, including for a singular marginal. The Gram
operator is the identity on one copy times a support projection.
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
variable {x : Ket μ} {ρ : State μ} (f : Op ι →⋆ₐ[ℂ] Op μ)

lemma algebra_mat (ρ : State μ) : compress f ρ.mat = (ρ.onAlgebra f).mat := by
  apply trace_identifies
  intro A
  rw [compress_trace]
  exact (ρ.onAlgebra_mean f A).symm

def normalized (f : Op ι →⋆ₐ[ℂ] Op μ) (x : Ket μ) (ρ : State μ) :=
  orbit f (f (invRoot (ρ.onAlgebra f)) * x)

lemma normalized_pull (a : Renders x ρ) :
    (normalized f x ρ)ᴴ * x = vec ((ρ.onAlgebra f).eval Real.sqrt) := by
  rw [normalized,orbit_pull,conjTranspose_mul,← embed_star,(invRoot_hermitian _).eq,
    ← Matrix.mul_assoc,show x*xᴴ = ρ.mat from a,compress_right,algebra_mat]
  have h := congrArg Matrix.conjTranspose (invRoot_mat (ρ.onAlgebra f))
  rw [conjTranspose_mul,(invRoot_hermitian _).eq,(ρ.onAlgebra f).psd.isHermitian.eq,
    (ρ.onAlgebra f).sqrt_hermitian.eq] at h
  rw [h]

lemma normalized_gram (a : Renders x ρ) :
    (normalized f x ρ)ᴴ * normalized f x ρ =
      (1 : Op ι) ⊗ₖ ((ρ.onAlgebra f).eval Real.sqrt * invRoot (ρ.onAlgebra f))ᵀ := by
  rw [normalized,orbit_gram,conjTranspose_mul,← embed_star,(invRoot_hermitian _).eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc (f _) x xᴴ,show x*xᴴ = ρ.mat from a,
    compress_right,compress_left,algebra_mat,invRoot_mat]

lemma normalized_norm (a : Renders x ρ) : ‖normalized f x ρ‖ ≤ 1 := by
  letI := (ρ.onAlgebra f).has_index
  have t := (PosSemidef.one (n := ι) (R := ℂ)).kronecker
    (support_complement (ρ.onAlgebra f)).transpose
  rw [transpose_sub,transpose_one,← right_test,map_sub,map_one,right_test,
    ← normalized_gram f a] at t
  have k := psd_norm_mono (posSemidef_conjTranspose_mul_self _) t
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at k
  nlinarith

lemma normalized_intertwines (x : Ket μ) (ρ : State μ) (A : Op ι) :
    f A * normalized f x ρ = normalized f x ρ * leftOp ι ι A :=
  orbit_intertwines _ _ _

lemma normalized_adjoint (x : Ket μ) (ρ : State μ) (A : Op ι) :
    (normalized f x ρ)ᴴ * f A = leftOp ι ι A * (normalized f x ρ)ᴴ := by
  have t := congrArg Matrix.conjTranspose (normalized_intertwines f x ρ Aᴴ)
  rwa [conjTranspose_mul,conjTranspose_mul,← embed_star,← embed_star,
    conjTranspose_conjTranspose] at t

end Alignment
end Gibbs
