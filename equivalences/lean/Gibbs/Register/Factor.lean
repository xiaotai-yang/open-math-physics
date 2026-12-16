import Gibbs.Register.Rotate

/-! # A pure marginal factors from every commuting algebra -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {σ : State ι} {P : Op μ} {f : Op ι →⋆ₐ[ℂ] Op μ}

lemma insert_projection (h : Projection P) (e : ρ.mean P = 1) (A : Op μ) :
    ρ.mean (P*A*P) = ρ.mean A := by
  have v : (1-P) * ρ.eval Real.sqrt = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,ρ.sqrt_hermitian.eq,h.other.herm.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (1-P) (1-P),h.other.sq,trace_mul_comm,← Matrix.mul_assoc,
      ρ.sqrt_square,← State.mean,State.mean_diff,State.mean_one,e,sub_self]
  rw [Matrix.sub_mul,one_mul,sub_eq_zero] at v
  have b : ρ.eval Real.sqrt * P = ρ.eval Real.sqrt := by
    simpa only [conjTranspose_mul,ρ.sqrt_hermitian.eq,h.herm.eq] using
      congrArg conjTranspose v.symm
  rw [State.mean,State.mean,← ρ.sqrt_square,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.eval Real.sqrt) (ρ.eval Real.sqrt) P,b,trace_mul_comm _ P,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← v]

lemma pure_factor (p : Alignment.Pure σ) (a : Within (ρ.onAlgebra f) σ 0)
    {A : Op μ} (k : Fixed f A) (B : Op ι) :
    ρ.mean (A*f B) = ρ.mean A * σ.mean B := by
  have r : Projection (f σ.mat) :=
    ⟨embed_hermitian _ σ.psd.isHermitian,by rw [← map_mul,p.idempotent]⟩
  have u := same_tests a σ.mat
  have m : σ.mean σ.mat = 1 := by rw [State.mean,p.idempotent,σ.trace_mat]
  rw [State.onAlgebra_mean,m] at u
  have v := insert_projection r u A
  rw [← (k _).eq,Matrix.mul_assoc,r.sq] at v
  rw [← insert_projection r u (A*f B),← Matrix.mul_assoc,← (k _).eq,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (f _),← map_mul,← map_mul,
    p.collapse,map_smul,Matrix.mul_smul,State.mean_smul,v,mul_comm]

end Register
end Gibbs
