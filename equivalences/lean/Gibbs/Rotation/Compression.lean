import Gibbs.Rotation.Expectation

/-! # Compression against a pure complementary register -/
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
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

variable {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}
  {τ : State κ} {X : Op ι}

lemma corner_bound [Nonempty μ] (j : Together f g) (p : Alignment.Pure τ) (X : Op ι) :
    ‖X‖ ≤ ‖f X * g τ.mat‖ := by
  have t : (f X * g τ.mat)ᴴ * (f X * g τ.mat) = f (Xᴴ*X)*g τ.mat := by
    rw [conjTranspose_mul,← embed_star,τ.psd.isHermitian.eq,← embed_star,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (f Xᴴ),← map_mul,
      ← (j _ _).eq,Matrix.mul_assoc,← map_mul,p.idempotent]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq,sq,← l2_opNorm_conjTranspose_mul_self,← l2_opNorm_conjTranspose_mul_self,t]
  apply norm_of_hermitian_tests (posSemidef_conjTranspose_mul_self _).isHermitian (norm_nonneg _)
  intro σ
  obtain ⟨ρ,h⟩ := extension j.joint (σ.prod τ)
  have a := h ((Xᴴ*X) ⊗ₖ τ.mat)
  rw [j.test,State.prod_mean,hit p,mul_one] at a
  rw [← a]
  exact ρ.mean_bound _

lemma corner [Nonempty μ] (j : Together f g) (w : μ ≃ ι × κ)
    (p : Alignment.Pure τ) (A : Op μ) :
    ∃ X : Op ι, ‖X‖ ≤ ‖A‖ ∧ g τ.mat * A * g τ.mat = f X * g τ.mat := by
  suffices h : ∃ X, g τ.mat * A * g τ.mat = f X * g τ.mat by
    obtain ⟨X,k⟩ := h
    have b := ((proj p).embed g).bound
    refine ⟨X,(corner_bound j p X).trans ?_,k⟩
    rw [← k]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) b).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) b)
  obtain ⟨Y,rfl⟩ := onto j.joint w A
  induction Y using tensor_induction with
  | zero => exact ⟨0,by simp⟩
  | add A B i k =>
    obtain ⟨X,x⟩ := i
    obtain ⟨Y,y⟩ := k
    exact ⟨X+Y,by rw [map_add,Matrix.mul_add,Matrix.add_mul,x,y,map_add,Matrix.add_mul]⟩
  | tensor X Y =>
    refine ⟨τ.mean Y • X,?_⟩
    rw [j.test,← Matrix.mul_assoc,← (j _ _).eq,Matrix.mul_assoc,Matrix.mul_assoc,
      ← map_mul,← map_mul,← Matrix.mul_assoc τ.mat,p.collapse,map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul]

end Rotation
end Gibbs
