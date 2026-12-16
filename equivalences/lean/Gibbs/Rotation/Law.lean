import Gibbs.Rotation.Action

/-! # Uniform second-order error, including auxiliary registers -/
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

lemma Turn.law (h : Turn B U δ) (A : Op μ) :
    ‖act U A - A - first B A‖ ≤ 4*δ^2*‖A‖ := by
  have m : act U A - A = first (U-1) A * Uᴴ := by
    rw [act,first,Matrix.sub_mul U 1,one_mul,Matrix.mul_sub,mul_one,
      sub_sub_sub_cancel_right,Matrix.sub_mul,Matrix.mul_assoc A,
      show U*Uᴴ = 1 from h.unit.2,mul_one]
  have e : first (U-1-B) A = first (U-1) A - first B A := by
    unfold first
    rw [Matrix.sub_mul (U-1) B,Matrix.mul_sub _ (U-1) B]
    abel
  have j : act U A - A - first B A =
      first (U-1-B) A * Uᴴ + first B A * (U-1)ᴴ := by
    rw [m,e,Matrix.sub_mul,conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,mul_one]
    abel
  rw [j]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem h.unit)]
  have l := (norm_mul_le (first B A) (U-1)ᴴ).trans
    (mul_le_mul (first_norm h.coeff A) (le_trans (l2_opNorm_conjTranspose _).le h.near)
      (norm_nonneg _) (le_trans (norm_nonneg _) (first_norm h.coeff A)))
  exact (add_le_add (first_norm h.approx A) l).trans (by exact le_of_eq (by ring))

lemma Turn.nonneg (h : Turn B U δ) : 0 ≤ δ := (norm_nonneg _).trans h.coeff

lemma Turn.adjoint (h : Turn B U δ) : ‖Uᴴ-1‖ ≤ δ := by
  rw [← conjTranspose_one (n := μ) (α := ℂ),← conjTranspose_sub, l2_opNorm_conjTranspose]
  exact h.near

lemma Turn.embed (h : Turn B U δ) (f : Op μ →⋆ₐ[ℂ] Op ι) :
    Turn (f B) (f U) δ := by
  refine ⟨?_,by rw [← embed_star,h.skew,map_neg],(embed_norm f _).trans h.coeff,?_,?_⟩
  · have a : Uᴴ*U = 1 := h.unit.1
    have t : (f U)ᴴ * f U = 1 := by rw [← embed_star,← map_mul,a,map_one]
    exact ⟨t,mul_eq_one_comm.mp t⟩
  · simpa only [map_sub,map_one] using (embed_norm f _).trans h.near
  · simpa only [map_sub,map_one] using (embed_norm f _).trans h.approx

end Rotation
end Gibbs
