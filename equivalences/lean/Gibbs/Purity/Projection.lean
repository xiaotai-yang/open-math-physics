import Gibbs.Alignment.Canonical

/-! # Projection and contraction estimates for testing a local purification -/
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
variable {P : Op μ}

structure Projection (P : Op μ) : Prop where
  herm : P.IsHermitian
  sq : P*P=P

omit [DecidableEq μ] in
lemma Projection.pos (p : Projection P) : P.PosSemidef := by
  have a := posSemidef_conjTranspose_mul_self P
  rwa [p.herm.eq,p.sq] at a

lemma Projection.other (p : Projection P) : Projection (1-P) :=
  ⟨isHermitian_one.sub p.herm,by rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,p.sq,
    sub_self,sub_zero]⟩

lemma Projection.embed (p : Projection P) (e : Op μ →⋆ₐ[ℂ] Op ι) : Projection (e P) :=
  ⟨embed_hermitian e p.herm,by rw [← map_mul,p.sq]⟩

lemma Projection.bound (p : Projection P) : ‖P‖ ≤ 1 := by
  have k := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [p.herm.eq,p.sq] at k
  nlinarith

section
local instance : CStarAlgebra (Op μ) where

omit [DecidableEq κ] in
lemma gram_small {S : Matrix κ μ ℂ} (p : ‖S‖ ≤ 1) :
    (1-Sᴴ*S).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef,sub_nonneg]
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_conjTranspose_mul_self S).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  exact mul_le_one₀ p (norm_nonneg _) p

lemma smaller (p : P.PosSemidef) (k : ‖P‖ ≤ 1) : (1-P).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef,sub_nonneg]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ p.nonneg).mp k

end

lemma gram_other {S : Matrix μ κ ℂ} (p : ‖S‖ ≤ 1) :
    (1-S*Sᴴ).PosSemidef := by
  rw [← Matrix.l2_opNorm_conjTranspose] at p
  simpa only [conjTranspose_conjTranspose] using gram_small p

lemma from_positive {P : Op μ} (a : P.PosSemidef) (b : (1-P).PosSemidef) :
    ‖P‖ ≤ 1 := by
  by_cases h : Nonempty μ
  · exact (psd_norm_mono a b).trans norm_one.le
  · haveI := not_nonempty_iff.mp h
    have k : P = 0 := by ext i; exact isEmptyElim i
    simp [k]

end Purity
end Gibbs
