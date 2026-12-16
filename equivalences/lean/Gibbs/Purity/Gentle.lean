import Gibbs.Purity.Weights

/-! # Disturbance bounds, including exact zeros -/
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
open Contraction
variable {F Y : Op μ} (ω : State μ)

lemma weight_pos (h : F.IsHermitian) (y : Y.PosSemidef) :
    0 ≤ (ω.mean (F*Y*F)).re := by
  have a := y.conjTranspose_mul_mul_same F
  rw [h.eq] at a
  exact (Complex.nonneg_iff.mp (ω.mean_nonneg a)).1

lemma weight_small (h : Effect F) (y : Effect Y) :
    (ω.mean (F*Y*F)).re ≤ (ω.mean F).re := by
  have a := (smaller y.1 y.2).conjTranspose_mul_mul_same F
  rw [h.1.isHermitian.eq,Matrix.mul_sub,mul_one,Matrix.sub_mul] at a
  exact (monotone ω a).trans (monotone ω (smaller_square h))

lemma cross (h : Effect F) (y : Effect Y) :
    (ω.mean (F*Y)).re ≤ Real.sqrt (ω.mean F).re := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Complex.nonneg_iff.mp (ω.mean_nonneg h.1)).1]
  exact (weighted ω h.1.isHermitian y.1).trans
    ((mul_le_of_le_one_left (weight_pos ω h.1.isHermitian y.1)
      ((Complex.re_le_norm _).trans ((ω.mean_bound _).trans y.2))).trans (weight_small ω h y))

lemma gentle (h : Effect F) (y : Effect Y) :
    (ω.mean Y).re ≤ (ω.mean ((1-F)*Y*(1-F))).re + 2 * Real.sqrt (ω.mean F).re := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,State.mean_diff,Complex.sub_re,
    both_ways ω h.1.isHermitian y.1.isHermitian]
  linarith [weight_pos ω h.1.isHermitian y.1,cross ω h y]

lemma gentle_zero (h : Effect F) (y : Effect Y) (z : (ω.mean Y).re = 0) :
    1 - 2*(ω.mean F).re ≤ (ω.mean ((1-F)*(1-Y)*(1-F))).re := by
  have a := weighted ω h.1.isHermitian y.1
  rw [z,zero_mul] at a
  have b : (ω.mean (F*Y)).re = 0 := by nlinarith
  have s := weight_pos ω h.1.isHermitian (smaller y.1 y.2)
  simp only [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,State.mean_diff,State.mean_one,
    Complex.sub_re,Complex.one_re,both_ways ω h.1.isHermitian y.1.isHermitian] at s ⊢
  linarith

end Purity
end Gibbs
