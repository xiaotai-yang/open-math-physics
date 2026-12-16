import Gibbs.Purity.Compression

/-! # Weighted Cauchy–Schwarz for a local test -/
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

lemma monotone {A B : Op μ} (h : (B-A).PosSemidef) : (ω.mean A).re ≤ (ω.mean B).re := by
  have t := (Complex.nonneg_iff.mp (ω.mean_nonneg h)).1
  rwa [State.mean_diff,Complex.sub_re,sub_nonneg] at t

lemma smaller_square (h : Effect F) : (F-F*F).PosSemidef := by
  have e := smaller h.1 h.2
  have g := (e.conjTranspose_mul_mul_same F).add (h.1.conjTranspose_mul_mul_same (1-F))
  rw [h.1.isHermitian.eq,e.isHermitian.eq] at g
  convert g using 1
  simp only [Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,Matrix.mul_assoc]
  abel

lemma both_ways (h : F.IsHermitian) (y : Y.IsHermitian) :
    (ω.mean (Y*F)).re = (ω.mean (F*Y)).re := by
  rw [show Y*F = (F*Y)ᴴ by rw [conjTranspose_mul,y.eq,h.eq],State.mean_star]
  rfl

lemma weighted (h : F.IsHermitian) (y : Y.PosSemidef) :
    (ω.mean (F*Y)).re ^ 2 ≤ (ω.mean Y).re * (ω.mean (F*Y*F)).re := by
  have k : discrim (ω.mean Y).re (2*(ω.mean (F*Y)).re) (ω.mean (F*Y*F)).re ≤ 0 := by
    apply discrim_le_zero
    intro t
    have p := (Complex.nonneg_iff.mp (ω.mean_nonneg
      (y.conjTranspose_mul_mul_same ((t:ℂ) • (1 : Op μ) + F)))).1
    simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,conjTranspose_one,h.eq,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_smul,one_mul,mul_one,State.mean_add,State.mean_smul,Complex.add_re,
      Complex.re_ofReal_mul,both_ways ω h y.isHermitian] at p
    linarith
  unfold discrim at k
  linarith

end Purity
end Gibbs
