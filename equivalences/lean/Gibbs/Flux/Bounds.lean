import Gibbs.Flux.Level

/-! # Two directions of the weighted comparison for one jump -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

omit [DecidableEq μ] [DecidableEq κ] in
lemma cross (Y Z : Matrix μ κ ℂ) :
    2 * |pair Y Z| ≤ matHsNorm Y^2 + matHsNorm Z^2 := by
  linarith only [Skew.cauchy Y Z,sq_nonneg (matHsNorm Y - matHsNorm Z)]

def charge (m D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :=
  3*matHsNorm (R*vec Y)^2 + matHsNorm (error m D N Y R)^2

theorem lower (v : (Y*Yᴴ).PosDef) (h : Y*Yᴴ ≤ D)
    (q : N.PosSemidef) (m : Op μ) (R : Op (μ × κ)) :
    2 * matHsNorm (act (root D N) (act R Y))^2 ≤
      2 * current (vec Y) (testOp m Y) R + charge m D N Y R := by
  have p := Trial.enlarge v h
  have t := positive_pair (posSemidef_self_mul_conjTranspose (act R Y)).nonneg
    (sub_nonneg.mpr (logarithm_mono p v h))
  let U := error m D N Y R
  have l := cross (R*vec Y) U
  rw [identity p q,charge,←transport R Y]
  linarith only [t,l,neg_le_abs (pair (R*vec Y) U)]

theorem upper (p : D.PosDef) (q : N.PosSemidef) (m : Op μ)
    (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :
    2 * current (vec Y) (testOp m Y) R ≤
      2 * matHsNorm (act (root D N) (act R Y))^2 +
        pair (act R Y * (act R Y)ᴴ) (lg D-lg (Y*Yᴴ)) +
        matHsNorm (error m D N Y R)^2 := by
  let U := error m D N Y R
  rw [identity p q,←transport R Y]
  linarith only [cross (R*vec Y) U,le_abs_self (pair (R*vec Y) U),sq_nonneg (matHsNorm (R*vec Y))]


end Gibbs.Flux
