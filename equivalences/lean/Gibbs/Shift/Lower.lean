import Gibbs.Shift.Integral

/-! # A positive term on the right only improves the lower bound -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

local instance : CStarAlgebra (Op μ) where

lemma lower (p : T.PosSemidef) (v : 0 ≤ a) (h : 0 ≤ t) (W : Matrix μ κ ℂ) :
    a * ‖W‖ ≤ ‖(a:ℂ) • W + (t:ℂ) • (W*T)‖ := by
  rcases (norm_nonneg W).eq_or_lt with l|l
  · rw [←l,mul_zero]
    exact norm_nonneg _
  have b := Envelope.scale v (posSemidef_self_mul_conjTranspose W).nonneg
  have z := Envelope.scale h (p.mul_mul_conjTranspose_same W).nonneg
  have k := CStarAlgebra.norm_le_norm_of_nonneg_of_le b (le_add_of_nonneg_right z)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg v,squared,←Matrix.smul_mul,
    ←Matrix.smul_mul,←Matrix.add_mul,sq,←mul_assoc] at k
  apply le_of_mul_le_mul_right _ l
  apply k.trans
  have e := opNorm_mul_le ((a:ℂ) • W + (t:ℂ) • (W*T)) Wᴴ
  rw [opNorm_conjTranspose] at e
  exact e

def probe (L : Energy μ) (i : μ) : Matrix Unit μ ℂ :=
  single () i (1:ℂ) * L.Uᴴ

lemma eigen (L : Energy μ) (i : μ) : probe L i * L.mat = (L.E i:ℂ) • probe L i := by
  rw [probe,Energy.mat,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ L.Uᴴ L.U,
    L.star_mul_U,Matrix.mul_one]
  have z : single () i (1:ℂ) * Matrix.diagonal (fun j => (L.E j:ℂ)) =
      (L.E i:ℂ) • single () i (1:ℂ) := by
    ext x y : 1
    cases x
    by_cases h : i = y
    · subst y;simp
    simp [h]
  rw [z,Matrix.smul_mul]

end Gibbs.Shift
