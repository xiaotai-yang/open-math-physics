import Gibbs.Ensemble.Three

/-! # One comparison matrix for all members of an ensemble -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def common (D : Op μ) (Z : ι → Matrix μ κ ℂ) := D + ∑ i, Z i * (Z i)ᴴ

omit [DecidableEq μ] [DecidableEq κ] [DecidableEq ι] in
lemma dominates (D : Op μ) (Z : ι → Matrix μ κ ℂ) : D ≤ common D Z :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg)

omit [DecidableEq μ] [DecidableEq κ] [DecidableEq ι] in
lemma each (D : Op μ) (Z : ι → Matrix μ κ ℂ) (i : ι) :
    D + Z i * (Z i)ᴴ ≤ common D Z :=
  add_le_add_right (single_le_sum (f:=fun j => Z j * (Z j)ᴴ)
    (fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg) (mem_univ i)) _

omit [DecidableEq μ] [DecidableEq κ] [DecidableEq ι] in
lemma total (D : Op μ) (Z : ι → Matrix μ κ ℂ) :
    Envelope.mass (common D Z) = Envelope.mass D + ∑ i, matHsNorm (Z i)^2 := by
  rw [common,Envelope.add]
  simp only [←Envelope.square,Envelope.mass,trace_sum,Complex.re_sum]

omit [Fintype μ] [DecidableEq μ] [DecidableEq κ] in
lemma identity (A : Op μ) (Y Z : Matrix μ κ ℂ) :
    (Y+Z)*(Y+Z)ᴴ-A = Z*Yᴴ + (Z*Yᴴ)ᴴ - (A-(Y*Yᴴ+Z*Zᴴ)) := by
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.add_mul,Matrix.mul_add]
  abel

end Gibbs.Ensemble
