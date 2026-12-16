import Gibbs.Ensemble.Shared

/-! # The same envelope controls each entropy contribution -/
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

def allowance (Y : Matrix μ κ ℂ) (D : Op μ) (Z : ι → Matrix μ κ ℂ) :=
  Envelope.mass (D-Y*Yᴴ) + ∑ i, matHsNorm (Z i)^2

omit [DecidableEq μ] [DecidableEq ι] [DecidableEq κ] in
lemma remainder (D : Op μ) (Y : Matrix μ κ ℂ) (Z : ι → Matrix μ κ ℂ) (i : ι) :
    Envelope.mass (common D Z - (Y*Yᴴ+Z i*(Z i)ᴴ)) ≤ allowance Y D Z := by
  rw [allowance,Envelope.sub,Envelope.sub,Envelope.add,total,Envelope.square (Z i)]
  linarith [sq_nonneg (matHsNorm (Z i))]

omit [DecidableEq ι] in
theorem individual (q : (Y*Yᴴ).PosDef) (e : Y*Yᴴ ≤ D) (h : Yᴴ*Y ≤ N)
    (Z : ι → Matrix μ κ ℂ) (i : ι) (u : ((Y+Z i)*(Y+Z i)ᴴ).PosDef) :
    Information.divergence ((Y+Z i)*(Y+Z i)ᴴ) (common D Z) ≤
      3*allowance Y D Z + 12*matHsNorm (act (root D N) (Z i))^2 := by
  have p := Trial.enlarge q e
  have a := dominates D Z
  refine (Information.divergence_le u (Trial.enlarge p a)).trans ?_
  rw [identity]
  have r := (add_le_add_left e (Z i*(Z i)ᴴ)).trans (each D Z i)
  have y := add_nonneg q.posSemidef.nonneg (posSemidef_self_mul_conjTranspose (Z i)).nonneg
  refine (corrected p q h a (e.trans a) (sub_nonneg.mpr r)
    (sub_le_self _ y) (Z i)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (remainder D Y Z i) (by norm_num)) _

end Gibbs.Ensemble
