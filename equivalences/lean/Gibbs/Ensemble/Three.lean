import Gibbs.Ensemble.Symmetry

/-! # A three-term bound with a trace remainder -/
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

lemma three (p : D.PosDef) (q : T.PosDef) (Z W Y : Matrix μ κ ℂ) :
    metric D T (Z+W-Y) ≤ 3*(metric D T Z + metric D T W + metric D T Y) := by
  have a := Information.nonneg p q (Z-W)
  have b := Information.nonneg p q (Z+Y)
  have c := Information.nonneg p q (W+Y)
  simp only [metric,Loewner.sub p q,Loewner.add p q,plus,minus,Skew.add,Skew.sub] at a b c ⊢
  linarith only [a,b,c]

lemma two (p : D.PosDef) (a : 0 ≤ A) (b : A ≤ D) (Z : Op μ) :
    metric D D (Z+Zᴴ-A) ≤ 3*Envelope.mass A + 6*metric D D Z := by
  have z := three p p Z Zᴴ A
  rw [swap p p] at z
  linarith only [z,le_mass p a b]

lemma corrected (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (h : Yᴴ*Y ≤ N)
    (a : D ≤ A) (b : Y*Yᴴ ≤ A) (v : 0 ≤ B) (j : B ≤ A) (Z : Matrix μ κ ℂ) :
    metric A A (Z*Yᴴ + (Z*Yᴴ)ᴴ - B) ≤
    3*Envelope.mass B + 12 * matHsNorm (act (root D N) Z)^2 := by
  linarith only [two (Trial.enlarge p a) v j (Z*Yᴴ),Trial.corrected p q h a b Z]

end Gibbs.Ensemble
