import Gibbs.Trial.Schwarz

/-! # A single contraction may discard probability without an extra output flag -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def filterMap (V : Matrix κ μ ℂ) (Z : Op κ) := Vᴴ * Z * V

omit [DecidableEq μ] in
lemma filter_schwarz {V : Matrix κ μ ℂ} (h : V*Vᴴ ≤ 1) :
    Schwarz (filterMap V) := by
  constructor
  · intro W
    simp only [filterMap,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  intro W
  have m := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (W*V)
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub] at m
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,filterMap,Matrix.mul_assoc] at m ⊢
  exact m

omit [DecidableEq μ] [DecidableEq κ] in
lemma filter_pull (V : Matrix κ μ ℂ) (A : Op μ) :
    Pull (filterMap V) A (V*A*Vᴴ) := by
  intro W
  rw [filterMap,pair,pair,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem discard {V : Matrix κ μ ℂ} (h : V*Vᴴ ≤ 1) (p : D.PosDef) (q : S.PosDef)
    (u : (V*D*Vᴴ).PosDef) (v : (V*S*Vᴴ).PosDef) :
    Information.divergence (V*S*Vᴴ) (V*D*Vᴴ) ≤ Information.divergence S D :=
  processes (filter_schwarz h) p q u v (filter_pull V D) (filter_pull V S)

theorem corrected (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (h : Yᴴ*Y ≤ N)
    (a : D ≤ A) (b : Y*Yᴴ ≤ A) (Z : Matrix μ κ ℂ) :
    metric A A (Z*Yᴴ) ≤ 2 * matHsNorm (act (root D N) Z)^2 := by
  refine (antitone p q a b _).trans ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (Information.upper p q h Z)

end Gibbs.Trial
