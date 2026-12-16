import Gibbs.Trial.Filter

/-! # The information metric is invariant under adjointing the input -/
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

lemma swap (p : D.PosDef) (q : T.PosDef) (Z : Matrix μ κ ℂ) :
    metric T D Zᴴ = metric D T Z := by
  obtain ⟨L,rfl,l⟩ := Trial.framed p
  obtain ⟨R,rfl,r⟩ := Trial.framed q
  have h : Levels.read R L Zᴴ = (Levels.read L R Z)ᴴ := by
    simp only [Levels.read,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Information.spectrum r l,Information.spectrum l r,Finset.sum_comm,h]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,norm_star,Loewner.symmetric]

omit [DecidableEq μ] [DecidableEq κ] in
lemma plus (Z W Y : Matrix μ κ ℂ) : pair Z (W+Y) = pair Z W + pair Z Y := by
  rw [Skew.symm,Skew.add,Skew.symm W,Skew.symm Y]

omit [DecidableEq μ] [DecidableEq κ] in
lemma minus (Z W Y : Matrix μ κ ℂ) : pair (Z-W) Y = pair Z Y - pair W Y := by
  rw [Skew.symm,Skew.sub,Skew.symm Y,Skew.symm Y]

end Gibbs.Ensemble
