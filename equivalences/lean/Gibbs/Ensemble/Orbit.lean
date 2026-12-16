import Gibbs.Ensemble.State

/-! # An arbitrary unitary orbit of a faithful amplitude -/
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

variable {ρ σ : State μ}

lemma unitary_pos (p : A.PosDef) (h : U ∈ unitary _) : (U*A*Uᴴ).PosDef := by
  apply p.mul_mul_conjTranspose_same
  have e : U*Uᴴ = 1 := h.2
  exact Function.LeftInverse.injective (g:=fun v => v ᵥ* Uᴴ) (fun x => by
    dsimp only
    rw [vecMul_vecMul,e,vecMul_one])

lemma orbit (p : ρ.mat.PosDef) (h : U ∈ unitary _) :
    negEntropy (U*ρ.mat*Uᴴ) = ρ.negEntropy := by
  have k : (ρ.conjBy h).mat = U*ρ.mat*Uᴴ := State.eval_conjBy h id
  have m : (ρ.conjBy h).mat.PosDef := by rw [k];exact unitary_pos p h
  rw [←k,state m]
  rfl

def displacement (U : Op μ) (V : Op κ) (Y : Matrix μ κ ℂ) := U*Y*Vᴴ-Y

omit [DecidableEq μ] in
lemma displaced (h : M ∈ unitary _) (Y : Matrix μ κ ℂ) (U : Op μ) :
    (Y+displacement U M Y)*(Y+displacement U M Y)ᴴ = U*(Y*Yᴴ)*Uᴴ := by
  have e : Mᴴ*M = 1 := h.1
  rw [displacement,add_sub_cancel,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc Mᴴ M,e,Matrix.one_mul]

end Gibbs.Ensemble
