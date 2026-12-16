import Gibbs.JumpPatch.Region
import Gibbs.Direct.Reference

/-! # The patch of actual jumps annihilates the canonical vector -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.JumpPatch
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
open Parent Rotation Direct Double Purity Alignment Register
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ} {r T C c b : ℝ}
  {ρ : State (μ × μ)}
open GramLine
variable {d R n m s k : ℕ} {J U : ℝ} {Λ I S : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x : Site d}


open Recovery Remote CompactChange

lemma seed_zero (H : Sample d) (P : Op (Bits H.sites)) :
    jumpGram H.energy P * (reference H).mat = 0 := by
  apply kills (GramLine.positive _ _) (pure_purification H.target)
  refine (bulk_mean H.energy P (vector_doubled H.target (Parent.idOp _)) 0).trans ?_
  simp [innerCost,vector,Sample.target,mode_vanish,matHsNorm,matHsNormSq,matInner]

theorem vanish (H : Sample d) (I : Region d) :
    actual H.energy I * (reference H).mat = 0 := by
  simp only [actual,site,Finset.sum_mul,seed_zero,sum_const_zero]

end Gibbs.JumpPatch
