import Gibbs.Register.Builds

/-! # The output data state has exactly the channel expectations -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

variable {D : Layout d} {F : State (D.V Λ) → State (D.V Λ)} {P : Pack d}

def start (a : Vacuum D) (P : Pack d) (Λ : Region d) :=
  (a.state Λ).prod (P.initial.state Λ)

def readout (a : Vacuum D) (P : Pack d)
    {W : Op (D.V Λ × P.layout.V Λ)} (u : W ∈ unitary _) :=
  (start a P Λ).conjBy u

lemma Realizes.read (a : Vacuum D) (b : Realizes D Λ P r F) :
    ∃ (W : Op (D.V Λ × P.layout.V Λ)) (u : Range (D.pair P.layout) W r),
      Within ((readout a P u.unit).onAlgebra (leftOp _ _)) (F (a.state Λ)) 0 := by
  obtain ⟨W,u,h⟩ := b
  refine ⟨W,u,within_of (fun X => ?_)⟩
  rw [readout,State.onAlgebra_mean,state_mean]
  exact h _ _

end Register
end Gibbs
