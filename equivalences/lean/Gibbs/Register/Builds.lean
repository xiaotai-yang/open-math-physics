import Gibbs.Register.Memory
import Gibbs.Register.Stack

/-! # Composition of realized state transformations -/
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

variable {D : Layout d} {F G : State (D.V Λ) → State (D.V Λ)} {P Q : Pack d}

def Realizes (D : Layout d) (Λ : Region d) (P : Pack d) (r : ℕ)
    (F : State (D.V Λ) → State (D.V Λ)) :=
  ∃ U : Op (D.V Λ × P.layout.V Λ), Range (D.pair P.layout) U r ∧
    Implements (P.initial.state Λ) U F

def Pack.pair (P Q : Pack d) : Pack d :=
  ⟨P.layout.pair Q.layout,P.initial.pair Q.initial⟩

lemma Realizes.identity (D : Layout d) (Λ : Region d) (P : Pack d) :
    Realizes D Λ P 0 id := ⟨1,Range.identity _ _,.identity _⟩

lemma Realizes.compose (b : Realizes D Λ P r F) (g : Realizes D Λ Q s G) :
    Realizes D Λ (P.pair Q) (r+s) (G ∘ F) := by
  obtain ⟨U,u,h⟩ := b
  obtain ⟨V,v,k⟩ := g
  exact ⟨stack V U,u.stack v,h.stack u.unit k (Q.initial.pure _)⟩

end Register
end Gibbs
