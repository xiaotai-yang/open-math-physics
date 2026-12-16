import Gibbs.Register.Copy

/-! # Implementing a whole color uses two auxiliary copies per site -/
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
variable {D : Layout d} {i : I ⊆ Λ} {p : Site d} {P : Region d} {z : ℕ}
open Grid

def Runs (D : Layout d) (Λ : Region d) (z : ℕ) (P : Region d)
    (v : Vacuum (Pool D)) (f : State (D.V Λ) → State (D.V Λ)) :=
  ∃ U : Op (Aug D Λ), Parallel (Whole D) Λ z P U ∧ Implements (v.state Λ) U f

variable {v : Vacuum (Pool D)} {f : State (D.V Λ) → State (D.V Λ)}

lemma Runs.empty (v : Vacuum (Pool D)) : Runs D Λ z ∅ v id :=
  ⟨1,.start,.identity _⟩

lemma Runs.step (b : Runs D Λ z P v f) (g : p ∉ P) (j : Separate Λ z (insert p P))
    {Z : Op (D.V Λ × D.V Λ)} (k : Z ∈ unitary _)
    (l : Local (Pool D) (wide_sub : wide Λ z p ⊆ Λ) Z) (σ : State (D.V Λ)) :
    Runs D Λ z (insert p P) v (applyGate σ k ∘ f) := by
  obtain ⟨U,t,h⟩ := b
  obtain ⟨L,m,y,a⟩ := apply_local v h t.unit (available t g j v) σ l k
  exact ⟨L*U,.step g t m y,a⟩

lemma Runs.result (b : Runs D Λ z P v f) (j : Separate Λ z P) :
    ∃ U : Op (Aug D Λ), Range (Whole D) U (6*z) ∧ Implements (v.state Λ) U f := by
  obtain ⟨U,t,h⟩ := b
  exact ⟨U,t.range j,h⟩

end Register
end Gibbs
