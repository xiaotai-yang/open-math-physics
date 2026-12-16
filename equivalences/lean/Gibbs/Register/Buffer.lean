import Gibbs.Register.Supply
import Gibbs.Register.Extend

/-! # A local reserve for an arbitrary lattice of registers -/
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
variable {D : Layout d}
abbrev Pool (D : Layout d) := D.pair D
abbrev Whole (D : Layout d) := D.pair (Pool D)

lemma pool_read (D : Layout d) (i : I ⊆ Λ) (Y : Op (D.V I)) :
    (Pool D).incl i (leftOp (D.V I) (D.V I) Y) =
      leftOp (D.V Λ) (D.V Λ) (D.incl i Y) := by
  change tensorOp (D.incl i) (D.incl i) (leftOp _ _ Y) = _
  rw [left_test,tensor_test,map_one,left_test]

lemma pool_init (v : Vacuum (Pool D)) (i : I ⊆ Λ) (σ : State (D.V Λ)) :
    ∃ V : Op (D.V Λ × D.V Λ), V ∈ unitary _ ∧ Local (Pool D) i V ∧
      ∀ Y, (v.state Λ).mean (back V (leftOp (D.V Λ) (D.V Λ) (D.incl i Y))) =
        σ.mean (D.incl i Y) := by
  obtain ⟨W,u,h⟩ := supply (ι := D.V I) (μ := D.V Λ × D.V Λ)
    (tensorOp (D.incl i) (D.incl i)) (ρ := v.state Λ) (η := v.state I)
    (v.pure I) (v.read i) (σ.onAlgebra (D.incl i))
  refine ⟨_,tensor_unit (tensorOp (D.incl i) (D.incl i)) u,⟨W,rfl⟩,fun Y => ?_⟩
  have a := h Y
  rw [left_test,tensor_test,map_one,State.onAlgebra_mean] at a
  exact a

lemma pool_inside (i : I ⊆ Λ) {V : Op (D.V Λ × D.V Λ)}
    (h : Local (Pool D) i V) (Y : Op (D.V I)) :
    ∃ A, (Pool D).incl i A =
      back V (leftOp (D.V Λ) (D.V Λ) (D.incl i Y)) := by
  rw [← pool_read]
  exact h.back (Local.at _ _ _)

lemma pool_input (i : I ⊆ Λ) {Z : Op (D.V Λ × D.V Λ)} (h : Local (Pool D) i Z) :
    ∃ A, mount (D.V Λ) (D.incl i) A = Z := by
  obtain ⟨B,u⟩ := h
  exact ⟨tensorOp (D.incl i) (StarAlgHom.id ℂ (Op (D.V I))) B,
    (mount_local (D.incl i) (D.incl i) B).symm.trans u⟩

end Register
end Gibbs
