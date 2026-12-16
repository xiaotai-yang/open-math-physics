import Gibbs.Register.Add
import Gibbs.Register.Propagation

/-! # Extending a local observable to a register with an extra factor -/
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
variable {D G B K : Layout d} {U : Op ((D.pair G).V Λ)} {i : I ⊆ Λ}

def Preserves (G K : Layout d) {Λ : Region d} (f : Op (G.V Λ) →⋆ₐ[ℂ] Op (K.V Λ)) :=
  ∀ ⦃I : Region d⦄ (i : I ⊆ Λ) ⦃A : Op (G.V Λ)⦄, Local G i A → Local K i (f A)

variable {f : Op (G.V Λ) →⋆ₐ[ℂ] Op (K.V Λ)}

lemma Preserves.left (G B : Layout d) :
    Preserves G (G.pair B) (leftOp (G.V Λ) (B.V Λ)) :=
  fun _ _ _ h => h.left _

lemma Preserves.right (G B : Layout d) :
    Preserves G (B.pair G) (rightOp (B.V Λ) (G.V Λ)) :=
  fun _ _ _ h => h.right _

lemma Preserves.extend (k : Preserves G K f) (h : Local (D.pair G) i U) :
    Local (D.pair K) i (mount (D.V Λ) f U) := by
  obtain ⟨X,rfl⟩ := h
  change Op (D.V I × G.V I) at X
  change Local (D.pair K) i (mount (D.V Λ) f (tensorOp (D.incl i) (G.incl i) X))
  induction X using tensor_induction with
  | zero => exact ⟨0,by rw [map_zero,map_zero,map_zero]; rfl⟩
  | add A B u v => rw [map_add,map_add]; exact u.add v
  | tensor A B =>
    rw [tensor_test,mount_test]
    exact (Local.at _ _ _).both (k _ (Local.at _ _ _))

lemma Travels.extension (a : Travels (D.pair G) U r) (k : Preserves G K f)
    {g : Op (B.V Λ) →⋆ₐ[ℂ] Op (K.V Λ)} (l : Preserves B K g)
    (j : Together f g) {A : Op (D.V Λ)} {X : Op (G.V Λ)} {Y : Op (B.V Λ)}
    (b : Local D i A) (c : Local G i X) (t : Local B i Y) :
    Local (D.pair K) (hood_sub : hood Λ I r ⊆ Λ)
      (back (mount (D.V Λ) f U) (A ⊗ₖ (f X * g Y))) := by
  have m : A ⊗ₖ (f X*g Y) =
      mount (D.V Λ) f (A ⊗ₖ X) * rightOp _ _ (g Y) := by
    rw [mount_test,right_test,← mul_kronecker_mul,mul_one]
  have v : Commute (mount (D.V Λ) f U) (rightOp _ _ (g Y)) := mount_fixed f g j U Y
  erw [m,back_right _ v,back_map]
  exact (k.extend (a _ (b.both c))).mul ((l i t).right D |>.up (sub_hood i) _)

end Register
end Gibbs
