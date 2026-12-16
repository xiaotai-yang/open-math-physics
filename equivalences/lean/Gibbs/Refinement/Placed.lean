import Gibbs.Refinement.Continuous

/-! # Support in the presence of an arbitrary spectator algebra -/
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
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {A B : Op μ} {X V : Op (D.V Λ)} {i : I ⊆ Λ}

/-- Local on I, allowing arbitrary operators in the commuting spectator algebra. -/
inductive Placed (D : Layout d) {Λ I : Region d} (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (i : I ⊆ Λ) : Op μ → Prop where
  | term {X : Op (D.V Λ)} {B : Op μ} (l : Local D i X) (j : Fixed f B) : Placed D f i (f X*B)
  | add {A B : Op μ} (a : Placed D f i A) (b : Placed D f i B) : Placed D f i (A+B)

lemma placed (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (j : Local D i X) : Placed D f i (f X) := by
  rw [←mul_one (f X)]
  exact .term j (fun _ => Commute.one_left _)

lemma placed_tensor (κ : Type) [Fintype κ] [DecidableEq κ] (D : Layout d) (i : I ⊆ Λ)
    (X : Op (D.V I × κ)) : Placed D (leftOp _ _) i
      (tensorOp (D.incl i) (StarAlgHom.id ℂ (Op κ)) X) := by
  induction X using tensor_induction with
  | zero =>
    rw [map_zero,←map_zero (leftOp (D.V Λ) κ)]
    exact placed _ (Local.zero _ _)
  | add X Y a b => rw [map_add]; exact .add a b
  | tensor X Y =>
    rw [tensor_test,←Register.left_right]
    exact .term (Local.at _ _ _) (fun _ => (Register.lr _ _ _ _).symm)

lemma Placed.idle (j : Placed D f i A) {t : T ⊆ Λ} (a : Local D t X) (k : Disjoint I T) :
    Commute (f X) A := by
  induction j with
  | term l b => exact ((a.commutes l k.symm).map f).mul_right (b _).symm
  | add _ _ h e => exact h.add_right e

lemma Placed.up (j : Placed D f i A) (b : I ⊆ T) (t : T ⊆ Λ) : Placed D f t A := by
  induction j with
  | term l k => exact .term (l.up b t) k
  | add _ _ h e => exact h.add e

lemma Placed.pull (j : Placed D f i A) (u : Travels D V r) :
    Placed D f (hood_sub : hood Λ I r ⊆ Λ) (back (f V) A) := by
  induction j with
  | term l k =>
    rw [back_right _ (k _).symm,back_map]
    exact .term (u i l) k
  | add _ _ h e =>
    rw [back,Matrix.mul_add,Matrix.add_mul]
    exact h.add e

end Refinement
end Gibbs
