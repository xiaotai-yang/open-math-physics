import Gibbs.Triple.Conjugation

/-! # Two copies of the data share one auxiliary register -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}

abbrev active (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] :=
  mount μ (rightOp μ κ)

abbrev other (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] :=
  rightOp μ (μ × κ)

abbrev data (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] :=
  leftOp μ (μ × κ)

lemma on_data (A : Op μ) : active μ κ (leftOp μ κ A) = data μ κ A := mount_left _ _

lemma on_aux (B : Op κ) :
    active μ κ (rightOp μ κ B) = other μ κ (rightOp μ κ B) := mount_right _ _

lemma unused (A : Op μ) : Fixed (active μ κ) (other μ κ (leftOp μ κ A)) :=
  fun X => (mount_fixed (rightOp μ κ) (leftOp μ κ)
    (fun X Y => (lr μ κ Y X).symm) X A).symm

lemma exchanged (X : Op μ) (B : Op κ) :
    active μ κ (X ⊗ₖ B) = other μ κ (rightOp μ κ B) * data μ κ X := by
  rw [←Register.left_right,map_mul,on_data,on_aux]
  exact (lr _ _ _ _).eq

lemma exchanged' (X : Op μ) (B : Op κ) :
    other μ κ (X ⊗ₖ B) = active μ κ (rightOp μ κ B) * other μ κ (leftOp μ κ X) := by
  rw [on_aux,←map_mul,←(lr μ κ X B).eq,Register.left_right]

abbrev triple (D G : Layout d) (Λ : Region d) := D.V Λ × D.V Λ × G.V Λ
abbrev input (D G : Layout d) (Λ : Region d) := active (D.V Λ) (G.V Λ)
abbrev spare (D G : Layout d) (Λ : Region d) := other (D.V Λ) (G.V Λ)

end Gibbs.Triple
