import Gibbs.Sandwich.Exact
import Gibbs.Shell.Local

/-! # Only twice the approximation error enters the compression -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}


lemma tensor_norm (A : Op μ) (P : Op κ) : ‖A ⊗ₖ P‖ ≤ ‖A‖ * ‖P‖ := by
  rw [←left_right]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (embed_norm _ _) (embed_norm _ _) (norm_nonneg _) (norm_nonneg _))

lemma cut_norm (A : Op μ) (p : Projection P) : ‖A ⊗ₖ P‖ ≤ ‖A‖ :=
  (tensor_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) p.bound)

lemma squeeze {Z : Op μ} (k : ‖Z‖ ≤ 1) (A : Op μ) : ‖Z*A*Z‖ ≤ ‖A‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) k).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) k)

lemma compare (p : Projection P) (k : Patch.Slice ω X A)
    (l : Patch.Slice ω Y B) (g : Corner P Y B)
    (x : X.IsHermitian) (y : Y.IsHermitian) :
    let J := rightOp μ κ P
    ‖J*X*J-A ⊗ₖ P‖ ≤ 2*‖Y-X‖ := by
  intro J
  rw [two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J*Y*J) _).trans
  refine add_le_add ?_ ?_
  · rw [←Matrix.sub_mul,←Matrix.mul_sub,norm_sub_rev Y X]
    exact squeeze (p.embed _).bound _
  rw [show J*Y*J = B ⊗ₖ P from g,←left_right,←left_right,←Matrix.sub_mul,←map_sub,left_right]
  exact (cut_norm _ p).trans (Direct.slice_difference l k y x)

end Gibbs.Sandwich
