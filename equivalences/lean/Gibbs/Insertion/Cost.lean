import Gibbs.Insertion.LocalAction

/-! # Keeping a small rate on old sites and a fixed rate on new sites -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


def cost (R : ℕ) (J ε : ℝ) (X Y : Region d) :=
  8*multiplier d R*(ε*X.card+J*Y.card)

def penalty (R : ℕ) (J ε : ℝ) (X Y : Region d) (u : ℝ) :=
  exp (2*Y.card + cost R J ε X Y * u)

def Guard (F : Op (Bits Λ) →L[ℂ] ℂ) (X : Region d) (R : ℕ) (J ε K u : ℝ) :=
  ∀ Y : Region d, Y ⊆ Λ → ∀ A : Op (Bits Λ), Supported (X ∪ Y) A →
    ‖F A‖ ≤ K * penalty R J ε X Y u * ‖A‖

lemma cost_nonneg (R : ℕ) (j : 0 ≤ J) (e : 0 ≤ ε) (X Y : Region d) :
    0 ≤ cost R J ε X Y := by
  have := multiplier_pos d R
  unfold cost
  positivity

lemma penalty_add (R : ℕ) (j : 0 ≤ J) (X Y Z : Region d)
    (l : 0 ≤ u) (t : 8*multiplier d R*J*u ≤ 1) (ε : ℝ) :
    penalty R J ε X (Y ∪ Z) u ≤ penalty R J ε X Y u * exp (3*Z.card) := by
  have m := multiplier_pos d R
  have x : ((Y ∪ Z).card:ℝ) ≤ Y.card+Z.card := by exact_mod_cast card_union_le Y Z
  unfold penalty cost
  rw [←exp_add,exp_le_exp]
  have y := mul_le_mul_of_nonneg_left x
    (show 0 ≤ 2+8*multiplier d R*J*u by positivity)
  linarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) Z.card)]

lemma guard_large (R : ℕ) (j : 0 ≤ J) (e : 0 ≤ ε) (X Y : Region d) (l : 0 ≤ u) :
    1 ≤ penalty R J ε X Y u :=
  one_le_exp_iff.mpr (add_nonneg (by positivity) (mul_nonneg (cost_nonneg R j e X Y) l))

end Gibbs.Insertion

