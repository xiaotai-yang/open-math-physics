import Gibbs.LogBound.Multipliers

/-! # A single estimate controls all three commutators -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


structure Bounds (X Z A : Op μ) (b : ℝ) : Prop where
  row : ‖half X * A - A * half X‖ ≤ b
  joint : ‖half Z * A - A * half Z‖ ≤ b
  root : ‖weight X Z * A - A * weight X Z‖ ≤ b

theorem control (p : X.PosDef) (q : Y.PosDef) (g : X ≤ Y) (u : A.IsHermitian)
    (v : ‖half X * A - A * half X‖ ≤ b) (l : ‖half Y * A - A * half Y‖ ≤ b) :
    Bounds X Y A b :=
  ⟨v,l,(basic (square p q g) (one_le p q g) u l v).trans (by linarith)⟩

lemma left (p : X.PosDef) (g : 0 ≤ Y) (w : 0 < b) (u : A.IsHermitian)
    (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) (l : ‖A‖ ≤ b) (t : Commute A Y) :
    Bounds X (X+Y) A b := by
  apply control p (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g))
    (le_add_of_nonneg_right g) u
  · exact half_bound b (commutator p w u h)
  exact half_bound b (spectator p g w u h l t)

lemma right (p : X.PosDef) (q : Y.PosDef) (w : 0 < b) (u : A.IsHermitian)
    (h : A * Y * A ≤ ((b^2:ℝ):ℂ) • Y) (l : ‖A‖ ≤ b) (t : Commute A X) :
    Bounds X (X+Y) A b := by
  have v := p.posSemidef.nonneg
  apply control p (p.add_posSemidef q.posSemidef)
    (le_add_of_nonneg_right q.posSemidef.nonneg) u
  · exact half_bound b (commutator p w u (free u l v t))
  rw [add_comm]
  exact half_bound b (spectator q v w u h l t)

end Gibbs.LogBound
