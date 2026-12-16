import Gibbs.Direction.Translate

/-! # Carrying the coefficient identity back to the two original registers -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight Expansion

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {M : ListCoeff H G} {Z : Joint H G} {A : Op (Block H)} {i : H.sites}


abbrev Coeff (H : Sample d) (G : Layout d) := H.sites → Axis → ℝ → Joint H G

def attach (H : Sample d) (U : Layout d) (A : Op (Block H)) :=
  leftOp (Block H) (U.V H.sites) A

def operator (B : Bins r ε) (H : Sample d) (G : Layout d) (N : Coeff H G) : Joint H G :=
  ∑ y : H.sites, ∑ j : Axis, ∑ u ∈ B.points, N y j u * attach H G (atSeed (last B u) H y j)

def after (H : Sample d) (G : Layout d) (W : Joint H G) (M : ListCoeff H G) (i : H.sites) :
    Coeff H G := fun y j u => act W (M j u i y)

lemma send (f : Ready w W T C c) (B : Bins r ε) (M : ListCoeff H G) (i : H.sites) :
    act W (assemble B W M i) = operator B H G (after H G W M i) := by
  have g : W ∈ unitary _ := f.unit
  rw [←Triple.turn_apply g]
  simp only [assemble,map_sum,map_mul,Triple.turn_apply,translated_back f]
  rfl

lemma left (H : Sample d) (T : State (G.V H.sites)) (A Y : Op (Block H)) :
    attach H G A * (Y ⊗ₖ T.mat) = (A*Y) ⊗ₖ T.mat := by
  rw [attach,left_test,←mul_kronecker_mul,one_mul]

end Gibbs.Direction
