import Gibbs.Reduction.Frame

/-! # An error killing the entire product vacuum -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reduction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning

variable {d n m s k p : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {L : H.sites → Axis → ℝ → Aug H G} {Z : Aug H G}
variable {O : Joint H G} {N : H.sites → Axis → ℝ → Joint H G}


def total (B : Bins r ε) (W : Joint H G) (x : Site d) (s : ℕ)
    (N : H.sites → Axis → ℝ → Joint H G) : Joint H G :=
  ∑ y ∈ window H x s, ∑ j : Axis, ∑ u ∈ B.points, N y j u *
    translated W (atSeed (last B u) H y j)

lemma read_action (f : Ready w W T C c) (g : Gives B H G w W x s p b a Z L)
    (Y : Op (Block H)) :
    point H w x * input W T Y =
      (push f Z + total B W x s (fun y j u => push f (L y j u))) * input W T Y := by
  have q : push f (FinitePatch.test w W x) * input W T Y =
      push f (Z + ∑ y ∈ window H x s, ∑ j : Axis, ∑ u ∈ B.points,
        L y j u * mainRow B H G y j u) * input W T Y :=
    Contract.transfer (pure_purification H.target) f.unit f.out Y (g.action Y)
  simp only [read_test,map_add,map_sum,read_row] at q
  exact q

lemma read_tiny (f : Ready w W T C c) (v : Contract.Good d p C c z)
    (h : Tiny (double G) x p a Z) : Tiny (plus G) x p (a*z) (push f Z) :=
  Contract.down v f.unit f.quasi h (pure_purification H.target)

end Gibbs.Reduction
