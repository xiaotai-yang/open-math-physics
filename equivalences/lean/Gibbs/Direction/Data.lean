import Gibbs.Direction.Letters

/-! # A prepared identity descends to a literal operator equality on the data -/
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


abbrev Native (H : Sample d) := H.sites → Axis → ℝ → Op (Block H)

def natural (B : Bins r ε) (H : Sample d) (N : Native H) : Op (Block H) :=
  ∑ y : H.sites, ∑ j : Axis, ∑ u ∈ B.points, N y j u * atSeed (last B u) H y j

def shrink (H : Sample d) (G : Layout d) {T : State (G.V H.sites)} (h : Alignment.Pure T) (N : Coeff H G) :
    Native H := fun y j u => release (Block H) h (N y j u)

lemma drop_aux (h : Alignment.Pure T) {N : Coeff H G}
    (l : ∀ Y : Op (Block H), attach H G A * (Y ⊗ₖ T.mat) =
      operator B H G N * (Y ⊗ₖ T.mat)) : A = natural B H (shrink H G h N) := by
  have k := congrArg (release (Block H) h) (l 1)
  simp only [operator,Finset.sum_mul,Matrix.mul_assoc,left H T,mul_one,
    map_sum,Direction.apply,simple,Contract.support_mean h,one_smul] at k
  exact k

end Gibbs.Direction
