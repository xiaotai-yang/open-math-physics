import Gibbs.Direction.Data

/-! # A single row of the kernel identity -/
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


abbrev JointKernel (H : Sample d) (G : Layout d) :=
  Kernel H.sites (Block H × G.V H.sites)

lemma glue (l : Expansion.Gives B w W T p q b M) (U : JointKernel H G)
    (e : back W Z = ∑ y : H.sites, U i y * point H w y.val) (Y : Op (Block H)) :
    back W Z * Reduction.input W T Y =
      assemble B W (combine H G U M) i * Reduction.input W T Y := by
  rw [e,←distribute]
  simp only [action,Finset.sum_mul,Matrix.mul_assoc,l.identity]

def oneLine (H : Sample d) (G : Layout d) (i : H.sites) (N : H.sites → Joint H G) :
    JointKernel H G := fun x y => if x=i then N y else 0

lemma line (g : 0 ≤ a) {N : H.sites → Joint H G}
    (h : ∀ y, Tiny (plus G) i.val p (a*Weight.w q i.val y.val) (N y)) :
    Control (plus G) H.sites p q a (oneLine H G i N) := by
  intro x y
  unfold oneLine
  split
  · subst x
    exact h y
  exact Moment.mono (Moment.zero _ _ _ _) (mul_nonneg g (w_pos _ _ _).le)

lemma row (f : Ready w W T C c)
    (l : Tiny (plus G) i.val (p+q) a (back W Z))
    (h : Z * ((reference H).mat ⊗ₖ T.mat) = 0) :
    ∃ U : JointKernel H G, Control (plus G) H.sites p q (Nearest.factor (p+q)*a) U ∧
      back W Z = ∑ y : H.sites, U i y * point H w y.val := by
  obtain ⟨N,k,t⟩ := Nearest.resolve (v:=w) l (hit f h)
  exact ⟨_,line (mul_nonneg (Nearest.factor_pos _).le (Moment.nonneg l)) k,
    by simpa only [oneLine,if_true,point] using t⟩

end Gibbs.Direction
