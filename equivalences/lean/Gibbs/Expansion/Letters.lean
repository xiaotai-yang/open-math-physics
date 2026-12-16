import Gibbs.Expansion.Absorb

/-! # Writing the rows with their actual centers and frequencies -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Expansion
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {O : H.sites → Joint H G} {N : H.sites → H.sites → Axis → ℝ → Joint H G}


abbrev ListCoeff (H : Sample d) (G : Layout d) :=
  Axis → ℝ → Kernel H.sites (Block H × G.V H.sites)

def assemble (B : Bins r ε) (W : Joint H G) (M : ListCoeff H G) (i : H.sites) :=
  ∑ y : H.sites, ∑ j : Axis, ∑ u ∈ B.points,
    M j u i y * translated W (atSeed (last B u) H y j)

def fill (H : Sample d) (G : Layout d) (s : ℕ)
    (N : H.sites → H.sites → Axis → ℝ → Joint H G) : ListCoeff H G :=
  fun j u i y => if y ∈ FinitePatch.window H i.val s then N i y j u else 0

lemma padded (B : Bins r ε) (W : Joint H G) (s : ℕ)
    (N : H.sites → H.sites → Axis → ℝ → Joint H G) (i : H.sites) :
    Reduction.total B W i.val s (N i) = assemble B W (fill H G s N) i := by
  unfold Reduction.total assemble
  refine (sum_congr rfl (g:=fun y => ∑ j : Axis, ∑ u ∈ B.points,
    fill H G s N j u i y * translated W (atSeed (last B u) H y j)) ?_).trans ?_
  · intro y l
    simp only [fill,if_pos l]
  apply sum_subset (subset_univ _)
  intro y _ l
  simp [fill,l]

def fixed (s q : ℕ) (b : ℝ) := b*((7*s+3:ℕ):ℝ)^q

lemma fixed_pos (h : 0 < b) (s q : ℕ) : 0 < fixed s q b := by
  unfold fixed
  positivity

lemma in_window (h : ∀ i : H.sites, Reduces B w W T i.val s t b a (O i) (N i))
    (v : 0 < b) (l : p ≤ t) (q : ℕ) (j : Axis) (u : ℝ) :
    Control (plus G) H.sites p q (fixed s q b) (fill H G s N j u) := by
  intro i y
  unfold fill
  split
  next g =>
    refine Moment.mono (Moment.lower ((h i).localized y g j u) l) ?_
    rw [fixed,mul_assoc]
    exact le_mul_of_one_le_right v.le (Weight.window (FinitePatch.close g) q)
  exact Moment.mono (Moment.zero _ _ _ _) (mul_pos (fixed_pos v _ _) (w_pos _ _ _)).le

end Gibbs.Expansion
