import Gibbs.FinitePatch.Rule

/-! # Uniformly local rows before and after binning -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}


def first (u : ℝ) : Seed := fun D P => Binning.row D P u
def last (B : Bins r ε) (u : ℝ) : Seed := fun D P => Binning.packet B D P u
def rest (B : Bins r ε) : Seed := fun D P => Binning.residual B D P

lemma stable_first (u r : ℝ) : Stable (first u) r (2 * Parent.multiplier) := by
  intro μ κ _ _ _ _ D P G Q f b h
  exact row_diff h u

lemma stable_rest (B : Bins r ε) : Stable (rest B) r (3 * bulkCost r) := by
  intro μ κ _ _ _ _ D P G Q f b h
  exact res_diff B h

lemma norm_first (j : Bounds F R J) (i : H ∈ F) (x : H.sites) (a : Axis) (u : ℝ) :
    ‖atSeed (first u) H x a‖ ≤ 2*front (width d R J) := by
  have h : Decay H.energy (onsite H.sites (x,a)) (width d R J) :=
    seed_decay H.energy_mat (j.range _ i) (j.incident _ i) j.nonneg _
  have p := width_pos d R j.nonneg
  exact (h.row_bound p (onsite_hermitian _ _) 0 u).trans (GramLine.env_le p _)

lemma norm_rest (j : Bounds F R J) (i : H ∈ F) (x : H.sites) (a : Axis)
    (B : Bins (width d R J) ε) :
    ‖atSeed (rest B) H x a‖ ≤ ε * ∫ v, envelopeR (width d R J) v :=
  res_norm B (seed_decay H.energy_mat (j.range _ i) (j.incident _ i) j.nonneg (x,a))
    (width_pos d R j.nonneg) (onsite_hermitian _ _) (onsite_norm _ _).le

end Gibbs.FinitePatch
