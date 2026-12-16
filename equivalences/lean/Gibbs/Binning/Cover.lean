import Gibbs.Binning.Tail

/-! # Disjoint Borel cells with uniform size and error controls -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


structure Bins (r ε : ℝ) where
  points : Finset ℝ
  cell : ℝ → Set ℝ
  measurable : ∀ u, MeasurableSet (cell u)
  short : ∀ {u v}, v ∈ cell u → |u-v| ≤ 1/2
  small : ∀ {u v}, v ∈ cell u → gap u v ≤ ε
  control : ∀ {u v}, v ∈ cell u → envelopeR r u ≤ 2 * envelopeR r v
  unique : ∀ {u v t}, u ∈ points → v ∈ points → t ∈ cell u → t ∈ cell v → u = v
  outside : ∀ v, (∀ u ∈ points, v ∉ cell u) → envelopeR r v ≤ ε

def zone (r ε u : ℝ) := {v : ℝ | |u-v| < 1/2 ∧ gap u v < ε ∧ envelopeR r u < 2*envelopeR r v}

lemma open_zone (r ε u : ℝ) : IsOpen (zone r ε u) :=
  (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).inter
    ((isOpen_lt (gap_cont u) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul (env_cont r))))

def cellAt (r ε : ℝ) (s : Finset ℝ) (u : ℝ) :=
  zone r ε u \ ⋃ w ∈ s.filter (· < u), zone r ε w

lemma measurable_cell (r ε : ℝ) (s : Finset ℝ) (u : ℝ) :
    MeasurableSet (cellAt r ε s u) :=
  (open_zone r ε u).measurableSet.diff (MeasurableSet.biUnion
    (Finset.countable_toSet _) fun w _ => (open_zone r ε w).measurableSet)

lemma minimal {s : Finset ℝ} (p : v ∈ s) (h : t ∈ cellAt r ε s u)
    (g : t ∈ zone r ε v) : u ≤ v := by
  by_contra! a
  exact h.2 (Set.mem_iUnion₂.mpr ⟨v,mem_filter.mpr ⟨p,a⟩,g⟩)

end Gibbs.Binning
