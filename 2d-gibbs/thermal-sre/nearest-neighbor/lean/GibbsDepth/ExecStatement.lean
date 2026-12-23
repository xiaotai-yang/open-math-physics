import GibbsDepth.SparseExpansion
import GibbsDepth.ExecGeometry
import GibbsDepth.SparsePrograms

/-!
# The executor: statement

This file contains the statement only. It is NOT proved yet: `ExecCells.lean` to `ExecProgram.lean` prepare the proof.

`ExecTheorem q` says that every sparse expansion with small local circuits is executed by a program for regions
(`RegionProgram`, ExecGeometry.lean), hence by a nearest-neighbor circuit whose depth is of the order of the side of the
box.

**Input.** The box has the side `N = q ^ a`. The path sum `X` is on strings of `b` digits, with the circuits of
`PathSum.Small`. The first `e` digits of a record are its epoch. The operations of different epochs are separated by the
projection `letterProj J w` onto the letters of `w` on `J`. The operator is `X.run … ζ m`, the sum over all paths with at
most `m` records and with the weight `ζ` for every record.

**Hypotheses.** `E` is the budget. There is power slack `κ₁`: the side `N = min (q ^ a) L` of the data (a box, or the
whole torus if `q ^ a ≥ L`) is at least `E ^ (1/2 + κ₁)`, and the overheads are `T, S ≤ E ^ κ₀` (depth, blanks and radii)
with a small exponent `κ₀` that depends only on `q` and `κ₁`.

**Output.** A program with a bounded number of rounds, with regions of side `⌈E ^ (1/2 + κ₁/2)⌉`, free circuits of depth
`⌈E ^ (κ₁/4)⌉`, and `κ N ^ 2` blanks for any prescribed `κ > 0`. The scale `α` is close to one, and the error is `e ^ (-a₁ E)`
for any given rate `a₁`. Without separators (`J = ∅`) the program is sparse: the regions have diameter `C` times the side
of a region, and the operators of one key commute and act on at most `C m (S + 1) ^ n₀` sites. The case `κ₁ = 2/5` has
`N ≥ E ^ (9/10)`, regions of side `E ^ (7/10)` and the free depth `E ^ (1/10)`; `execSide` and `execFree` are the values
of an earlier version.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-- The side of the regions of the executor for the budget `E`. -/
def execSide (E : ℝ) : ℕ := ⌈E ^ (3 / 5 : ℝ)⌉₊

/-- The depth of the free circuits of the executor for the budget `E`. -/
def execFree (E : ℝ) : ℕ := ⌈E ^ (1 / 4 : ℝ)⌉₊

/-- **The executor**, with a slack `κ₁` of the side: `N ≥ E ^ (1/2 + κ₁)`. See the head of the file. The case `κ₁ = 2/5`
gives `N ≥ E ^ (9/10)`, regions of side `E ^ (7/10)` and free depth `E ^ (1/10)`. Without separators the program is
`Sparse` (ParallelUpdate.lean). -/
def ExecTheorem (q : ℕ) [NeZero q] : Prop :=
  ∀ κ₁ : ℝ, 0 < κ₁ → κ₁ ≤ 1 / 2 → ∃ (κ₀ : ℝ) (n₀ : ℕ), 0 < κ₀ ∧ ∀ C₂ a₁ κ : ℝ, 0 < κ → ∃ (C : ℕ) (E₀ : ℝ),
    ∀ (L : ℕ) [NeZero L] (E ζ : ℝ) (a b e m T S : ℕ) (o : Site L) (X : PathSum (Rec b q) (Site L) q)
      (px py : Fin a → Fin b) (he : e ≤ b) (J : Finset (Site L)) (w : Word (Site L) q),
      E₀ ≤ E → E ^ (1 / 2 + κ₁) ≤ (min (q ^ a) L : ℕ) → ((q ^ a : ℕ) : ℝ) ≤ E ^ 2 →
      (T : ℝ) ≤ E ^ κ₀ → (S : ℝ) ≤ E ^ κ₀ → (b : ℝ) ≤ C₂ * Real.log E → (m : ℝ) ≤ E →
      0 ≤ ζ → ζ * (q : ℝ) ^ b ≤ (E ^ 4)⁻¹ →
      J ⊆ digitBox q a o → X.Small T S (digitBox q a o) (readSite o px py) →
      ∃ (P : RegionProgram L q (digitBox q a o) C
          (C * (min (q ^ a) L) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2) ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊
          ⌈E ^ (κ₁ / 4)⌉₊ ⌊κ * ((min (q ^ a) L : ℕ) : ℝ) ^ 2⌋₊) (α : ℝ), 1 ≤ α ∧ α ≤ 1 + E⁻¹ ∧
        ‖(α : ℂ) • P.op - X.run (fun r => digitNum (lead he r)) (q ^ e) (letterProj J w) ζ m‖ ≤
          Real.exp (-(a₁ * E)) ∧
        (J = ∅ → P.Sparse (C * ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊) (C * m * (S + 1) ^ n₀))

end GibbsDepth
