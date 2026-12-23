import GibbsDepth.SparseExpansion
import GibbsDepth.ExecGeometry

/-!
# The executor: statement

`ExecTheorem q` says that every sparse expansion with small local circuits is executed by a program for regions
(`RegionProgram`, ExecGeometry.lean), hence by a nearest-neighbor circuit whose depth is of the order of the side of the
box.

**Input.** The box has the side `N = q ^ a`. The path sum `X` is on strings of `b` digits, with the circuits of
`PathSum.Small`. The first `e` digits of a record are its epoch. The operations of different epochs are separated by the
projection `letterProj J w` onto the letters of `w` on `J`. The operator is `X.run … ζ m`, the sum over all paths with at
most `m` records and with the weight `ζ` for every record.

**Hypotheses.** `E` is the budget. There is power slack: the side `N = min (q ^ a) L` of the data (a box, or the whole
torus if `q ^ a ≥ L`) is at least `E ^ (9/10)`, and the overheads are `T, S ≤ E ^ κ₀` (depth, blanks and radii) with a small
exponent `κ₀` that depends only on `q`. A record has `b ≤ C₂ log E` digits. The weight of a record, summed over all
strings, is at most `E ^ (-4)`, so all costs of the form `e ^ (η n)` for a path with `n` records are absorbed.

**Output.** A program with a bounded number of rounds, with regions of side `execSide E = ⌈E ^ (3/5)⌉` and free circuits
of depth `execFree E = ⌈E ^ (1/4)⌉`, and with `κ N ^ 2` blanks for any prescribed `κ > 0`. The scale `α` is close to one,
and the error is `e ^ (-a₁ E)` for any given rate `a₁`. Without separators (`J = ∅`) every operator of a key acts on at
most `C m E ^ (2 κ₀)` sites.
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

/-- **The executor.** See the head of the file. -/
def ExecTheorem (q : ℕ) [NeZero q] : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ C₂ a₁ κ : ℝ, 0 < κ → ∃ (C : ℕ) (E₀ : ℝ),
    ∀ (L : ℕ) [NeZero L] (E ζ : ℝ) (a b e m T S : ℕ) (o : Site L) (X : PathSum (Rec b q) (Site L) q)
      (px py : Fin a → Fin b) (he : e ≤ b) (J : Finset (Site L)) (w : Word (Site L) q),
      E₀ ≤ E → E ^ (9 / 10 : ℝ) ≤ (min (q ^ a) L : ℕ) → ((q ^ a : ℕ) : ℝ) ≤ E ^ 2 →
      (T : ℝ) ≤ E ^ κ₀ → (S : ℝ) ≤ E ^ κ₀ → (b : ℝ) ≤ C₂ * Real.log E → (m : ℝ) ≤ E →
      0 ≤ ζ → ζ * (q : ℝ) ^ b ≤ (E ^ 4)⁻¹ →
      J ⊆ digitBox q a o → X.Small T S (digitBox q a o) (readSite o px py) →
      ∃ (P : RegionProgram L q (digitBox q a o) C (C * (min (q ^ a) L) ^ 2 / execSide E ^ 2) (execSide E)
          (execFree E) ⌊κ * ((min (q ^ a) L : ℕ) : ℝ) ^ 2⌋₊) (α : ℝ), 1 ≤ α ∧ α ≤ 1 + E⁻¹ ∧
        ‖(α : ℂ) • P.op - X.run (fun r => digitNum (lead he r)) (q ^ e) (letterProj J w) ζ m‖ ≤
          Real.exp (-(a₁ * E)) ∧
        (J = ∅ → ∀ κ', P.p κ' ≠ 0 → ∃ A : Finset (Site L), (#A : ℝ) ≤ C * m * E ^ (2 * κ₀) ∧
          ∀ ρ, SupportedOn A (embed (P.Q ρ) (P.G ρ κ')))

end GibbsDepth
