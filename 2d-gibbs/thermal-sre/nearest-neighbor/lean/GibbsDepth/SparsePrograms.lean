import GibbsDepth.ExecGeometry

/-!
# Sparse programs

`RegionProgram.Sparse r a` is the hypothesis on the program in the global update of `ParallelUpdate.lean`.
The regions are small, and for every key that occurs the operators of different regions commute and act on
few sites. The definition has its own file, since the statement of the executor (`ExecStatement.lean`) uses
it too.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- **Sparse programs.** The regions have diameter at most `r`. For every key that occurs, the operators of
different regions commute, and they act on at most `a` sites together. -/
structure RegionProgram.Sparse {L q : ℕ} [NeZero L] [NeZero q] {Z : Finset (Site L)} {c R s d T : ℕ}
    (P : RegionProgram L q Z c R s d T) (r : ℕ) (a : ℝ) : Prop where
  /-- the diameter of the regions -/
  diam : ∀ ρ ∈ P.rounds.flatten, DiamLE (P.Q ρ) r
  /-- the operators of one key commute -/
  comm : ∀ κ, P.p κ ≠ 0 → ∀ ρ ∈ P.rounds.flatten, ∀ ρ' ∈ P.rounds.flatten,
    Commute (embed (P.Q ρ) (P.G ρ κ)) (embed (P.Q ρ') (P.G ρ' κ))
  /-- the operators of one key act on few sites -/
  touched : ∀ κ, P.p κ ≠ 0 → ∃ A : Finset (Site L), (#A : ℝ) ≤ a ∧
    ∀ ρ ∈ P.rounds.flatten, SupportedOn A (embed (P.Q ρ) (P.G ρ κ))

end GibbsDepth
