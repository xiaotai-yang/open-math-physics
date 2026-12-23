import LocalExpectations.LocalWords
import LocalExpectations.Labels
import LocalExpectations.TheoremOne

/-!
# What the programs need to know about the branches

This file fixes the interface between the analysis of the branches and the programs of Proposition 2. An input
is a configuration `x` of bits: the digits of the Hamiltonian and the digits of the current label.
* For an update of the digit `f` the program needs the conditional probability `cond f x` that this digit is one.
* For a query it needs means of matrix units on a few sites in the current branch, `mean x O`.

`LocalRules` says that these numbers are quotients of two local computations (`LocalSum`) up to an error `η`, and
that means over distant sets of sites factorize. The means are needed only for sets of diameter at most `D`. For
the observable of a query the program splits its sites into groups.
-/

noncomputable section
open Matrix Finset GibbsDepth

namespace LocalExpectations

variable {L : ℕ}

open scoped Classical in
/-- The matrix unit `|a⟩⟨b|` on the sites in `S`, with the identity at all other sites. -/
def matrixUnit (S : Finset (Site L)) (a b : Word (Site L) 2) : Op (Site L) 2 :=
  Matrix.of fun u v => if (∀ y ∈ S, u y = a y ∧ v y = b y) ∧ ∀ y ∉ S, u y = v y then 1 else 0

/-- **The rules for the local computations.** The numbers `ρ, A, P, m, N` are those of the local computations, and
`valid` is the set of the inputs that occur. -/
structure LocalRules (𝒳 : Bits L) (valid : Set 𝒳.Cfg) (d k D ρ m N : ℕ) (A P η : ℝ) (cond : Fin d → 𝒳.Cfg → ℝ)
    (mean : 𝒳.Cfg → Op (Site L) 2 → ℂ) : Prop where
  /-- The conditional probabilities for the updates. -/
  update : ∀ f, ∃ num den : 𝒳.Cfg → ℂ, LocalSum 𝒳 ρ A P m N num ∧ LocalSum 𝒳 ρ A P m N den ∧
    ∀ x ∈ valid, 1 / 4 ≤ (den x).re ∧ |cond f x - (num x).re / (den x).re| ≤ η
  /-- The means of matrix units on at most `k` sites that are close to each other. -/
  query : ∀ S : Finset (Site L), #S ≤ k → DiamLE S D → ∀ a b : Word (Site L) 2, ∃ num den : 𝒳.Cfg → ℂ,
    LocalSum 𝒳 ρ A P m N num ∧ LocalSum 𝒳 ρ A P m N den ∧
      ∀ x ∈ valid, 1 / 4 ≤ (den x).re ∧ ‖mean x (matrixUnit S a b) - num x / ((den x).re : ℂ)‖ ≤ η
  /-- Means over two groups at a distance of more than `D / k` factorize. -/
  split : ∀ S T : Finset (Site L), #S + #T ≤ k → (∀ x ∈ S, ∀ y ∈ T, D < k * Site.dist x y) →
    ∀ a b : Word (Site L) 2, ∀ x ∈ valid,
      ‖mean x (matrixUnit (S ∪ T) a b) - mean x (matrixUnit S a b) * mean x (matrixUnit T a b)‖ ≤ η

end LocalExpectations
