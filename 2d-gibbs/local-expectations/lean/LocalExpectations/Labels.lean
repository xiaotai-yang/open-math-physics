import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Functions of a word of labels

The labels are words `z : I → 𝒜` with a common finite alphabet. A law on the labels is given by weights
`π : (I → 𝒜) → ℝ`, usually positive with sum one.

* `mean π f` is the expectation `E_π f`.
* `condMean π B f z` is the conditional mean of `f`, given the coordinates of `z` off `B`.
* `condVar π B f = E_π (f - E_π (f | z_{Bᶜ}))²` is the mean conditional variance.
* `dirichlet π f` is the form `𝒟(f)` of Eq. (14), the mean of `condVar π {i} f` over the coordinates `i`.
* `heatBath π i` is the update that redraws the coordinate `i` conditionally on the others, and `gibbsStep π`
  chooses the coordinate uniformly. This is the transition `P_cl` of the paper.
-/

noncomputable section
open Finset

namespace LocalExpectations

variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The expectation of `f` with the weights `π`. -/
def mean {Ω : Type*} [Fintype Ω] (π f : Ω → ℝ) : ℝ := ∑ z, π z * f z

/-- The words that agree with `z` off `B`. -/
def fiber (B : Finset I) (z : I → 𝒜) : Finset (I → 𝒜) := {y | ∀ i, i ∉ B → y i = z i}

/-- The conditional mean of `f`, given the coordinates off `B`. -/
def condMean (π : (I → 𝒜) → ℝ) (B : Finset I) (f : (I → 𝒜) → ℝ) (z : I → 𝒜) : ℝ :=
  (∑ y ∈ fiber B z, π y * f y) / ∑ y ∈ fiber B z, π y

/-- The mean conditional variance `E_π Var_π (f | z_{Bᶜ})`. -/
def condVar (π : (I → 𝒜) → ℝ) (B : Finset I) (f : (I → 𝒜) → ℝ) : ℝ :=
  mean π fun z => (f z - condMean π B f z) ^ 2

/-- **Eq. (14).** `𝒟(f) = d⁻¹ ∑ i, E_π Var_π (f | z_{-i})`. -/
def dirichlet (π : (I → 𝒜) → ℝ) (f : (I → 𝒜) → ℝ) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, condVar π {i} f

/-- The probability of the letter `a` at the coordinate `i`, given the other coordinates of `z`. -/
def heatBath (π : (I → 𝒜) → ℝ) (i : I) (z : I → 𝒜) (a : 𝒜) : ℝ :=
  π (Function.update z i a) / ∑ b, π (Function.update z i b)

/-- **The transition `P_cl`**: choose a coordinate uniformly and redraw it conditionally on the others. -/
def gibbsStep (π : (I → 𝒜) → ℝ) (z y : I → 𝒜) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, ∑ a, if y = Function.update z i a then heatBath π i z a else 0

end LocalExpectations
