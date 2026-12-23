import LocalExpectations.Labels
import Gibbs.CKG.Positive

/-!
# A measurement and its two transitions

`Measurement ι I 𝒜` is a measurement on a finite system with matrices indexed by `ι`, whose outcomes are words
`z : I → 𝒜`. For the Gibbs state `ρ` of an energy `D`, with `S = √ρ`:

* `ℳ.law D z = Tr (ρ M_z)` is the weight `π_z`, and `ℳ.branch D z = S M_z S / π_z` is the state `σ_z`, Eq. (13).
* `ℳ.obs f = ∑ f(z) M_z` is the matrix `F` of Eq. (14).
* `overlap D Q F = (F, Q F)_s = Tr (S F S Q(F))` is the form of Eqs. (11) and (15).
* `Comparison D Q ℳ A` is the inequality (16) with the constant `A`, for one map `Q = 𝒬_t` on observables.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-- A measurement whose outcomes are words. -/
structure Measurement (ι I 𝒜 : Type*) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype 𝒜]
    [DecidableEq 𝒜] where
  /-- The effects. -/
  M : (I → 𝒜) → Gibbs.Op ι
  psd : ∀ z, (M z).PosSemidef
  sum_eq : ∑ z, M z = 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The square root `S = √ρ` of the Gibbs state. -/
def gibbsRoot (D : Gibbs.Energy ι) : Gibbs.Op ι := D.gibbs.eval Real.sqrt

/-- The form `(F, Q F)_s = Tr (S F S Q(F))`. -/
def overlap (D : Gibbs.Energy ι) (Q : Gibbs.Generator ι) (F : Gibbs.Op ι) : ℝ :=
  (trace (gibbsRoot D * F * gibbsRoot D * Q F)).re

namespace Measurement
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement ι I 𝒜)

/-- The weight `π_z = Tr (ρ M_z)`. -/
def law (D : Gibbs.Energy ι) (z : I → 𝒜) : ℝ := (trace (D.gibbs.mat * ℳ.M z)).re

/-- The state `σ_z = S M_z S / π_z`. -/
def branch (D : Gibbs.Energy ι) (z : I → 𝒜) : Gibbs.Op ι :=
  ((ℳ.law D z : ℂ))⁻¹ • (gibbsRoot D * ℳ.M z * gibbsRoot D)

/-- The matrix `F = ∑ f(z) M_z` of a real function of the label. -/
def obs (f : (I → 𝒜) → ℝ) : Gibbs.Op ι := ∑ z, (f z : ℂ) • ℳ.M z

/-- **Eq. (16)** for the map `Q = 𝒬_t` on observables, with the constant `A = A_t`. -/
def Comparison (D : Gibbs.Energy ι) (Q : Gibbs.Generator ι) (A : ℝ) : Prop :=
  ∀ f : (I → 𝒜) → ℝ, mean (ℳ.law D) (fun z => f z ^ 2) = 1 →
    1 - overlap D Q (ℳ.obs f) ≤ A * dirichlet (ℳ.law D) f

end Measurement

end LocalExpectations
