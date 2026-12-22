import ThermalSeparability.Separable.PPTDistance
import GibbsDepth.Spectral

/-!
# Section 10: correlation measures

Definitions shared by Lemmas 9 to 12 and Proposition 7. The product comparison and the two defects are
homogeneous of degree one, so that an average over the outcomes of a measurement is a plain sum over the
unnormalized states of the outcomes. For a density they agree with Eqs. (155) and (156). The steering
score of Eq. (157) is used for normalized states only.
-/

noncomputable section
open Matrix Finset Gibbs CkgGap ThermalSeparability
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace GibbsDepth

variable {A B F R : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq R]

/-- The product comparison `X₁ ⊗ X₂ / Tr X`. For a density this is the product of its marginals. -/
def prodMarg (X : Op (A × B)) : Op (A × B) := (trace X)⁻¹ • (matPtrace2 X ⊗ₖ matPtrace1 X)

/-- `def(X) = ‖X - X₁ ⊗ X₂‖₁` of Eq. (155), in the homogeneous form. -/
def defect (X : Op (A × B)) : ℝ := trNorm (X - prodMarg X)

/-- `P(X) = p(X - X₁ ⊗ X₂)` of Eq. (156), in the homogeneous form. The tests are the Hermitian
contractions whose partial transpose is a contraction. -/
def pptDefect (X : Op (A × B)) : ℝ := pptNorm (X - prodMarg X)

/-- A finite measurement. -/
def IsPOVM {κ : Type} [Fintype κ] (E : κ → Op F) : Prop := (∀ b, (E b).PosSemidef) ∧ ∑ b, E b = 1

/-- The unnormalized state on `R` after the effect `E` was found on `F`. -/
def after (X : Op (R × F)) (E : Op F) : Op R := matPtrace2 (X * ((1 : Op R) ⊗ₖ E))

/-- `J(F → R)` of Eq. (157): the largest mean trace norm by which a measurement of `F` alone moves the
state of `R`. The definition is meant for normalized states. Unlike `defect` and `pptDefect` it is not
homogeneous, because the subtracted term is quadratic in `X`. -/
def steer (X : Op (R × F)) : ℝ :=
  sSup {s | ∃ (κ : Type) (_ : Fintype κ) (E : κ → Op F), IsPOVM E ∧
    s = ∑ b, trNorm (after X (E b) - (trace (after X (E b))) • matPtrace2 X)}

end GibbsDepth
