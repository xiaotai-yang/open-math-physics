import Gibbs.Reference.Schatten
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.ENat.Lattice

/-!
# Spins on the square torus, Gibbs states and circuit depth

This file contains every definition that is needed to read Theorem 1 of
*Nearest-neighbor circuit depth for two-dimensional Gibbs states*.

* `Site L` is the set of sites of the `L × L` torus, with graph distance `Site.dist`.
* `Op V q` is the algebra of matrices on the computational basis `V → Fin q` of one
  `q`-dimensional spin per site of `V`.
* `Interaction` is a Hamiltonian obeying Eq. (3), and `Interaction.gibbs` is Eq. (1).
* `IsLayer`, `HasDepth` count layers of one-site and nearest-neighbor two-site unitaries.
* `Preparable D ε ρ` is Eqs. (2) and (4) at depth `D`, and `minDepth ε ρ` is `D_ε(ρ)`.

There are no ancillas, measurements, postselection or discards in this model.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Operators on a finite set of spins -/

section Spins
variable {V : Type*} {q : ℕ}

/-- The computational basis: a letter in `Fin q` at every site. -/
abbrev Word (V : Type*) (q : ℕ) := V → Fin q

/-- Operators on the tensor product of one `q`-dimensional spin per site. -/
abbrev Op (V : Type*) (q : ℕ) := Matrix (Word V q) (Word V q) ℂ

/-- Two words have the same letters off `Z`. -/
def AgreeOff (Z : Finset V) (i j : Word V q) : Prop := ∀ x, x ∉ Z → i x = j x

/-- Two words have the same letters on `Z`. -/
def AgreeOn (Z : Finset V) (i j : Word V q) : Prop := ∀ x, x ∈ Z → i x = j x

/-- `A` acts as the identity off `Z`. In coordinates, an entry vanishes unless its two
words agree off `Z`, and its value depends only on the letters in `Z`. -/
structure SupportedOn (Z : Finset V) (A : Op V q) : Prop where
  zero : ∀ i j, ¬ AgreeOff Z i j → A i j = 0
  same : ∀ i j i' j', AgreeOff Z i j → AgreeOff Z i' j' →
    AgreeOn Z i i' → AgreeOn Z j j' → A i j = A i' j'

end Spins

/-! ### The square torus -/

/-- The sites of the square torus of side `L`. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- Distance to zero on the cycle of length `L`. -/
def cyc {L : ℕ} (a : ZMod L) : ℕ := a.valMinAbs.natAbs

/-- Graph distance on the square torus. -/
def Site.dist {L : ℕ} (x y : Site L) : ℕ := cyc (x.1 - y.1) + cyc (x.2 - y.2)

/-- All pairs of points of `Z` are at graph distance at most `r`. -/
def DiamLE {L : ℕ} (Z : Finset (Site L)) (r : ℕ) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, Site.dist x y ≤ r

/-! ### Hamiltonians and Gibbs states -/

variable {L q : ℕ} [NeZero L]

/-- A Hamiltonian obeying Eq. (3): Hermitian terms with supports of diameter at most `r₀`
and total norm at most `J` at every site. Terms may be inhomogeneous and need not commute. -/
structure Interaction (L q r₀ : ℕ) [NeZero L] (J : ℝ) where
  term : Finset (Site L) → Op (Site L) q
  hermitian : ∀ Z, (term Z).IsHermitian
  support : ∀ Z, SupportedOn Z (term Z)
  range : ∀ Z, term Z ≠ 0 → DiamLE Z r₀
  strength : ∀ i : Site L, ∑ Z : Finset (Site L) with i ∈ Z, ‖term Z‖ ≤ J

namespace Interaction
variable {r₀ : ℕ} {J : ℝ} (H : Interaction L q r₀ J)

/-- The total Hamiltonian. -/
def energy : Op (Site L) q := ∑ Z, H.term Z

/-- The Gibbs state `e^{-βH} / Tr e^{-βH}` of Eq. (1). -/
def gibbs (β : ℝ) : Op (Site L) q :=
  (trace (NormedSpace.exp (-((β : ℂ) • H.energy))))⁻¹ •
    NormedSpace.exp (-((β : ℂ) • H.energy))

end Interaction

/-! ### Circuits -/

/-- The support of an elementary gate is one site or a nearest-neighbor pair. -/
def Elementary (Z : Finset (Site L)) : Prop :=
  (∃ x, Z = {x}) ∨ ∃ x y, Site.dist x y = 1 ∧ Z = {x, y}

/-- One layer: a product of unitaries on pairwise disjoint single sites or
nearest-neighbor pairs. The gates commute, so the order of the list is immaterial. -/
def IsLayer (U : Op (Site L) q) : Prop :=
  ∃ gates : List (Finset (Site L) × Op (Site L) q),
    gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, Elementary g.1 ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)) ∧
    U = (gates.map Prod.snd).prod

/-- `U` is a product of at most `d` layers. -/
def HasDepth (d : ℕ) (U : Op (Site L) q) : Prop :=
  ∃ layers : List (Op (Site L) q),
    layers.length ≤ d ∧ (∀ W ∈ layers, IsLayer W) ∧ U = layers.prod

/-- The projector `|w⟩⟨w|` onto a computational basis word. -/
def wordState {V : Type*} [Fintype V] [DecidableEq V] (w : Word V q) : Op V q :=
  Matrix.single w w 1

/-- Trace distance `d_tr(X, Y) = ½ ‖X - Y‖₁` of Eq. (4). -/
def dtr {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) : ℝ :=
  CkgGap.trNorm (X - Y) / 2

variable [NeZero q]

/-- Eqs. (2) and (4): a finite mixture of outputs of circuits of depth at most `D`, applied to
the word of zeros, is within trace distance `ε` of `ρ`. The probabilities and the gates are
unrestricted otherwise. -/
def Preparable (D : ℕ) (ε : ℝ) (ρ : Op (Site L) q) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (U : Fin n → Op (Site L) q),
    (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧ (∀ z, HasDepth D (U z)) ∧
    dtr ρ (∑ z, (p z : ℂ) • (U z * wordState 0 * (U z)ᴴ)) ≤ ε

/-- The minimum depth `D_ε(ρ)`. It is `⊤` if no depth suffices. -/
def minDepth (ε : ℝ) (ρ : Op (Site L) q) : ℕ∞ :=
  ⨅ D ∈ {D : ℕ | Preparable D ε ρ}, (D : ℕ∞)

end GibbsDepth
