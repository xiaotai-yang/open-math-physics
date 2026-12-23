import GibbsDepth.GateCalculus
import GibbsDepth.Transport
import GibbsDepth.ProductLaws
import GibbsDepth.ClassicalLabels

/-!
# Vocabulary for the change of scale (Sections 17 and 18)

The definitions here are shared by the files that prove the geometric part of Proposition 14.

The proof keeps the paper's plan: remove the old gates tile by tile, correct the input near the tile, and
match Gram matrices. The code of Section 18 is replaced by a simpler one. A tile stores a message `L` in a
vector `v L`. To every operator on at most `k` sites the vector looks like a prescribed product density
`ξ L`, and two different messages look orthogonal. This is the predicate `Hides`. The density `ξ L` is a
small random perturbation of a fixed product density, with labels that are `k`-wise independent functions
of a seed inside the message (Lemma 28).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- `F` is within `ε` of a sum of operators on at most `v` sites each, with sum of norms at most `K`,
Eq. (423). -/
def FewBody (F : Op V q) (v : ℕ) (K ε : ℝ) : Prop :=
  ∃ D : Finset V → Op V q, (∀ S, SupportedOn S (D S)) ∧ (∀ S, v < #S → D S = 0) ∧
    ∑ S, ‖D S‖ ≤ K ∧ ‖F - ∑ S, D S‖ ≤ ε

/-- The vectors `v L` hide the product densities `ξ L`: every operator on at most `k` sites has the
diagonal matrix elements `Tr (ξ L) W` and vanishing off-diagonal ones, up to `δ ‖W‖`. -/
def Hides {M : Type*} [DecidableEq M] (k : ℕ) (δ : ℝ) (ξ : M → V → Matrix (Fin q) (Fin q) ℂ)
    (v : M → Word V q → ℂ) : Prop :=
  ∀ T : Finset V, #T ≤ k → ∀ W : Op V q, SupportedOn T W → ∀ L L' : M,
    ‖star (v L) ⬝ᵥ (W *ᵥ v L') - if L = L' then trace (productOp (ξ L) * W) else 0‖ ≤ δ * ‖W‖

/-- The uniform mixture of the columns `v L`. -/
def codeDensity {M : Type*} [Fintype M] (v : M → Word V q → ℂ) : Op V q :=
  ((Fintype.card M : ℂ)⁻¹) • ∑ L, vecMulVec (v L) (star (v L))

/-- The product density with centers `c`, spread `σ` and labels `z`, Eq. (438). -/
def labelled (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (z : V → Fin q × Fin q) (x : V) :
    Matrix (Fin q) (Fin q) ℂ := c x + (σ : ℂ) • ProductLaws.simplex (z x)

/-- The centers after a visit, Eq. (458): the mean of the labelled densities under the label law. -/
def nextCenter (m : ℕ) (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (a : V → Fin q × Fin q) (x : V) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ z : Fin q × Fin q, (labelLaw q m (a x) z : ℂ) • (c x + (σ : ℂ) • ProductLaws.simplex z)

/-- The input of a branch: basis letters `w`, except for maximally mixed spins on `R`. -/
def inputDens (w : Word V q) (R : Finset V) : Op V q :=
  productOp fun x => if x ∈ R then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
    Matrix.single (w x) (w x) 1

/-- The same input after the noise of Eq. (418) on every spin. -/
def noisyDens (δ : ℝ) (w : Word V q) (R : Finset V) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ R then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
    ((1 - δ : ℝ) : ℂ) • Matrix.single (w x) (w x) 1 + ((δ / q : ℝ) : ℂ) • 1

end General

section Torus
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- An exact positive resolution as in Eq. (13). Each branch has at most `k` layers of unitaries and weak
changes of size at most `η`, on supports of diameter at most `r`, and every ball of radius `r` contains a
maximally mixed input spin. -/
def BranchSum (k r : ℕ) (η : ℝ) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (G : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q) (R : Z → Finset (Site L)),
    (∀ z, 0 ≤ c z) ∧ (∀ z, IsBranch k r η (G z)) ∧ (∀ z x, ∃ y ∈ R z, Site.dist x y ≤ r) ∧
    A = ∑ z, (c z : ℂ) • (gprod (G z).flatten * inputDens (w z) (R z) * (gprod (G z).flatten)ᴴ)

/-- A weak gate with a length and a center. -/
structure WGate (L : ℕ) [NeZero L] (q : ℕ) where
  gate : Gate (Site L) q
  len : ℕ
  center : Site L

/-- The ordered product of a list of weak gates. -/
def wprod (l : List (WGate L q)) : Op (Site L) q := gprod (l.map WGate.gate)

/-- The weak part of a branch in the frame of its unitaries, at the new length `X`: Eq. (422) for the
sizes, the radii of the cones and the number of gates in a patch of side `O(X)`. -/
structure PreWeakForm (C c : ℝ) (X : ℕ) (l : List (WGate L q)) : Prop where
  len_pos : ∀ e ∈ l, 1 ≤ e.len
  len_le : ∀ e ∈ l, (e.len : ℝ) ≤ C * X
  near : ∀ e ∈ l, ∀ x ∈ e.gate.supp, (Site.dist e.center x : ℝ) ≤ C * e.len
  size_short : ∀ e ∈ l, (e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) → e.gate.size ≤ (X : ℝ) ^ (-100 : ℝ)
  size_long : ∀ e ∈ l, (X : ℝ) ^ (1 / 8 : ℝ) ≤ e.len →
    e.gate.size ≤ Real.exp (-c * e.len * Real.log X)
  cone_subset : ∀ w : ℕ, 1 ≤ w → ∀ l' : List (WGate L q), l'.Sublist l → (∀ e ∈ l', e.len ≤ w) →
    ∀ Z : Finset (Site L), cone (l'.map WGate.gate) Z ⊆
      Transport.near Site.dist Z (C * max ((X : ℝ) ^ (1 / 8 : ℝ)) w)
  cone_reverse_subset : ∀ w : ℕ, 1 ≤ w → ∀ l' : List (WGate L q), l'.Sublist l →
    (∀ e ∈ l', e.len ≤ w) → ∀ Z : Finset (Site L), cone (l'.map WGate.gate).reverse Z ⊆
      Transport.near Site.dist Z (C * max ((X : ℝ) ^ (1 / 8 : ℝ)) w)
  count : ∀ A : Finset (Site L), DiamLE A (1000 * ⌈C⌉₊ ^ 2 * X) →
    (l.filter fun e => decide (¬ Disjoint e.gate.supp A)).length ≤ X ^ 4

/-- All bounds of Section 17.4, including Eq. (423) for the Gram matrices of the local sublists. -/
structure WeakForm (C c : ℝ) (X : ℕ) (l : List (WGate L q)) : Prop extends PreWeakForm C c X l where
  few : ∀ l' : List (WGate L q), l'.Sublist l → l'.length ≤ X ^ 4 →
    FewBody ((wprod l')ᴴ * wprod l') ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4 (Real.exp (-c * X * Real.log X))

/-- The gate `e` is the gate `g` conjugated by a product of unitary gates whose cones have radius at
most `ρ`. -/
def IsFramed (ρ : ℕ) (e g : Gate (Site L) q) : Prop :=
  ∃ us : List (Gate (Site L) q), (∀ u ∈ us, u.IsUnitary) ∧ (∀ Z, cone us Z ⊆ nbhd Z ρ) ∧
    e.op = ginv us * g.op * gprod us ∧ e.inv = ginv us * g.inv * gprod us

/-- The corrections of Proposition 5 at the lengths `M ^ j * s` for `j < p`, as they come out of
`thermal_factorization`. -/
structure ThermalLayers (C c : ℝ) (M s p : ℕ) (D : ℕ → List (List (Gate (Site L) q))) : Prop where
  layered : ∀ j < p, Layered 256 ⌈C * (M ^ j * s : ℕ)⌉₊ (D j)
  size : ∀ j < p, ∀ g ∈ (D j).flatten,
    g.size ≤ Real.exp (-c * ((M ^ j * s : ℕ) * Real.log (M ^ j * s : ℕ)))
  count : ∀ j < p, ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d →
    (((D j).flatten.filter fun g => decide (¬ Disjoint g.supp A)).length : ℝ) ≤
      C * (1 + d / (M ^ j * s : ℕ)) ^ 2

/-- The product of all corrections up to stage `p`, the largest length on the left. -/
def thermalProd (p : ℕ) (D : ℕ → List (List (Gate (Site L) q))) : Op (Site L) q :=
  ((List.range p).reverse.map fun j => gprod (D j).flatten).prod

/-- A list of invertible gates whose cones have radius at most `ρ`, with total logarithmic cost at most
`K` on the cone of any set of diameter `ρ`. -/
structure LocalCost (ρ : ℕ) (K : ℝ) (l : List (Gate (Site L) q)) : Prop where
  cone_subset : ∀ Z, cone l Z ⊆ nbhd Z ρ
  cone_reverse_subset : ∀ Z, cone l.reverse Z ⊆ nbhd Z ρ
  cost : ∃ κ : Gate (Site L) q → ℝ, (∀ g ∈ l, 0 ≤ κ g ∧ g.CostLE (κ g)) ∧
    ∀ Z, DiamLE Z ρ → ((l.filter fun g => decide (¬ Disjoint g.supp Z)).map κ).sum ≤ K

end Torus

end GibbsDepth
