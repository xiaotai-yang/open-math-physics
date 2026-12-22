import GibbsDepth.Support
import GibbsDepth.Twirl

/-!
# Lists of invertible local gates

The geometric part of the paper works with ordered products of local invertible matrices: unitaries,
weak changes close to the identity, and propagators with a bounded logarithmic cost. This file fixes
the vocabulary. A gate carries a declared support and its inverse. A list of gates denotes the ordered
product, so the last gate of the list acts first on a vector.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- An invertible matrix with a declared support. -/
structure Gate (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  supp : Finset V
  op : Op V q
  inv : Op V q
  supp_op : SupportedOn supp op
  supp_inv : SupportedOn supp inv
  op_inv : op * inv = 1
  inv_op : inv * op = 1

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

namespace Gate

/-- The size of a weak change, `‖D - 1‖ + ‖D⁻¹ - 1‖` as in Eq. (11). -/
def size (g : Gate V q) : ℝ := ‖g.op - 1‖ + ‖g.inv - 1‖

/-- The gate is unitary. -/
def IsUnitary (g : Gate V q) : Prop := g.op ∈ unitary (Op V q)

/-- The logarithmic cost of the gate is at most `c`: both `‖D‖` and `‖D⁻¹‖` are at most `e^c`. -/
def CostLE (g : Gate V q) (c : ℝ) : Prop := ‖g.op‖ ≤ Real.exp c ∧ ‖g.inv‖ ≤ Real.exp c

/-- The inverse gate. -/
def symm (g : Gate V q) : Gate V q where
  supp := g.supp
  op := g.inv
  inv := g.op
  supp_op := g.supp_inv
  supp_inv := g.supp_op
  op_inv := g.inv_op
  inv_op := g.op_inv

/-- The adjoint gate. -/
def adj (g : Gate V q) : Gate V q where
  supp := g.supp
  op := g.opᴴ
  inv := g.invᴴ
  supp_op := g.supp_op.conjTranspose
  supp_inv := g.supp_inv.conjTranspose
  op_inv := by rw [← conjTranspose_mul, g.inv_op, conjTranspose_one]
  inv_op := by rw [← conjTranspose_mul, g.op_inv, conjTranspose_one]

/-- The identity with a declared support, used as a placeholder for a deleted gate. -/
def idle (Z : Finset V) : Gate V q where
  supp := Z
  op := 1
  inv := 1
  supp_op := SupportedOn.one Z
  supp_inv := SupportedOn.one Z
  op_inv := Matrix.one_mul 1
  inv_op := Matrix.one_mul 1

end Gate

/-- The ordered product of a list of gates. -/
def gprod (l : List (Gate V q)) : Op V q := (l.map Gate.op).prod

/-- The inverse of the ordered product. -/
def ginv (l : List (Gate V q)) : Op V q := (l.reverse.map Gate.inv).prod

/-- The gates of a list have pairwise disjoint supports. -/
def DisjointLayer (l : List (Gate V q)) : Prop := l.Pairwise fun g h => Disjoint g.supp h.supp

/-- The part of a list met by the growing cone of `Z`, and the cone, when the list is read from its
first gate. These are the gates that survive in `(gprod l)⁻¹ A (gprod l)` for `A` supported on `Z`. -/
def hit : List (Gate V q) → Finset V → List (Gate V q)
  | [], _ => []
  | g :: l, Z => if Disjoint g.supp Z then hit l Z else g :: hit l (Z ∪ g.supp)

/-- The support reached from `Z` by reading the list from its first gate. -/
def cone : List (Gate V q) → Finset V → Finset V
  | [], Z => Z
  | g :: l, Z => if Disjoint g.supp Z then cone l Z else cone l (Z ∪ g.supp)

section Torus
variable {L : ℕ} [NeZero L]

/-- A list of layers with at most `k` layers, disjoint supports in each layer and support diameters at
most `r`. -/
def Layered (k r : ℕ) (ls : List (List (Gate (Site L) q))) : Prop :=
  ls.length ≤ k ∧ ∀ l ∈ ls, DisjointLayer l ∧ ∀ g ∈ l, DiamLE g.supp r

/-- A branch product `G_z` of Eq. (13): layers of unitaries and of weak changes of size at most `η`. -/
def IsBranch (k r : ℕ) (η : ℝ) (ls : List (List (Gate (Site L) q))) : Prop :=
  Layered k r ls ∧ ∀ g ∈ ls.flatten, g.IsUnitary ∨ g.size ≤ η

end Torus

end GibbsDepth
