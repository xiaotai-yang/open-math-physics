import GibbsDepth.Blocks
import GibbsDepth.GateCalculus

/-!
# Small gates with blocks

The circuits for the phases of Section 20 use gates `g` close to the identity. `BlockGate T δ a g` says that
the changes `g - 1` and `g⁻¹ - 1` have blocks at the scale `a` on the spins of `g`, up to the error `δ`. The
number `T` bounds the depth and the work of the blocks, and the number of spins. For the gates of the thermal
list the scale is `e^{-c r log r}` for gates of length `r`, as for their norms.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- An operator with a block at scale `a`, up to the error `δ`. The number `T` bounds the depth and the
work. -/
def NearBlock (T : ℕ) (δ a : ℝ) (A : Op V q) : Prop := ∃ B : Op V q, HasBlock T T a B ∧ ‖B - A‖ ≤ δ

/-- **A small gate with blocks.** The changes `g - 1` and `g⁻¹ - 1` have blocks at the scale `a`, as operators
on the spins of `g`, up to the error `δ`. The number `T` bounds the depth, the work, and the number of spins of
`g`. -/
structure BlockGate (T : ℕ) (δ a : ℝ) (g : Gate V q) : Prop where
  card_le : #g.supp ≤ T
  op : NearBlock T δ a (restrict g.supp (g.op - 1))
  inv : NearBlock T δ a (restrict g.supp (g.inv - 1))

variable {T T' : ℕ} {δ δ' a : ℝ} {A : Op V q} {g : Gate V q}

theorem NearBlock.pos (h : NearBlock T δ a A) : 0 < a := by
  obtain ⟨B, h1, -⟩ := h
  exact h1.pos

theorem NearBlock.mono (h : NearBlock T δ a A) (hT : T ≤ T') (hδ : δ ≤ δ') : NearBlock T' δ' a A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono hT hT, h2.trans hδ⟩

theorem NearBlock.norm_le (h : NearBlock T δ a A) : ‖A‖ ≤ a + δ := by
  obtain ⟨B, h1, h2⟩ := h
  calc ‖A‖ = ‖B - (B - A)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖B‖ + ‖B - A‖ := norm_sub_le _ _
    _ ≤ a + δ := add_le_add h1.norm_le h2

namespace BlockGate

theorem pos (h : BlockGate T δ a g) : 0 < a := h.op.pos

theorem mono (h : BlockGate T δ a g) (hT : T ≤ T') (hδ : δ ≤ δ') : BlockGate T' δ' a g :=
  ⟨h.card_le.trans hT, h.op.mono hT hδ, h.inv.mono hT hδ⟩

/-- The inverse gate. -/
theorem symm (h : BlockGate T δ a g) : BlockGate T δ a g.symm := ⟨h.card_le, h.inv, h.op⟩

end BlockGate

end GibbsDepth
