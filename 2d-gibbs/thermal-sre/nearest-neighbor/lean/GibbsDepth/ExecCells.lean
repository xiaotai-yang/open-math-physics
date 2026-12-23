import GibbsDepth.ExecStatement
import GibbsDepth.LabelCut

/-!
# The executor: cells, regions, and the operator of a region

Definitions for the proof of `ExecTheorem`. A path of records is executed by many regions. This file defines, for
every region, one explicit operator `Setup.regionOp` that depends on the used slots of the key, such that the
average over the labels of the product of all regions is a multiple of the coefficient times the word with
separators (`ExecProgram.lean`). `RegionCircuitsPoly q` says that these operators have circuits. It is NOT proved
yet, and the assembly of `ExecTheorem` from it is missing.

**Data.** The data are the sites of `digitBox q a o`. This is a box if `q ^ a ≤ L`, and the whole torus if
`L ≤ q ^ a`. All coordinates are taken relative to `o` and modulo `L`, so both cases are treated alike.

**Slots.** A slot contains a record, `b` digits, and a label: a Weyl operator on the window of side `2 S + 1` about
the site of the record. The labels are uniformly distributed. They are only used if the record crosses a wall.

**Cells.** The mesh of cells of the torus has the side `D`; the last cell of a row is wider if `D` does not divide
`L`. It is used in `shifts S` translates, `stride S` apart. The window about a site crosses walls for at most two
translates. The first translate `tr s` is taken for which at most the fraction `2 / shifts S` of the records of the
path crosses walls.

**Items.** The slots are sorted by their records. The items of a cell are the slots whose window touches the cell. The
operation of an item is the operation of the record if it does not cross a wall, and otherwise the part of its Weyl
operator in the cell. In a cell the items are applied in their order. The letter projection of the cell stands at both
ends and between consecutive items of different epochs (`Setup.cellSeq`).

**Numbers.** A region also contributes numbers of modulus at most one: a factor `θ` for every record whose cell lies in
the region, the coefficient of the label for the crossing ones, and `q ^ (-cutExp D)` for every chunk of a cell that
is not the last one, where a chunk has `chunk D` items. The region `(0, 0)` contributes the coefficient of the path
and the power `q ^ (-padExp)`, which makes the total normalization equal to `(θ q⁻²) ^ n`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

/-! ### Numbers -/

/-- The number of spins of a window. -/
def winCard (S : ℕ) : ℕ := (2 * S + 1) ^ 2

/-- The distance of two translates of the mesh. -/
def stride (S : ℕ) : ℕ := 2 * S + 2

/-- The number of translates of the mesh. -/
def shifts (S : ℕ) : ℕ := 4 * winCard S

/-- The number of items of a chunk, for cells of side `D`. -/
def chunk (D : ℕ) : ℕ := 32 * D ^ 2

/-- The exponent of `q⁻¹` for a cut chunk: the label of a square of side `2 D`, which holds every cell (the last cell
of a row is less than `2 D` wide). -/
def cutExp (D : ℕ) : ℕ := 2 * (2 * D) ^ 2

/-- The coordinates of a site relative to the corner `o`, modulo `L`. -/
def coord {L : ℕ} (o x : Site L) : ℕ × ℕ := ((x.1 - o.1).val, (x.2 - o.2).val)

/-! ### Slots -/

/-- The window of side `2 S + 1` about a site. -/
abbrev Win (S : ℕ) := Fin (2 * S + 1) × Fin (2 * S + 1)

/-- The digits of a slot: the record, and two digits of the label for every spin of the window. -/
abbrev SlotDigits (b S : ℕ) := Fin b ⊕ (Win S ⊕ Win S)

/-- A shortcut for the search of instances. -/
instance (b S : ℕ) : DecidableEq (SlotDigits b S) := inferInstance

/-- A record with a label. -/
abbrev Slot (b S q : ℕ) := Word (SlotDigits b S) q

section Slots
variable {b S q n : ℕ}

/-- The record of a slot. -/
def recOf (x : Slot b S q) : Rec b q := toLex fun i => x (.inl i)

/-- The label of a slot. -/
def labOf (x : Slot b S q) : Label (Win S) q := toLabel fun i => x (.inr i)

/-- The slots in the order of their records. Slots with the same record keep their order. -/
def srt (s : Fin n → Slot b S q) : Fin n → Slot b S q := s ∘ Tuple.sort fun i => recOf (s i)

end Slots

/-! ### The operator of a region -/

/-- The static data of an execution: the data `digitBox q a o`, the records with `b` digits whose first `e` digits
are the epoch, the separators `letterProj J w`, and the side `D` of the cells. -/
structure Setup (L q a b S e : ℕ) [NeZero L] [NeZero q] where
  o : Site L
  X : PathSum (Rec b q) (Site L) q
  px : Fin a → Fin b
  py : Fin a → Fin b
  he : e ≤ b
  J : Finset (Site L)
  w : Word (Site L) q
  D : ℕ

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-- The site of a slot. -/
def site (x : Slot b S q) : Site L := readSite 𝒟.o 𝒟.px 𝒟.py fun i => x (.inl i)

/-- The position of a slot: the coordinates of its site. -/
def pos (x : Slot b S q) : ℕ × ℕ := coord 𝒟.o (𝒟.site x)

/-- The epoch of a slot. -/
def epoch (x : Slot b S q) : ℕ := digitNum (lead 𝒟.he (recOf x))

/-- The number of cells on a side of the torus. -/
def nCells : ℕ := max 1 (L / 𝒟.D)

/-- The cell of the coordinate `u`, for the translate `τ`. The last cell of a row takes the rest of the row. -/
def cellIdx (τ u : ℕ) : ℕ := min (((u + 𝒟.D - τ * stride S) % L) / 𝒟.D) (𝒟.nCells - 1)

/-- The coordinate `u - S` on the cycle of length `L`. -/
def lowEnd (_ : Setup L q a b S e) (u : ℕ) : ℕ := (u + (L - S % L)) % L

/-- The coordinate `u + S` on the cycle of length `L`. -/
def highEnd (_ : Setup L q a b S e) (u : ℕ) : ℕ := (u + S) % L

/-- The cell that contains a position. -/
def home (τ : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (𝒟.cellIdx τ p.1, 𝒟.cellIdx τ p.2)

/-- The window about a position meets two cells. -/
def Crosses (τ : ℕ) (p : ℕ × ℕ) : Prop :=
  𝒟.cellIdx τ (𝒟.lowEnd p.1) ≠ 𝒟.cellIdx τ (𝒟.highEnd p.1) ∨
    𝒟.cellIdx τ (𝒟.lowEnd p.2) ≠ 𝒟.cellIdx τ (𝒟.highEnd p.2)

instance (τ : ℕ) (p : ℕ × ℕ) : Decidable (𝒟.Crosses τ p) := inferInstanceAs (Decidable (_ ∨ _))

/-- The cells that the window about a position meets: at most four, and one if it does not cross. -/
def touched (τ : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {𝒟.cellIdx τ (𝒟.lowEnd p.1), 𝒟.cellIdx τ (𝒟.highEnd p.1)} ×ˢ
    {𝒟.cellIdx τ (𝒟.lowEnd p.2), 𝒟.cellIdx τ (𝒟.highEnd p.2)}

/-- The sites of the window about the site of a slot. -/
def winSite (x : Slot b S q) (i : Win S) : Site L :=
  ((𝒟.site x).1 + ((i.1 : ℕ) : ZMod L) - (S : ZMod L), (𝒟.site x).2 + ((i.2 : ℕ) : ZMod L) - (S : ZMod L))

/-- The operation of a slot as an operator on its window. -/
def winOp (x : Slot b S q) : Op (Win S) q :=
  (𝒟.X.op (recOf x)).submatrix (fun v => Function.extend (𝒟.winSite x) v 0)
    fun v => Function.extend (𝒟.winSite x) v 0

/-- The data sites of a cell. -/
def cellSites (τ : ℕ) (c : ℕ × ℕ) : Finset (Site L) := {y ∈ digitBox q a 𝒟.o | 𝒟.home τ (coord 𝒟.o y) = c}

/-- The number of slots that cross walls. -/
def nCross (τ : ℕ) (s : Fin n → Slot b S q) : ℕ := #{i | 𝒟.Crosses τ (𝒟.pos (s i))}

/-- The first translate for which at most the fraction `2 / shifts S` of the slots crosses walls. -/
def tr (s : Fin n → Slot b S q) : ℕ :=
  ((List.range (shifts S)).find? fun τ => decide (shifts S * 𝒟.nCross τ s ≤ 2 * n)).getD 0

/-- The items of a cell, in their order. -/
def items (τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) : List (Slot b S q) :=
  (List.ofFn (srt s)).filter fun x => decide (c ∈ 𝒟.touched τ (𝒟.pos x))

/-- The operation of an item in a cell. -/
def itemOp (τ : ℕ) (c : ℕ × ℕ) (x : Slot b S q) : Op (Site L) q :=
  if 𝒟.Crosses τ (𝒟.pos x) then
    weylAll fun y => if y ∈ 𝒟.cellSites τ c then Function.extend (𝒟.winSite x) (labOf x) 0 y else 0
  else 𝒟.X.op (recOf x)

/-- The letter projection of a cell. -/
def cellProj (τ : ℕ) (c : ℕ × ℕ) : Op (Site L) q := letterProj (𝒟.J ∩ 𝒟.cellSites τ c) 𝒟.w

/-- One step in a cell: the item with the number `j` of the list `l`, and the letter projection behind it unless the
next item has the same epoch. -/
def step (τ : ℕ) (c : ℕ × ℕ) (l : List (Slot b S q)) (j : Fin l.length) : Op (Site L) q :=
  𝒟.itemOp τ c (l.get j) *
    if (l[(j : ℕ) + 1]?).map 𝒟.epoch = some (𝒟.epoch (l.get j)) then 1 else 𝒟.cellProj τ c

/-- **The operator of a cell**: the letter projection, and all steps in their order. -/
def cellSeq (τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) : Op (Site L) q :=
  𝒟.cellProj τ c * (List.ofFn (𝒟.step τ c (𝒟.items τ c s))).prod

/-- The number of chunks of a cell without the last one. -/
def nCut (τ : ℕ) (c : ℕ × ℕ) (s : Fin n → Slot b S q) : ℕ := ((𝒟.items τ c s).length - 1) / chunk 𝒟.D

/-- The number of all chunks that are not the last one of their cell. -/
def nCutAll (τ : ℕ) (s : Fin n → Slot b S q) : ℕ :=
  ∑ c ∈ range 𝒟.nCells ×ˢ range 𝒟.nCells, 𝒟.nCut τ c s

/-- The exponent of the padding. It is chosen such that all paths with `n` records have the same normalization. -/
def padExp (τ : ℕ) (s : Fin n → Slot b S q) : ℕ :=
  2 * n - 2 * winCard S * 𝒟.nCross τ s - cutExp 𝒟.D * 𝒟.nCutAll τ s

end Setup

/-- The region of a cell, if the regions have `h` cells on a side. -/
def owner (h : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (c.1 / h, c.2 / h)

/-- The cells of a region. -/
def cellList (h : ℕ) (ρ : ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range h).product (List.range h)).map fun k => (ρ.1 * h + k.1, ρ.2 * h + k.2)

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-- The data of a region: all sites of its cells, for all translates. -/
def base (h : ℕ) (ρ : ℕ × ℕ) : Finset (Site L) :=
  (range (shifts S)).biUnion fun τ => (cellList h ρ).toFinset.biUnion (𝒟.cellSites τ)

/-- The number that a region contributes, see the head of the file. -/
def regionNum (θ : ℝ) (h τ : ℕ) (ρ : ℕ × ℕ) (s : Fin n → Slot b S q) : ℂ :=
  (∏ i with owner h (𝒟.home τ (𝒟.pos (s i))) = ρ, (θ : ℂ) *
      if 𝒟.Crosses τ (𝒟.pos (s i)) then labelCoeff (𝒟.winOp (s i)) (labOf (s i)) else 1) *
    ((q : ℂ)⁻¹) ^ (cutExp 𝒟.D * ((cellList h ρ).map fun c => 𝒟.nCut τ c s).sum) *
    if ρ = (0, 0) then 𝒟.X.coef (List.ofFn fun i => recOf (s i)) * ((q : ℂ)⁻¹) ^ 𝒟.padExp τ s else 1

/-- **The operator of a region** for the slots `s` of a path: a number, and the operators of its cells. -/
def regionOp (θ : ℝ) (h : ℕ) (ρ : ℕ × ℕ) (s : Fin n → Slot b S q) : Op (Site L) q :=
  𝒟.regionNum θ h (𝒟.tr s) ρ s • ((cellList h ρ).map fun c => 𝒟.cellSeq (𝒟.tr s) c s).prod

end Setup

/-! ### Keys -/

/-- The digits of the key: `m` slots with a flag. -/
abbrev KeyDigits (m b S : ℕ) := Fin m × Option (SlotDigits b S)

/-- A shortcut for the search of instances. -/
instance (m b S : ℕ) : DecidableEq (KeyDigits m b S) := inferInstance

section Keys
variable {m b S q : ℕ} [NeZero q]

/-- The used slots of a key: the flag is one. In their order. -/
def usedList (κ : Word (KeyDigits m b S) q) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (κ (i, none) = 1)

/-- The number of used slots. -/
def nUsed (κ : Word (KeyDigits m b S) q) : ℕ := (usedList κ).length

/-- The contents of the used slots, in their order. -/
def usedSlots (κ : Word (KeyDigits m b S) q) : Fin (nUsed κ) → Slot b S q :=
  fun j => slotRecord κ ((usedList κ).get j)

instance (n : ℕ) (κ : Word (KeyDigits m b S) q) : Decidable (UsesFirst n κ) := by
  unfold UsesFirst; infer_instance

end Keys

/-! ### The circuits of the regions -/

/-- The base of the costs of the circuits of a region: the depth and the blanks of the processors, and the lengths of
the numbers that the circuits handle. -/
def Setup.costBase {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) (m T : ℕ) : ℕ :=
  T + S + a + b + Nat.log 2 (m + 1) + Nat.log 2 𝒟.D + 2

/-- **Circuits for all regions, with polynomial costs.** For every region a block at scale one, on the data of the
region, the whole key and blanks, applies the operator of the region to the used slots of the key. The depth is a power
of `D + Y`, and the number of blanks is a power of `Y` for every cell of the region and for every slot of the key, where
`Y = costBase` is polylogarithmic apart from the costs `T`, `S` of the processors. The constants depend only on `q`.

The keys with flags `0` and `1` are covered. The region `(0, 0)` gives zero for the keys whose used slots are not the
first ones. Nothing is assumed about other keys. The factor `θ` is the same for all regions. -/
def RegionCircuitsPoly (q : ℕ) [NeZero q] : Prop :=
  ∃ C K : ℕ, ∀ (L : ℕ) [NeZero L] (a b e m T S : ℕ) (𝒟 : Setup L q a b S e) (h : ℕ),
    1 ≤ h → shifts S * stride S ≤ 𝒟.D → 𝒟.J ⊆ digitBox q a 𝒟.o →
    𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py) →
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ ≤ 1 ∧ ∀ ρ : ℕ × ℕ, ∃ G : Word (KeyDigits m b S) q → Op (𝒟.base h ρ) q,
      HasBlock (C * (𝒟.D + 𝒟.costBase m T) ^ K) (C * (h ^ 2 + m + 1) * 𝒟.costBase m T ^ K) 1 (choice G) ∧
      ∀ κ : Word (KeyDigits m b S) q, (∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1) →
        embed _ (G κ) = if ρ = (0, 0) ∧ ¬ UsesFirst (nUsed κ) κ then 0 else 𝒟.regionOp θ h ρ (usedSlots κ)

end Exec
end GibbsDepth
