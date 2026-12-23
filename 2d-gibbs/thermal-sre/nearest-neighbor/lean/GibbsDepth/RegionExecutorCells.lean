import GibbsDepth.RegionExecutorStep
import GibbsDepth.ExecSupport

/-!
# The tables of a translate in the coordinates of the cells (for the region executor)

For a fixed translate `τ` every site lies in one cell, at a position of the square of side `2 D`
(`Setup.posOf`, from `Setup.cellPos` of ExecSupport.lean). The table `Setup.procEntryCell` stores the gates
of the processor of a site with the wires as positions of the square: a station (register: the square) uses
them as they are, and the in-place unit of a cell decodes a position to the site of the cell at that
position (`Setup.siteAt`, `Setup.unitWire`). For a record whose window does not cross walls the decoded
wires are the wires of the processor, embedded into the cell (`Setup.unitWire_cellWire`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

/-- The positions of a square of side `2 D`: the register of a station, and the coordinates in a cell. -/
abbrev Pos (D : ℕ) := Fin (2 * D) × Fin (2 * D)

/-- The wires of a processor in the coordinates of a cell. -/
abbrev CWire (D b S : ℕ) := (Pos D ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e)

/-- The position of a site in its cell, as a position of the square. -/
def posOf (τ : ℕ) (y : Site L) : Option (Pos 𝒟.D) :=
  if h : (𝒟.cellPos τ y).1 < 2 * 𝒟.D ∧ (𝒟.cellPos τ y).2 < 2 * 𝒟.D then some (⟨_, h.1⟩, ⟨_, h.2⟩) else none

theorem posOf_isSome (hD : shifts S * stride S ≤ 𝒟.D) (τ : ℕ) (y : Site L) : (𝒟.posOf τ y).isSome := by
  rw [posOf, dif_pos ⟨𝒟.relCoord_lt hD _ _, 𝒟.relCoord_lt hD _ _⟩]; rfl

/-- Different sites of a cell have different positions. -/
theorem posOf_injOn (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) (c : ℕ × ℕ) {y y' : Site L}
    (hy : y ∈ 𝒟.cellSites τ c) (hy' : y' ∈ 𝒟.cellSites τ c) (h : 𝒟.posOf τ y = 𝒟.posOf τ y') : y = y' := by
  refine 𝒟.cellPos_injOn hD hτ c hy hy' ?_
  rw [posOf, posOf, dif_pos ⟨𝒟.relCoord_lt hD _ _, 𝒟.relCoord_lt hD _ _⟩,
    dif_pos ⟨𝒟.relCoord_lt hD _ _, 𝒟.relCoord_lt hD _ _⟩] at h
  simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- A wire of a processor in the coordinates of a cell. -/
def cellWire (τ : ℕ) {Q : Finset (Site L)} {x : Site L} : ProcW Q x b S → Option (CWire 𝒟.D b S)
  | .inl (.inl y) => (𝒟.posOf τ y).map fun p => .inl (.inl p)
  | .inl (.inr k) => some (.inl (.inr k))
  | .inr j => some (.inr j)

/-- **The table of a translate**: a gate of the processor of a site, with its wires in the coordinates of the
cell, and the index of its gate in the net. -/
def procEntryCell {T : ℕ} {Q : Finset (Site L)} {loc : Word (Fin b) q → Site L} {δ : ℝ}
    (hX : 𝒟.X.Small T S Q loc) (N : GateNet q δ) (τ : ℕ) (x : Site L) (i : Fin (gateCount T b S)) :
    Option (CWire 𝒟.D b S × CWire 𝒟.D b S × Fin N.size) :=
  match 𝒟.cellWire τ (procGates hX x i).1, 𝒟.cellWire τ (procGates hX x i).2.1 with
  | some u, some v => some (u, v, N.idx (procGates hX x i).2.2)
  | _, _ => none

/-- The site of a cell at a position. -/
def siteAt (τ : ℕ) (c : ℕ × ℕ) (p : Pos 𝒟.D) : Option (𝒟.cellSites τ c) :=
  if h : ∃ y ∈ 𝒟.cellSites τ c, 𝒟.posOf τ y = some p then some ⟨h.choose, h.choose_spec.1⟩ else none

theorem siteAt_posOf (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) {c : ℕ × ℕ} {y : Site L}
    (hy : y ∈ 𝒟.cellSites τ c) {p : Pos 𝒟.D} (hp : 𝒟.posOf τ y = some p) : 𝒟.siteAt τ c p = some ⟨y, hy⟩ := by
  have h : ∃ y ∈ 𝒟.cellSites τ c, 𝒟.posOf τ y = some p := ⟨y, hy, hp⟩
  rw [siteAt, dif_pos h]
  congr 2
  exact 𝒟.posOf_injOn hD hτ c h.choose_spec.1 hy (h.choose_spec.2.trans hp.symm)

/-- The wires of the in-place unit of a cell, decoded from the coordinates of the cell. -/
def unitWire (τ : ℕ) (c : ℕ × ℕ) : CWire 𝒟.D b S → Option (𝒟.cellSites τ c ⊕ (Fin b ⊕ Fin (S + 2)))
  | .inl (.inl p) => (𝒟.siteAt τ c p).map Sum.inl
  | .inl (.inr k) => some (.inr (.inl k))
  | .inr j => some (.inr (.inr (finSumFinEquiv j)))

/-- **The decoded wires are the wires of the processor**, for a ball inside the cell. -/
theorem unitWire_cellWire (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) {c : ℕ × ℕ}
    {Q : Finset (Site L)} {x : Site L} (hQ : nbhd {x} S ∩ Q ⊆ 𝒟.cellSites τ c) (z : ProcW Q x b S) :
    (𝒟.cellWire τ z).bind (𝒟.unitWire τ c) =
      some (procUnitEmb (⟨fun y => ⟨y.1, hQ y.2⟩, fun y y' h =>
        Subtype.ext (congrArg (fun z : 𝒟.cellSites τ c => z.1) h)⟩ :
        (nbhd {x} S ∩ Q : Finset (Site L)) ↪ 𝒟.cellSites τ c) z) := by
  rcases z with (y | k) | j
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (𝒟.posOf_isSome hD τ y.1)
    simp only [cellWire, hp, Option.map_some, Option.bind_some, unitWire,
      𝒟.siteAt_posOf hD hτ (hQ y.2) hp]
    rfl
  · rfl
  · rfl

/-- An operator on a subset, extended to a larger subset and embedded, is the operator embedded. -/
theorem embed_extendOp_incl {Z Z' : Finset (Site L)} (h : Z ⊆ Z') (B : Op Z q) :
    embed Z' (extendOp (⟨fun y => ⟨y.1, h y.2⟩, fun y y' h' =>
      Subtype.ext (congrArg (fun z : Z' => z.1) h')⟩ : Z ↪ Z') B) = embed Z B := by
  ext i j
  rw [embed_apply, embed_apply, extendOp_apply]
  by_cases h1 : AgreeOff Z i j
  · have h2 : AgreeOff Z' i j := fun y hy => h1 y fun hy' => hy (h hy')
    have h3 : AgreeOff (univ.map (⟨fun y => ⟨y.1, h y.2⟩, fun y y' h' =>
        Subtype.ext (congrArg (fun z : Z' => z.1) h')⟩ : Z ↪ Z')) (Z'.restrict i) (Z'.restrict j) := by
      intro y hy
      refine h1 y.1 fun hy' => hy (mem_map.mpr ⟨⟨y.1, hy'⟩, mem_univ _, rfl⟩)
    rw [if_pos h2, if_pos h3, if_pos h1]
    rfl
  · rw [if_neg h1]
    split_ifs with h2 h3
    · exfalso
      refine h1 fun y hy => ?_
      by_cases hy' : y ∈ Z'
      · exact h3 ⟨y, hy'⟩ fun hm => hy (by
          obtain ⟨z, -, hz⟩ := mem_map.mp hm
          have := congrArg (fun w : Z' => w.1) hz
          simp only at this
          exact this ▸ z.2)
      · exact h2 y hy'
    · rfl
    · rfl

/-- **The operation of a record that does not cross walls** is the operator of its processor, on the home
cell. -/
theorem itemOp_eq_procOp {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) {τ : ℕ} (hτ : τ < shifts S) (x : Slot b S q)
    (hc : ¬ 𝒟.Crosses τ (𝒟.pos x)) :
    𝒟.itemOp τ (𝒟.home τ (𝒟.pos x)) x = embed (𝒟.cellSites τ (𝒟.home τ (𝒟.pos x)))
      (extendOp (⟨fun y => ⟨y.1, 𝒟.nbhd_subset_cellSites hD hτ hc y.2⟩, fun y y' h' =>
        Subtype.ext (congrArg (fun z : 𝒟.cellSites τ (𝒟.home τ (𝒟.pos x)) => z.1) h')⟩ :
        (nbhd {𝒟.site x} S ∩ digitBox q a 𝒟.o : Finset (Site L)) ↪ 𝒟.cellSites τ (𝒟.home τ (𝒟.pos x)))
        (procOp hX (𝒟.site x) fun i => x (.inl i))) := by
  rw [embed_extendOp_incl, itemOp, if_neg hc, recOf]
  exact op_eq_procOp hX rfl

end Setup
end Exec
end GibbsDepth
