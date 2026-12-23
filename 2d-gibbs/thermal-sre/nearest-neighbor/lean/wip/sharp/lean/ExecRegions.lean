import GibbsDepth.ExecIdentity

/-!
# The executor: regions and rounds

The regions with an index below `nRow h` along both axes cover all used cells (`Setup.covers_rounds`). They are
colored by the parity of their indices, and the last region of a row gets a color of its own; regions of the same
color have disjoint data (`Setup.disjoint_base`), so each color is a round. The data of a region lie in a square of
side `(h + 2) D` on the torus (`Setup.card_base_le`, `Setup.diam_base_le`).
-/

noncomputable section
open Finset

namespace GibbsDepth
namespace Exec

theorem cyc_natCast_le {L : ℕ} [NeZero L] (d : ℕ) : cyc ((d : ℕ) : ZMod L) ≤ d := by
  rw [cyc, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

theorem cyc_natCast_sub_le {L : ℕ} [NeZero L] (k k' : ℕ) :
    cyc ((k : ZMod L) - (k' : ZMod L)) ≤ max k k' - min k k' := by
  rcases le_total k' k with h | h
  · rw [← Nat.cast_sub h, max_eq_left h, min_eq_right h]
    exact cyc_natCast_le _
  · rw [← neg_sub, cyc, ZMod.natAbs_valMinAbs_neg, ← Nat.cast_sub h, max_eq_right h, min_eq_left h]
    exact cyc_natCast_le _

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

/-! ### The list of regions -/

/-- The number of regions per axis. -/
def nRow (h : ℕ) : ℕ := (min 𝒟.nCells 𝒟.nUse - 1) / h + 1

/-- All regions. -/
def regionList (h : ℕ) : List (ℕ × ℕ) := List.range (𝒟.nRow h) ×ˢ List.range (𝒟.nRow h)

/-- The index of the region of the last cell of a row. -/
def lastIdx (h : ℕ) : ℕ := (𝒟.nCells - 1) / h

/-- The color of an index: its parity, or `2` for the last region of a row. -/
def col (h i : ℕ) : ℕ := if i = 𝒟.lastIdx h then 2 else i % 2

/-- **The rounds**: the regions of one color. -/
def rounds (h : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range 3 ×ˢ List.range 3).map fun k => (𝒟.regionList h).filter fun ρ => (𝒟.col h ρ.1, 𝒟.col h ρ.2) = k

theorem col_lt (h i : ℕ) : 𝒟.col h i < 3 := by
  unfold col
  split_ifs <;> omega

theorem nodup_regionList (h : ℕ) : (𝒟.regionList h).Nodup := List.nodup_range.product List.nodup_range

theorem mem_regionList {h : ℕ} {ρ : ℕ × ℕ} : ρ ∈ 𝒟.regionList h ↔ ρ.1 < 𝒟.nRow h ∧ ρ.2 < 𝒟.nRow h := by
  rw [regionList, List.mem_product, List.mem_range, List.mem_range]

theorem mem_rounds_flatten {h : ℕ} {ρ : ℕ × ℕ} : ρ ∈ (𝒟.rounds h).flatten ↔ ρ ∈ 𝒟.regionList h := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hρ⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
    exact (List.mem_filter.mp hρ).1
  · intro hρ
    refine ⟨_, List.mem_map.mpr ⟨(𝒟.col h ρ.1, 𝒟.col h ρ.2), ?_, rfl⟩, List.mem_filter.mpr ⟨hρ, by simp⟩⟩
    rw [List.mem_product, List.mem_range, List.mem_range]
    exact ⟨𝒟.col_lt h _, 𝒟.col_lt h _⟩

theorem nodup_rounds_flatten (h : ℕ) : (𝒟.rounds h).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
    exact (𝒟.nodup_regionList h).filter _
  · refine List.Pairwise.map _ (fun k k' hk ρ hρ hρ' => hk ?_) (List.nodup_range.product List.nodup_range)
    have h1 := of_decide_eq_true (List.mem_filter.mp hρ).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hρ').2
    exact h1.symm.trans h2

/-- **The rounds cover the used cells.** -/
theorem covers_rounds {h : ℕ} (hh : 1 ≤ h) : 𝒟.Covers h (𝒟.rounds h).flatten where
  one_le := hh
  nodup := 𝒟.nodup_rounds_flatten h
  root := 𝒟.mem_rounds_flatten.mpr (𝒟.mem_regionList.mpr ⟨Nat.succ_pos _, Nat.succ_pos _⟩)
  cover c hc := by
    obtain ⟨hc₀, hc₁, hc₂⟩ := hc
    have hc' := 𝒟.mem_cells.mp hc₀
    refine 𝒟.mem_rounds_flatten.mpr (𝒟.mem_regionList.mpr ⟨?_, ?_⟩)
    · show c.1 / h < (min 𝒟.nCells 𝒟.nUse - 1) / h + 1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · show c.2 / h < (min 𝒟.nCells 𝒟.nUse - 1) / h + 1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem length_rounds (h : ℕ) : (𝒟.rounds h).length = 9 := by
  rw [rounds, List.length_map, List.length_product, List.length_range]

theorem length_round_le {h : ℕ} {l : List (ℕ × ℕ)} (hl : l ∈ 𝒟.rounds h) : l.length ≤ 𝒟.nRow h ^ 2 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
  refine (List.length_filter_le _ _).trans ?_
  rw [regionList, List.length_product, List.length_range, sq]

/-! ### The data of the regions -/

theorem idx_of_mem_base {h : ℕ} (hh : 1 ≤ h) {ρ : ℕ × ℕ} {y : Site L} (hy : y ∈ 𝒟.base h ρ) :
    ∃ τ < shifts S, 𝒟.cellIdx τ (coord 𝒟.o y).1 / h = ρ.1 ∧ 𝒟.cellIdx τ (coord 𝒟.o y).2 / h = ρ.2 ∧
      y ∈ digitBox q a 𝒟.o := by
  obtain ⟨τ, hτ, hy⟩ := mem_biUnion.mp hy
  obtain ⟨c, hc, hy⟩ := mem_biUnion.mp hy
  obtain ⟨hy₁, hy₂⟩ := 𝒟.mem_cellSites.mp hy
  have h1 := (mem_cellList hh).mp (List.mem_toFinset.mp hc)
  rw [← hy₂] at h1
  exact ⟨τ, mem_range.mp hτ, congrArg Prod.fst h1, congrArg Prod.snd h1, hy₁⟩

theorem col_eq_imp_of_le (hD : shifts S * stride S ≤ 𝒟.D) {h τ τ' u : ℕ} (hh : 1 ≤ h) (hle : τ ≤ τ')
    (hτ' : τ' < shifts S) (hcol : 𝒟.col h (𝒟.cellIdx τ u / h) = 𝒟.col h (𝒟.cellIdx τ' u / h)) :
    𝒟.cellIdx τ u / h = 𝒟.cellIdx τ' u / h := by
  have hs' := mul_stride_le hD hτ'
  have hδ : (τ' - τ) * stride S < 𝒟.D := by
    have h1 : (τ' - τ) * stride S + stride S ≤ shifts S * stride S := by
      have := Nat.mul_le_mul_right (stride S) (show τ' - τ + 1 ≤ shifts S by omega)
      rwa [add_mul, one_mul] at this
    have h2 : 0 < stride S := by unfold stride; omega
    omega
  have hsum : u + 𝒟.D - τ' * stride S + (τ' - τ) * stride S = u + 𝒟.D - τ * stride S := by
    have := Nat.mul_le_mul_right (stride S) hle
    rw [Nat.sub_mul]
    omega
  have hnear := Mesh.near (L := L) (y := u + 𝒟.D - τ' * stride S) hδ
  rw [hsum, ← cellIdx_eq, ← cellIdx_eq, ← nCells_eq] at hnear
  unfold col at hcol
  rcases hnear with h1 | h1 | ⟨h1, h2⟩
  · rw [h1]
  · rw [h1] at hcol ⊢
    have h3 : (𝒟.cellIdx τ' u + 1) / h ≤ 𝒟.cellIdx τ' u / h + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have := Nat.lt_div_mul_add (a := 𝒟.cellIdx τ' u) (show 0 < h by omega)
      nlinarith [Nat.div_mul_le_self (𝒟.cellIdx τ' u) h]
    have h4 : 𝒟.cellIdx τ' u / h ≤ (𝒟.cellIdx τ' u + 1) / h := Nat.div_le_div_right (by omega)
    split_ifs at hcol <;> omega
  · rw [h2, Nat.zero_div]
    rw [h2, Nat.zero_div] at hcol
    have h5 : 𝒟.cellIdx τ' u / h = 𝒟.lastIdx h := by rw [h1]; rfl
    rw [h5, if_pos rfl] at hcol
    by_cases h6 : 0 = 𝒟.lastIdx h
    · rw [h5, ← h6]
    · rw [if_neg h6] at hcol
      omega

theorem col_eq_imp (hD : shifts S * stride S ≤ 𝒟.D) {h τ τ' u : ℕ} (hh : 1 ≤ h) (hτ : τ < shifts S)
    (hτ' : τ' < shifts S) (hcol : 𝒟.col h (𝒟.cellIdx τ u / h) = 𝒟.col h (𝒟.cellIdx τ' u / h)) :
    𝒟.cellIdx τ u / h = 𝒟.cellIdx τ' u / h := by
  rcases le_total τ τ' with hle | hle
  · exact 𝒟.col_eq_imp_of_le hD hh hle hτ' hcol
  · exact (𝒟.col_eq_imp_of_le hD hh hle hτ hcol.symm).symm

/-- **Regions of the same color have disjoint data.** -/
theorem disjoint_base (hD : shifts S * stride S ≤ 𝒟.D) {h : ℕ} (hh : 1 ≤ h) {ρ ρ' : ℕ × ℕ} (hne : ρ ≠ ρ')
    (hcol : (𝒟.col h ρ.1, 𝒟.col h ρ.2) = (𝒟.col h ρ'.1, 𝒟.col h ρ'.2)) :
    Disjoint (𝒟.base h ρ) (𝒟.base h ρ') := by
  refine disjoint_left.mpr fun y hy hy' => hne ?_
  obtain ⟨τ, hτ, h1, h2, -⟩ := 𝒟.idx_of_mem_base hh hy
  obtain ⟨τ', hτ', h1', h2', -⟩ := 𝒟.idx_of_mem_base hh hy'
  simp only [Prod.mk.injEq] at hcol
  refine Prod.ext ?_ ?_
  · rw [← h1, ← h1']
    exact 𝒟.col_eq_imp hD hh hτ hτ' (by rw [h1, h1']; exact hcol.1)
  · rw [← h2, ← h2']
    exact 𝒟.col_eq_imp hD hh hτ hτ' (by rw [h2, h2']; exact hcol.2)

/-- The regions of a round have disjoint data. -/
theorem pairwise_round (hD : shifts S * stride S ≤ 𝒟.D) {h : ℕ} (hh : 1 ≤ h) {l : List (ℕ × ℕ)}
    (hl : l ∈ 𝒟.rounds h) : l.Pairwise fun ρ ρ' => Disjoint (𝒟.base h ρ) (𝒟.base h ρ') := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
  refine ((𝒟.nodup_regionList h).filter _).imp_of_mem fun hρ hρ' hne => 𝒟.disjoint_base hD hh hne ?_
  exact (of_decide_eq_true (List.mem_filter.mp hρ).2).trans (of_decide_eq_true (List.mem_filter.mp hρ').2).symm

/-- **The coordinates of the data of a region along one axis** lie in `(h + 2) D` consecutive points. -/
theorem exists_offset (hD : shifts S * stride S ≤ 𝒟.D) {h τ u : ℕ} (hh : 1 ≤ h) (hτ : τ < shifts S) (hu : u < L) :
    ∃ k < (h + 2) * 𝒟.D, (𝒟.cellIdx τ u / h * h * 𝒟.D + 𝒟.D * L - 𝒟.D + k) % L = u := by
  have hs := mul_stride_le hD hτ
  have hsD : τ * stride S + stride S ≤ 𝒟.D := by
    have := Nat.mul_le_mul_right (stride S) (show τ + 1 ≤ shifts S by omega)
    rw [add_mul, one_mul] at this
    omega
  set ci := 𝒟.cellIdx τ u with hci
  set v := (u + 𝒟.D - τ * stride S) % L with hv
  have h1 : 𝒟.D * ci ≤ v := 𝒟.le_of_cellIdx τ u
  have h2 : v - 𝒟.D * ci < 2 * 𝒟.D := 𝒟.relCoord_lt hD τ u
  have h3 : ci / h * h ≤ ci := Nat.div_mul_le_self ci h
  have h4 : ci < ci / h * h + h := Nat.lt_div_mul_add (by omega)
  have h5 : 𝒟.D * (ci / h * h) ≤ 𝒟.D * ci := Nat.mul_le_mul_left _ h3
  have h6 : 𝒟.D * ci + 𝒟.D ≤ 𝒟.D * (ci / h * h) + 𝒟.D * h := by
    rw [← Nat.mul_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h4
  have hDL : 𝒟.D ≤ 𝒟.D * L := Nat.le_mul_of_pos_right _ (NeZero.pos L)
  refine ⟨v - 𝒟.D * (ci / h * h) + τ * stride S, ?_, ?_⟩
  · have : (h + 2) * 𝒟.D = 𝒟.D * h + 2 * 𝒟.D := by ring
    rw [this]
    omega
  · have e1 : ci / h * h * 𝒟.D + 𝒟.D * L - 𝒟.D + (v - 𝒟.D * (ci / h * h) + τ * stride S) =
        v + τ * stride S + (𝒟.D * L - 𝒟.D) := by
      rw [show ci / h * h * 𝒟.D = 𝒟.D * (ci / h * h) by ring]
      omega
    rw [e1, ← Nat.mod_eq_of_lt hu]
    refine (ZMod.natCast_eq_natCast_iff' _ _ L).mp ?_
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hDL, hv, ZMod.natCast_mod,
      Nat.cast_sub (show τ * stride S ≤ u + 𝒟.D by omega)]
    push_cast
    rw [ZMod.natCast_self]
    ring

/-- The coordinate of a site of the data along one axis, from the corner. -/
theorem coord_fst_eq {y : Site L} {k : ℕ} (h : k % L = (coord 𝒟.o y).1) : y.1 = 𝒟.o.1 + (k : ZMod L) := by
  have := congrArg (fun t : ℕ => (t : ZMod L)) h
  simp only [ZMod.natCast_mod, coord, ZMod.natCast_zmod_val] at this
  rw [this]
  ring

theorem coord_snd_eq {y : Site L} {k : ℕ} (h : k % L = (coord 𝒟.o y).2) : y.2 = 𝒟.o.2 + (k : ZMod L) := by
  have := congrArg (fun t : ℕ => (t : ZMod L)) h
  simp only [ZMod.natCast_mod, coord, ZMod.natCast_zmod_val] at this
  rw [this]
  ring

/-- The data of a region lie in a square of side `(h + 2) D`. -/
theorem base_subset (hD : shifts S * stride S ≤ 𝒟.D) {h : ℕ} (hh : 1 ≤ h) (ρ : ℕ × ℕ) :
    𝒟.base h ρ ⊆ (range ((h + 2) * 𝒟.D) ×ˢ range ((h + 2) * 𝒟.D)).image fun k =>
      (𝒟.o.1 + ((ρ.1 * h * 𝒟.D + 𝒟.D * L - 𝒟.D + k.1 : ℕ) : ZMod L),
        𝒟.o.2 + ((ρ.2 * h * 𝒟.D + 𝒟.D * L - 𝒟.D + k.2 : ℕ) : ZMod L)) := by
  intro y hy
  obtain ⟨τ, hτ, h1, h2, -⟩ := 𝒟.idx_of_mem_base hh hy
  obtain ⟨k₁, hk₁, e₁⟩ := 𝒟.exists_offset hD hh hτ (ZMod.val_lt (y.1 - 𝒟.o.1))
  obtain ⟨k₂, hk₂, e₂⟩ := 𝒟.exists_offset hD hh hτ (ZMod.val_lt (y.2 - 𝒟.o.2))
  rw [show (y.1 - 𝒟.o.1).val = (coord 𝒟.o y).1 from rfl, h1] at e₁
  rw [show (y.2 - 𝒟.o.2).val = (coord 𝒟.o y).2 from rfl, h2] at e₂
  exact mem_image.mpr ⟨(k₁, k₂), mem_product.mpr ⟨mem_range.mpr hk₁, mem_range.mpr hk₂⟩,
    Prod.ext (𝒟.coord_fst_eq e₁).symm (𝒟.coord_snd_eq e₂).symm⟩

/-- **The size of the data of a region.** -/
theorem card_base_le (hD : shifts S * stride S ≤ 𝒟.D) {h : ℕ} (hh : 1 ≤ h) (ρ : ℕ × ℕ) :
    #(𝒟.base h ρ) ≤ ((h + 2) * 𝒟.D) ^ 2 := by
  refine (card_le_card (𝒟.base_subset hD hh ρ)).trans (card_image_le.trans ?_)
  rw [card_product, card_range, sq]

/-- **The diameter of the data of a region.** -/
theorem diam_base_le (hD : shifts S * stride S ≤ 𝒟.D) {h : ℕ} (hh : 1 ≤ h) (ρ : ℕ × ℕ) :
    DiamLE (𝒟.base h ρ) (2 * ((h + 2) * 𝒟.D)) := by
  intro y hy y' hy'
  obtain ⟨⟨k₁, k₂⟩, hk, rfl⟩ := mem_image.mp (𝒟.base_subset hD hh ρ hy)
  obtain ⟨⟨k₁', k₂'⟩, hk', rfl⟩ := mem_image.mp (𝒟.base_subset hD hh ρ hy')
  simp only [mem_product, mem_range] at hk hk'
  rw [Site.dist]
  simp only [add_sub_add_left_eq_sub, Nat.cast_add]
  have e₁ := cyc_natCast_sub_le (L := L) k₁ k₁'
  have e₂ := cyc_natCast_sub_le (L := L) k₂ k₂'
  omega

end Setup
end Exec
end GibbsDepth
