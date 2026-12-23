import GibbsDepth.ExecCells
import GibbsDepth.ExecMesh

/-!
# The executor: windows, cells and the supports of the operators

The window about the site of a record is cut by the walls of the cells. A window that does not cross a wall lies in
the cell of its record, and a crossing window meets only the cells in `touched`. Hence the operation of an item acts in
its cell (`Setup.supportedOn_itemOp`), and the operator of a region acts on the data of the region
(`Setup.supportedOn_regionOp`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

theorem one_le_shifts (S : ℕ) : 1 ≤ shifts S := by
  unfold shifts winCard
  have := Nat.one_le_pow 2 (2 * S + 1) (by omega)
  omega

/-- The coordinate `u'` lies in the window of side `2 S + 1` about `u` on the cycle of length `L`, at the place
`d`. -/
def WinPt (L S u u' d : ℕ) : Prop := d ≤ 2 * S ∧ (u' : ZMod L) = u + d - S

theorem winPt_center (L S u : ℕ) : WinPt L S u u S := ⟨by omega, by ring⟩

theorem two_mul_lt_of_le {S D : ℕ} (hD : shifts S * stride S ≤ D) : 2 * S < D := by
  have h1 := one_le_shifts S
  have := Nat.mul_le_mul_right (stride S) h1
  unfold stride at this hD
  omega

theorem mul_stride_le {S D τ : ℕ} (hD : shifts S * stride S ≤ D) (hτ : τ < shifts S) : τ * stride S ≤ D :=
  (Nat.mul_le_mul_right _ hτ.le).trans hD

namespace Setup
variable {L q a b S e : ℕ} [NeZero L] [NeZero q] (𝒟 : Setup L q a b S e) {n : ℕ}

theorem cellIdx_eq (τ u : ℕ) : 𝒟.cellIdx τ u = Mesh.cellOf L 𝒟.D (u + 𝒟.D - τ * stride S) := rfl

theorem nCells_eq : 𝒟.nCells = Mesh.nC L 𝒟.D := rfl

theorem cellIdx_lt (τ u : ℕ) : 𝒟.cellIdx τ u < 𝒟.nCells := Mesh.cellOf_lt _

/-- The first point of the window about the coordinate `u`, shifted for the translate `τ`. -/
def wStart (τ u : ℕ) : ℕ := 𝒟.lowEnd u + (𝒟.D - τ * stride S)

theorem cast_lowEnd (u : ℕ) : ((𝒟.lowEnd u : ℕ) : ZMod L) = (u : ZMod L) - S := by
  rw [lowEnd, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ (NeZero.pos L)).le, ZMod.natCast_self,
    ZMod.natCast_mod]
  ring

theorem cellIdx_winPt {τ u u' d : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (h : WinPt L S u u' d) :
    𝒟.cellIdx τ u' = Mesh.cellOf L 𝒟.D (𝒟.wStart τ u + d) := by
  rw [cellIdx_eq, Nat.add_sub_assoc hτ]
  refine Mesh.cellOf_eq_of_cast ?_
  rw [wStart]
  push_cast
  rw [h.2, 𝒟.cast_lowEnd]
  ring

theorem winPt_lowEnd (u : ℕ) : WinPt L S u (𝒟.lowEnd u) 0 :=
  ⟨Nat.zero_le _, by rw [𝒟.cast_lowEnd]; push_cast; ring⟩

theorem winPt_highEnd (u : ℕ) : WinPt L S u (𝒟.highEnd u) (2 * S) :=
  ⟨le_rfl, by rw [highEnd, ZMod.natCast_mod]; push_cast; ring⟩

theorem cellIdx_lowEnd {τ : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (u : ℕ) :
    𝒟.cellIdx τ (𝒟.lowEnd u) = Mesh.cellOf L 𝒟.D (𝒟.wStart τ u) := by
  rw [𝒟.cellIdx_winPt hτ (𝒟.winPt_lowEnd u), add_zero]

theorem cellIdx_highEnd {τ : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (u : ℕ) :
    𝒟.cellIdx τ (𝒟.highEnd u) = Mesh.cellOf L 𝒟.D (𝒟.wStart τ u + 2 * S) :=
  𝒟.cellIdx_winPt hτ (𝒟.winPt_highEnd u)

/-- A window that does not cross a wall along an axis lies in the cell of its center. -/
theorem cellIdx_winPt_of_eq {τ u u' d : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (hD : 2 * S < 𝒟.D)
    (hc : 𝒟.cellIdx τ (𝒟.lowEnd u) = 𝒟.cellIdx τ (𝒟.highEnd u)) (h : WinPt L S u u' d) :
    𝒟.cellIdx τ u' = 𝒟.cellIdx τ u := by
  rw [𝒟.cellIdx_lowEnd hτ, 𝒟.cellIdx_highEnd hτ] at hc
  rw [𝒟.cellIdx_winPt hτ h, 𝒟.cellIdx_winPt hτ (winPt_center L S u),
    (Mesh.window hD h.1).2 hc.symm, (Mesh.window hD (by omega : S ≤ 2 * S)).2 hc.symm]

/-- Every point of a window lies in the cell of one of its ends. -/
theorem cellIdx_winPt_mem {τ u u' d : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (hD : 2 * S < 𝒟.D)
    (h : WinPt L S u u' d) :
    𝒟.cellIdx τ u' ∈ ({𝒟.cellIdx τ (𝒟.lowEnd u), 𝒟.cellIdx τ (𝒟.highEnd u)} : Finset ℕ) := by
  rw [𝒟.cellIdx_lowEnd hτ, 𝒟.cellIdx_highEnd hτ, 𝒟.cellIdx_winPt hτ h, mem_insert, mem_singleton]
  exact (Mesh.window hD h.1).1

/-- The cell of a point of the window is touched. -/
theorem home_mem_touched {τ : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (hD : 2 * S < 𝒟.D) {p : ℕ × ℕ} {u₁ u₂ d₁ d₂ : ℕ}
    (h₁ : WinPt L S p.1 u₁ d₁) (h₂ : WinPt L S p.2 u₂ d₂) : 𝒟.home τ (u₁, u₂) ∈ 𝒟.touched τ p :=
  mem_product.mpr ⟨𝒟.cellIdx_winPt_mem hτ hD h₁, 𝒟.cellIdx_winPt_mem hτ hD h₂⟩

/-- A window that does not cross lies in the cell of its center. -/
theorem home_of_not_crosses {τ : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (hD : 2 * S < 𝒟.D) {p : ℕ × ℕ}
    (hc : ¬ 𝒟.Crosses τ p) {u₁ u₂ d₁ d₂ : ℕ} (h₁ : WinPt L S p.1 u₁ d₁) (h₂ : WinPt L S p.2 u₂ d₂) :
    𝒟.home τ (u₁, u₂) = 𝒟.home τ p := by
  simp only [Crosses, not_or, not_not] at hc
  exact Prod.ext (𝒟.cellIdx_winPt_of_eq hτ hD hc.1 h₁) (𝒟.cellIdx_winPt_of_eq hτ hD hc.2 h₂)

/-- A window that does not cross touches only the cell of its center. -/
theorem touched_of_not_crosses {τ : ℕ} (hτ : τ * stride S ≤ 𝒟.D) (hD : 2 * S < 𝒟.D) {p : ℕ × ℕ}
    (hc : ¬ 𝒟.Crosses τ p) : 𝒟.touched τ p = {𝒟.home τ p} := by
  simp only [Crosses, not_or, not_not] at hc
  have e₁ := 𝒟.cellIdx_winPt_of_eq hτ hD hc.1 (𝒟.winPt_lowEnd p.1)
  have e₂ := 𝒟.cellIdx_winPt_of_eq hτ hD hc.2 (𝒟.winPt_lowEnd p.2)
  rw [touched, ← hc.1, ← hc.2, e₁, e₂, insert_eq_of_mem (mem_singleton_self _),
    insert_eq_of_mem (mem_singleton_self _), singleton_product_singleton]
  rfl

/-! ### Window points of sites -/

theorem cast_coord_fst (y : Site L) : (((coord 𝒟.o y).1 : ℕ) : ZMod L) = y.1 - 𝒟.o.1 :=
  ZMod.natCast_zmod_val _

theorem cast_coord_snd (y : Site L) : (((coord 𝒟.o y).2 : ℕ) : ZMod L) = y.2 - 𝒟.o.2 :=
  ZMod.natCast_zmod_val _

theorem exists_winPt {u u' : ℕ} {s y : ZMod L} (hu : (u : ZMod L) = s) (hu' : (u' : ZMod L) = y)
    (h : cyc (s - y) ≤ S) : ∃ d, WinPt L S u u' d := by
  set ε := (y - s).valMinAbs with hε
  have hε' : ε.natAbs ≤ S := by rw [hε, ← neg_sub, ZMod.natAbs_valMinAbs_neg]; exact h
  refine ⟨(ε + S).toNat, by omega, ?_⟩
  have hc : (((ε + S).toNat : ℕ) : ZMod L) = (ε : ZMod L) + S := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [hc, hε, ZMod.coe_valMinAbs, hu, hu']
  ring

/-- The sites near the site of a slot lie in its window. -/
theorem winPt_of_dist (x : Slot b S q) {y : Site L} (h : Site.dist (𝒟.site x) y ≤ S) :
    (∃ d, WinPt L S (𝒟.pos x).1 (coord 𝒟.o y).1 d) ∧ ∃ d, WinPt L S (𝒟.pos x).2 (coord 𝒟.o y).2 d := by
  rw [Site.dist] at h
  exact ⟨exists_winPt (𝒟.cast_coord_fst _) (𝒟.cast_coord_fst y) (by rw [sub_sub_sub_cancel_right]; omega),
    exists_winPt (𝒟.cast_coord_snd _) (𝒟.cast_coord_snd y) (by rw [sub_sub_sub_cancel_right]; omega)⟩

/-- The sites of the window of a slot. -/
theorem winPt_winSite (x : Slot b S q) (i : Win S) :
    WinPt L S (𝒟.pos x).1 (coord 𝒟.o (𝒟.winSite x i)).1 i.1 ∧
      WinPt L S (𝒟.pos x).2 (coord 𝒟.o (𝒟.winSite x i)).2 i.2 := by
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [𝒟.cast_coord_fst, pos, 𝒟.cast_coord_fst, winSite]; ring
  · rw [𝒟.cast_coord_snd, pos, 𝒟.cast_coord_snd, winSite]; ring

/-! ### Supports -/

theorem tr_lt (s : Fin n → Slot b S q) : 𝒟.tr s < shifts S := by
  unfold tr
  cases h : (List.range (shifts S)).find? fun τ => decide (shifts S * 𝒟.nCross τ s ≤ 2 * n) with
  | none => simp only [Option.getD_none]; unfold shifts winCard; positivity
  | some τ => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem supportedOn_op {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (x : Slot b S q) : SupportedOn (nbhd {𝒟.site x} S ∩ digitBox q a 𝒟.o) (𝒟.X.op (recOf x)) := by
  obtain ⟨A, -, hA⟩ := hX.op (𝒟.site x)
  rw [recOf, hA _ rfl]
  exact supportedOn_embed _ _

/-- **The operation of an item acts in its cell.** -/
theorem supportedOn_itemOp {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) {c : ℕ × ℕ} {x : Slot b S q}
    (hc : c ∈ 𝒟.touched τ (𝒟.pos x)) : SupportedOn (𝒟.cellSites τ c) (𝒟.itemOp τ c x) := by
  have hτ' := mul_stride_le hD hτ
  have hD' := two_mul_lt_of_le hD
  unfold itemOp
  split_ifs with hcr
  · exact supportedOn_weylAll fun y hy => if_neg hy
  · refine (𝒟.supportedOn_op hX x).mono fun y hy => ?_
    obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
    obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := 𝒟.winPt_of_dist x (mem_nbhd_singleton.mp hy₁)
    rw [𝒟.touched_of_not_crosses hτ' hD' hcr, mem_singleton] at hc
    refine mem_filter.mpr ⟨hy₂, ?_⟩
    rw [hc]
    exact 𝒟.home_of_not_crosses hτ' hD' hcr h₁ h₂

theorem supportedOn_cellProj (τ : ℕ) (c : ℕ × ℕ) : SupportedOn (𝒟.cellSites τ c) (𝒟.cellProj τ c) :=
  (FreeCircuits.supportedOn_letterProj _ _).mono inter_subset_right

theorem mem_touched_of_mem_items {τ : ℕ} {c : ℕ × ℕ} {s : Fin n → Slot b S q} {x : Slot b S q}
    (hx : x ∈ 𝒟.items τ c s) : c ∈ 𝒟.touched τ (𝒟.pos x) := by
  simpa using (List.mem_filter.mp hx).2

/-- **The operator of a cell acts in the cell.** -/
theorem supportedOn_cellSeq {T τ : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (hτ : τ < shifts S) (c : ℕ × ℕ) (s : Fin n → Slot b S q) :
    SupportedOn (𝒟.cellSites τ c) (𝒟.cellSeq τ c s) := by
  refine (𝒟.supportedOn_cellProj τ c).mul (SupportedOn.list_prod fun A hA => ?_)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
  refine (𝒟.supportedOn_itemOp hX hD hτ (𝒟.mem_touched_of_mem_items (List.get_mem _ _))).mul ?_
  split_ifs
  · exact SupportedOn.one _
  · exact 𝒟.supportedOn_cellProj τ c

/-- The sites of the cells of a region for the translate `τ`. -/
def regionSites (h τ : ℕ) (ρ : ℕ × ℕ) : Finset (Site L) := (cellList h ρ).toFinset.biUnion (𝒟.cellSites τ)

theorem regionSites_subset_base {h τ : ℕ} (hτ : τ < shifts S) (ρ : ℕ × ℕ) :
    𝒟.regionSites h τ ρ ⊆ 𝒟.base h ρ :=
  fun y hy => mem_biUnion.mpr ⟨τ, mem_range.mpr hτ, hy⟩

/-- The operator of a region acts on the cells of the region for the translate of the slots. -/
theorem supportedOn_regionOp_cells {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (θ : ℝ) (h : ℕ) (ρ : ℕ × ℕ) (s : Fin n → Slot b S q) :
    SupportedOn (𝒟.regionSites h (𝒟.tr s) ρ) (𝒟.regionOp θ h ρ s) := by
  refine SupportedOn.smul _ (SupportedOn.list_prod fun A hA => ?_)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hA
  exact (𝒟.supportedOn_cellSeq hX hD (𝒟.tr_lt s) c s).mono
    (subset_biUnion_of_mem _ (List.mem_toFinset.mpr hc))

/-- **The operator of a region acts on the data of the region.** -/
theorem supportedOn_regionOp {T : ℕ} (hX : 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py))
    (hD : shifts S * stride S ≤ 𝒟.D) (θ : ℝ) (h : ℕ) (ρ : ℕ × ℕ) (s : Fin n → Slot b S q) :
    SupportedOn (𝒟.base h ρ) (𝒟.regionOp θ h ρ s) :=
  (𝒟.supportedOn_regionOp_cells hX hD θ h ρ s).mono (𝒟.regionSites_subset_base (𝒟.tr_lt s) ρ)

end Setup
end Exec
end GibbsDepth
