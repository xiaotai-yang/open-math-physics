import GibbsDepth.MeshLocality
import GibbsDepth.LinkedAmplitude
import GibbsDepth.OrderOnSpins

/-!
# Tools for the relative order at a corridor

This file prepares `CorridorOrder.lean`: the gate at the two cut lines of a corridor, and the scalars.

**The gate at a corridor.** Let `e` be an edge between two opened disks.
* `SeamScales.ecutGate`: the right ratio `t.cg H exc ξ e` for the cut along the two cut lines of `e`, as a
  gate. `SeamScales.ecutGates` is the list of its local gates, and `SeamScales.lcutGate` is the gate for one
  designated line.
* `SeamScales.ecutGate_eq_mul`: the gate is the product of the gates at the lines `4` and `1`. They act in the
  squares `side1 e` and `side2 e`, see `sq_of_mem_lineZone`, and in the corridor only in the outer eighths of
  the chambers, see `chamber_of_mem_lineZone`. The inner chambers are free, `disjoint_lineZone_inner`.
* `CorridorOrder.supp_ecutGates_cases`: every local gate acts near the kept terms that cross one of the two
  cut lines, or in one of the end regions of these lines. `CorridorOrder.tameList_cutLines`: so a list that is
  tame along all curves and lines near the two disks is also tame along the two cut lines alone. This is
  necessary for the locality in the middle of the corridor. A closed curve of gates through a large start
  would destroy it, see `MeshLocality.lean`.
* `CorridorOrder.ecutGate_costLE`: the gate costs `O((1 + b) m)`, where `m` is the pitch of the mesh.

**The scalars.** `CorridorOrder.Sizes C₀ b s m` contains the conditions `log s ≥ C₀ (1 + b)`, `s ≤ m` and
`log m ≤ s ^ (1 / 8)`. Then `s ^ (1 / 4)` is much larger than `log m`. So with the time `s ^ (1 / 4)` all
errors are smaller than any given power of `m`, see `Sizes.time`, `Sizes.error_le` and `Sizes.order_le`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open Assembly OrientedBase Schedule

/-! ### The gates at the two cut lines of a corridor -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
  (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n)

/-- **The gate at a corridor**: the right ratio `t.cg H exc ξ e` for the cut along its two cut lines. -/
def ecutGate : Gate (Site L) q :=
  (t.rightRule exc ξ).ratioGate ((t.ops exc ξ H).cut (A.ecut exc ξ e)) (t.ops exc ξ H) (A.ecut exc ξ e)
    fun _ h => Ops.cut_of_notMem h

/-- The gate at one designated line `j` of the edge `e`: the right ratio for the cut along this line. -/
def lcutGate (j : Fin 6) : Gate (Site L) q :=
  (t.rightRule exc ξ).ratioGate ((t.ops exc ξ H).cut (A.lcut exc ξ e j)) (t.ops exc ξ H) (A.lcut exc ξ e j)
    fun _ h => Ops.cut_of_notMem h

/-- **The gate at a corridor as a list of local gates**, those of the reached anchors. -/
def ecutGates : List (Gate (Site L) q) :=
  (t.rightRule exc ξ).ratioList ((t.ops exc ξ H).cut (A.ecut exc ξ e)) (t.ops exc ξ H) (A.ecut exc ξ e)

theorem ecutGate_op : (t.ecutGate H exc ξ e).op = t.cg H exc ξ e := rfl

/-- The product of the list is the gate at the corridor. -/
theorem gprod_ecutGates : gprod (t.ecutGates H exc ξ e) = (t.ecutGate H exc ξ e).op ∧
    ginv (t.ecutGates H exc ξ e) = (t.ecutGate H exc ξ e).inv :=
  GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {j : Fin 6}
  {x : Site L}

theorem supp_lcutGate (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (j : Fin 6) :
    (t.lcutGate H exc ξ e j).supp ⊆ t.lineZone ξ e j := (t.zone_lcut h₁ h₂ j).2

theorem supp_ecutGate (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    (t.ecutGate H exc ξ e).supp ⊆ t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 := (t.zone_ecut ξ h₁ h₂ _ (by simp)).1

theorem supp_of_mem_ecutGates (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) {g : Gate (Site L) q}
    (hg : g ∈ t.ecutGates H exc ξ e) : g.supp ⊆ t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 :=
  (LinkedAmplitude.supp_subset_of_mem_ratioList hg).trans (t.zone_ecut ξ h₁ h₂ _ (by simp)).1

/-- **The gate at a corridor is a product of two gates**, one for each cut line. The first factor lies on the
side of the square `side1 e`, the second one on the side of `side2 e`. -/
theorem ecutGate_eq_mul (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) : (t.ecutGate H exc ξ e).op =
    (t.lcutGate H exc ξ e 4).op * (t.lcutGate H exc ξ e 1).op := by
  have h := GateRule.ratio_cut_union (R := t.rightRule exc ξ) (k := t.ops exc ξ H) (C₁ := A.lcut exc ξ e 4)
    (C₂ := A.lcut exc ξ e 1) (t.notMem_reach_lcut h₁ h₂ h₁ h₂ (by simp)).2
  rw [union_comm] at h
  exact h

/-- The two gates have disjoint supports. -/
theorem disjoint_lcutGate (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    Disjoint (t.lcutGate H exc ξ e 4).supp (t.lcutGate H exc ξ e 1).supp :=
  (t.disjoint_lineZone ξ (by simp)).mono (supp_lcutGate h₁ h₂ 4) (supp_lcutGate h₁ h₂ 1)

/-- **The squares of the zones of the cut lines.** The zone of the line `4` lies in the square `side1 e`, and
the zone of the line `1` lies in the square `side2 e`. -/
theorem sq_of_mem_lineZone (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) :
    (∀ x ∈ t.lineZone ξ e 4, A.sq x = side1 e) ∧ ∀ x ∈ t.lineZone ξ e 1, A.sq x = side2 e := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have l₁ := linePos_near e 1
  have l₄ := linePos_near e 4
  simp only [lineTarget, Matrix.cons_val] at l₁ l₄
  constructor <;> intro x hx
  · obtain ⟨h₁, h₂, -⟩ := mem_markStrip.mp (t.lineZone_subset_strip ξ e 4 hx)
    rw [← linePos_eq] at h₂
    refine sq_eq_side1_iff.mpr ⟨h₁, col_of_nonneg ?_ ?_⟩
    · change 0 ≤ A.tr e x; omega
    · change A.tr e x < A.m; omega
  · obtain ⟨h₁, h₂, -⟩ := mem_markStrip.mp (t.lineZone_subset_strip ξ e 1 hx)
    rw [← linePos_eq] at h₂
    refine sq_eq_side2_iff.mpr ⟨h₁, col_of_neg ?_ ?_⟩
    · change A.tr e x < 0; omega
    · change -(A.m : ℤ) ≤ A.tr e x; omega

/-- **The zones of the cut lines meet the corridor only in the outer eighths of the chambers.** -/
theorem chamber_of_mem_lineZone (hx : x ∈ A.corr e) : (x ∈ t.lineZone ξ e 1 → A.chamber e x < A.numCh / 8) ∧
    (x ∈ t.lineZone ξ e 4 → A.numCh ≤ A.chamber e x + A.numCh / 8) := by
  have h₀ := A.toDiskLengths.scales
  have h := outer_of_near hx
  constructor <;> intro hz
  · have h₂ := (mem_markStrip.mp (t.lineZone_subset_strip ξ e 1 hz)).2.1
    rw [← linePos_eq] at h₂
    exact h.1 (by omega)
  · have h₂ := (mem_markStrip.mp (t.lineZone_subset_strip ξ e 4 hz)).2.1
    rw [← linePos_eq] at h₂
    exact h.2 (by omega)

/-- The zones of the cut lines miss the inner chambers. -/
theorem disjoint_lineZone_inner (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) :
    Disjoint (t.lineZone ξ e 1 ∪ t.lineZone ξ e 4) (A.innerCorr e (A.numCh / 16)) :=
  disjoint_union_left.mpr ⟨(disjoint_strip_innerCorr e e 1).mono_left (t.lineZone_subset_strip ξ e 1),
    (disjoint_strip_innerCorr e e 4).mono_left (t.lineZone_subset_strip ξ e 4)⟩

end Facts

end SeamScales

/-! ### The gates at one line act near the line or in its end regions -/

namespace CorridorOrder
open RingData DiskData RingGeometry MeshData MeshAmplitude SeamScales

section Reach
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {j : Fin 6}
  {Z : Finset (Site L)} {v : Vtx A.n} {l : Fin 4 × Fin 6}

/-- The terms of the cut along a line are the kept terms that cross this line. -/
theorem mem_lcut_iff : Z ∈ A.lcut exc ξ e j ↔ Z ∈ A.crossTerms exc ξ ∅ {(e, j)} := by
  rw [mem_mcut, mem_crossTerms]
  simp only [notMem_empty, false_and, exists_false, false_or, mem_singleton, exists_eq_left, crossesLine_iff]

/-- The balls at the seams at the curves do not meet the end regions of the lines. -/
theorem disjoint_curve_lineEnd (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (hZ : Z ∈ A.curve exc)
    (v' : Vtx A.n) (l : Fin 4 × Fin 6) : Disjoint (thicken Z t.lb) (t.lineEnd ξ v' l) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  obtain ⟨h₂, v, hv, hc⟩ := mem_curve.mp hZ
  have hd := (G.mem_order.mp h₂).2
  refine disjoint_left.mpr fun x hx h => ?_
  obtain ⟨y, hy, h₃⟩ := mem_thicken.mp hx
  have h₄ : A.r + A.D / 2 ≤ (A.dsk v).rho y + A.u ∧ (A.dsk v).rho y ≤ A.r + A.D / 2 + A.u :=
    rho_of_cross_cbox hd hc.1 hc.2 hy
  have h₅ := (A.dsk v).toRingData.rho_le_add x y
  have h₆ := (A.dsk v).toRingData.rho_le_add' x y
  have h₇ := supDist_le_dist x y
  have h₈ := (markEnd_spec (central_labAt A l.2) h).2.1
  have e : v = v' := vtx_unique (x := x) (by omega) (by omega)
  subst e
  omega

/-- A nonempty set that lies near two designated lines determines the line. -/
theorem line_unique {X : Finset (Site L)} {e' : Edg A.n} {j' : Fin 6} (hX : X.Nonempty)
    (h : X ⊆ A.strip e j (A.D₁ / 50)) (h' : X ⊆ A.strip e' j' (A.D₁ / 50)) : e' = e ∧ j' = j := by
  by_contra hne
  obtain ⟨x, hx⟩ := hX
  exact disjoint_left.mp (strip_disjoint (by omega) (by omega) fun h₁ => hne
    ⟨((Prod.ext_iff.mp h₁).1).symm, ((Prod.ext_iff.mp h₁).2).symm⟩) (h hx) (h' hx)

/-- **The regions of the anchors that are reached from the cut along one line.** Such a region lies near the
kept terms that cross this line, or it is an end region of the line. -/
theorem region_of_mem_reach (t : SeamScales A) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    (hZ : Z ∈ (t.rightRule (q := q) exc ξ).reach (A.lcut exc ξ e j)) :
    (t.rightRule (q := q) exc ξ).Ω Z ⊆ A.lineSites exc ξ ∅ {(e, j)} (1600 * G.M ^ 2) ∨
      ∃ v ∉ exc, ∃ l, edgeAt v l.1 = e ∧ l.2 = j ∧ (t.rightRule (q := q) exc ξ).Ω Z = t.lineEnd ξ v l := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := t.scales
  have hp : 1 ≤ G.p := by have := A.im_lt; omega
  set T := t.seams exc ξ with hT
  set C := A.lcut exc ξ e j with hC
  set Λ₀ := (G.tiltRule (q := q)).toLayout with hΛ₀
  set Λ₁ := T.seamLayout with hΛ₁
  set Ω := t.region exc ξ with hΩ
  set W := (Λ₀.sub T.Old).zone C with hW
  set U := nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) with hU
  have e₁ : 769 * G.M ^ 2 * G.s = 769 * (G.M ^ 2 * G.s) := by ring
  have e₂ : 1600 * G.M ^ 2 * G.s = 1600 * (G.M ^ 2 * G.s) := by ring
  have hCn : ∀ Z ∈ C, Z.Nonempty ∧ Z ⊆ A.nearMark e (A.labAt j) ρ₀ := fun Z hZ =>
    ⟨nonempty_of_mem_mcut hZ, (subset_nearMark_of_mem h₁ h₂ (central_labAt A j) hZ).2⟩
  have hWU : W ⊆ U := ((Λ₀.sub_subset T.Old).1 C).trans
    (G.zone_subset (q := q) (C := C) (fun Z hZ => (G.mem_order.mp (mem_order_of_mem_mcut hZ)).1) rapid_A).2
  have hUW : U ⊆ A.lineSites exc ξ ∅ {(e, j)} (1600 * G.M ^ 2) :=
    nbhd_subset_lineSites (fun Z hZ => mem_lcut_iff.mp hZ) (by omega)
  -- the two parts of the reached anchors
  have hZ' : Z ∈ (Λ₀.sub T.Old).reach C ++ T.reachSeams Λ₁ C W := by
    rw [hW, ← Seams.reach_glue]; exact hZ
  rcases List.mem_append.mp hZ' with hZ' | hZ'
  · -- the anchors of the base
    left
    have h₃ := (mem_sub_order.mp (Layout.mem_order_of_mem_reach hZ')).2.2
    have h₄ : (t.rightRule (q := q) exc ξ).Ω Z = Λ₀.Ω Z := if_neg h₃
    rw [h₄]
    exact ((Layout.region_subset_zone hZ').trans hWU).trans hUW
  -- the seams
  have hs : Z ∈ T.seams := (reached_sublist _ _ _ _).subset hZ'
  have h₃ : (t.rightRule (q := q) exc ξ).Ω Z = Ω Z := if_pos hs
  rw [h₃]
  obtain ⟨ho, hk⟩ := mem_seams.mp hs
  have hd := (G.mem_order.mp ho).2
  have hne : Z.Nonempty := G.nonempty_of_lev_pos (G.mem_order.mp ho).1
  have hself : Z ⊆ Ω Z := subset_region hd
  have hstrip : Ω Z ⊆ A.strip e j (A.D₁ / 50) := by
    have h₄ : Ω Z ⊆ suppUnion Ω (T.reachSeams Λ₁ C W) := subset_suppUnion hZ'
    refine h₄.trans ((suppUnion_reachSeams_subset hCn ?_).trans (t.lineZone_subset_strip ξ e j))
    exact (hWU.trans (nbhd_mono (biUnion_subset.mpr fun Z hZ => (hCn Z hZ).2) le_rfl)).trans
      (nbhd_nearMark (central_labAt A j) (by omega))
  -- a term at a designated line of a disk
  have hupper : ∀ {Y}, Y ∈ t.upper exc ξ → Y ⊆ A.strip e j (A.D₁ / 50) → Y ∈ C := fun {Y} hY hYs => by
    obtain ⟨h₄, v, hv, l, h₅⟩ := mem_upper.mp hY
    have hd := (G.mem_order.mp h₄).2
    have hr := disjoint_removed_of_subset_used (outer_subset_used hd h₅.2.1 (h₅.1.trans (cbox_subset v)))
    have h₆ := nearMark_of_crosses (central_labAt A l.2) hd hv (h₅.1.trans (cbox_subset v)) h₅.2.1 h₅.2.2.1
    obtain ⟨h₇, h₈⟩ := line_unique h₅.2.1.nonempty hYs (h₆.trans ((nearMark_subset_markStrip (by omega)).trans
      (markStrip_mono (by omega))))
    refine mem_mcut.mpr
      ⟨hd, (kept_iff_isOuter hv h₅.2.1.nonempty (h₅.1.trans (cbox_subset v))).mpr h₅.2.1, ?_⟩
    rw [← h₇, ← h₈]
    exact (crossesMark_edgeAt_iff (central_labAt A l.2) hd hr (h₅.1.trans (cbox_subset v))).mpr h₅.2.2.1
  have hball : ∀ Y ∈ C, thicken Y t.lb ⊆ U := fun Y hY => by
    rw [hU, LineLists.nbhd_eq_thicken]
    exact thicken_mono (subset_biUnion_of_mem id hY) (by omega)
  rcases hk with hk | hk | hk
  · left
    have h₄ := hupper (mem_upper.mpr ⟨ho, hk⟩) (hself.trans hstrip)
    rw [hΩ, region_of_not_lower (not_lower_of_upper hd hk)]
    exact (hball Z h₄).trans hUW
  · right
    obtain ⟨v, hv, l, h₄⟩ := hk
    have h₅ : Ω Z = t.lineEnd ξ v l := region_of_lower hd hv h₄
    obtain ⟨h₆, h₇⟩ := line_unique (hne.mono hself) hstrip (h₅ ▸ t.lineEnd_subset_strip ξ v l)
    exact ⟨v, hv, l, h₆, h₇, h₅⟩
  · left
    -- the seams at the curves are reached along a chain that starts near the crossing terms
    set D : Finset (Site L) → Prop := Λ₁.Affected C with hD
    have h₄ : Z ∈ reached Ω D ((t.upper exc ξ ++ t.lower exc ξ) ++ A.curve exc) W := by
      rw [List.append_assoc]; exact hZ'
    rw [reached_append] at h₄
    have hZc : Z ∈ A.curve exc := mem_curve.mpr ⟨ho, hk⟩
    have h₅ := (List.mem_append.mp h₄).resolve_left fun h => by
      rcases List.mem_append.mp ((reached_sublist _ _ _ _).subset h) with h | h
      · exact not_upper_of_curve hd hk (mem_upper.mp h).2
      · exact not_lower_of_curve hd hk (mem_lower.mp h).2
    have hmeet : ∀ Y ∈ A.curve exc, D Y ∨ ¬ Disjoint (Ω Y) (W ∪ suppUnion Ω
        (reached Ω D (t.upper exc ξ ++ t.lower exc ξ) W)) → ¬ Disjoint (Ω Y) U := fun Y hY h => by
      have hYc := (mem_curve.mp hY).2
      have hYd := (G.mem_order.mp (mem_curve.mp hY).1).2
      rcases h with ⟨c, hc, hcY⟩ | h
      · obtain ⟨y, hy⟩ := (hCn c hc).1
        have h₆ : c ⊆ Ω Y := (mem_filter.mp hcY).2
        exact not_disjoint_iff.mpr ⟨y, h₆ hy, hball c hc (subset_thicken _ _ hy)⟩
      · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
        refine not_disjoint_iff.mpr ⟨x, hx, ?_⟩
        rcases mem_union.mp hx' with hx' | hx'
        · exact hWU hx'
        obtain ⟨X, hX, hxX⟩ := mem_suppUnion.mp hx'
        -- the regions of the seams at the line
        have hXs : Ω X ⊆ A.strip e j (A.D₁ / 50) := by
          have h₆ : X ∈ T.reachSeams Λ₁ C W := by
            change X ∈ reached Ω D (t.upper exc ξ ++ (t.lower exc ξ ++ A.curve exc)) W
            rw [← List.append_assoc, reached_append]
            exact List.mem_append_left _ hX
          have h₇ : Ω X ⊆ suppUnion Ω (T.reachSeams Λ₁ C W) := subset_suppUnion h₆
          refine h₇.trans ((suppUnion_reachSeams_subset hCn ?_).trans (t.lineZone_subset_strip ξ e j))
          exact (hWU.trans (nbhd_mono (biUnion_subset.mpr fun Z hZ => (hCn Z hZ).2) le_rfl)).trans
            (nbhd_nearMark (central_labAt A j) (by omega))
        rcases List.mem_append.mp ((reached_sublist _ _ _ _).subset hX) with hX | hX
        · have hXd := (G.mem_order.mp (mem_upper.mp hX).1).2
          have h₆ := hupper hX ((subset_region hXd).trans hXs)
          rw [hΩ, region_of_not_lower (not_lower_of_upper hXd (mem_upper.mp hX).2)] at hxX
          exact hball X h₆ hxX
        · obtain ⟨h₆, v, hv, l, h₇⟩ := mem_lower.mp hX
          rw [hΩ, region_of_lower (G.mem_order.mp h₆).2 hv h₇] at hxX
          rw [hΩ, region_of_not_lower (not_lower_of_curve hYd hYc)] at hx
          exact absurd hxX (disjoint_left.mp (disjoint_curve_lineEnd t ξ hY v l) hx)
    have h₆ : Ω Z ⊆ thicken U (768 * G.side 1) := (subset_suppUnion h₅).trans
      ((suppUnion_reached_subset_of_meet _ hmeet).trans (suppUnion_reached_subset_thicken G hp
        (l := A.curve exc) List.filter_sublist (fun Y hY => region_subset_zone hY) U))
    refine h₆.trans ?_
    rw [hU, LineLists.nbhd_eq_thicken, LineLists.thicken_thicken]
    exact thicken_mono (biUnion_subset_biUnion_of_subset_left _ fun Z hZ => mem_lcut_iff.mp hZ) (by omega)

/-- **The gates at a corridor act near the two cut lines or in their end regions.** Here the neighborhood of
the lines contains only sites near kept terms that cross these lines, so it stays away from the inside of the
corridor. -/
theorem supp_ecutGates_cases (t : SeamScales A) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) {g : Gate (Site L) q} (hg : g ∈ t.ecutGates H exc ξ e) :
    g.supp ⊆ A.lineSites exc ξ ∅ {(e, 1), (e, 4)} (1600 * G.M ^ 2) ∨
      ∃ v ∉ exc, ∃ l, (edgeAt v l.1, l.2) ∈ ({(e, 1), (e, 4)} : Finset (Edg A.n × Fin 6)) ∧
        g.supp ⊆ t.lineEnd ξ v l := by
  obtain ⟨Z, hZ, hgZ, -⟩ := GateRule.of_mem_ratioList (c' := fun a => ((t.rightRule exc ξ).gate _ a).size)
    (c := fun a => ((t.rightRule exc ξ).gate _ a).size) (fun a _ => Gate.costLE_size _)
    (fun a _ => Gate.costLE_size _) hg
  have key : ∀ j : Fin 6, (e, j) ∈ ({(e, 1), (e, 4)} : Finset (Edg A.n × Fin 6)) →
      Z ∈ (t.rightRule (q := q) exc ξ).reach (A.lcut exc ξ e j) →
      g.supp ⊆ A.lineSites exc ξ ∅ {(e, 1), (e, 4)} (1600 * G.M ^ 2) ∨
        ∃ v ∉ exc, ∃ l, (edgeAt v l.1, l.2) ∈ ({(e, 1), (e, 4)} : Finset (Edg A.n × Fin 6)) ∧
          g.supp ⊆ t.lineEnd ξ v l := fun j hj hZ => by
    rcases region_of_mem_reach t h₁ h₂ hZ with h | ⟨v, hv, l, h₃, h₄, h⟩
    · exact .inl ((hgZ.trans h).trans (lineSites_mono Subset.rfl (singleton_subset_iff.mpr hj) le_rfl))
    · exact .inr ⟨v, hv, l, by rw [h₃, h₄]; exact hj, h ▸ hgZ⟩
  rcases Layout.mem_reach_union.mp hZ with hZ | hZ
  · exact key 1 (by simp) hZ
  · exact key 4 (by simp) hZ

end Reach

end CorridorOrder

/-! ### The gates at a corridor as a tame list along its two cut lines -/

/-- **The two cut lines of the edge `e`**, in the form of the index sets of `MeshLocality.lean`. -/
abbrev MeshData.cutLines {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) (e : Edg A.n) :
    Finset (Edg A.n × Fin 6) := {(e, 1), (e, 4)}

namespace CorridorOrder
open RingData DiskData RingGeometry MeshData MeshAmplitude SeamScales MeshLocality

section Tame
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {j : Fin 6}
  {J : Type*} {γ : Finset (Site L)} {F : J → Finset (Site L)} {Tm R : ℕ} {K : ℝ}

/-- The gates of the right rule have nonempty supports. -/
theorem supp_gate_nonempty (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (k : (t.seams exc ξ).full.Ops q) {Z : Finset (Site L)} (hZ : Z ∈ (t.seams exc ξ).full.order) :
    ((t.rightRule exc ξ).gate k Z).supp.Nonempty := by
  have h₁ : Z ∈ G.order := by
    rcases Seams.mem_full_order.mp hZ with h | h
    · exact h.1
    · exact (mem_seams.mp h).1
  obtain ⟨x, hx⟩ := G.nonempty_of_lev_pos (G.mem_order.mp h₁).1
  refine ⟨x, ?_⟩
  by_cases hs : Z ∈ (t.seams exc ξ).seams
  · rw [rightRule, Seams.right, Seams.glue_gate_seam hs]
    exact mem_union_right _ hx
  · rw [rightRule, Seams.right, Seams.glue_gate_base hs]
    exact mem_union_left _ (mem_union_right _ hx)

theorem supp_ecutGates_nonempty (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (e : Edg A.n) {g : Gate (Site L) q} (hg : g ∈ t.ecutGates H exc ξ e) :
    g.supp.Nonempty := by
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp h
    exact supp_gate_nonempty t exc ξ _ (Layout.mem_order_of_mem_reach (List.mem_reverse.mp hZ))
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp h
    exact supp_gate_nonempty t exc ξ _ (Layout.mem_order_of_mem_reach hZ)

/-- **The gates at a corridor act along its two cut lines only.** Let the list of these gates be tame along
any curves and lines, for example along those of the two disks at the edge. If the end regions of the two cut
lines belong to the end regions of the list, then the list is tame along the two cut lines. -/
theorem tameList_cutLines (h : TameList γ F Tm G.s (t.ecutGates H exc ξ e) R K) (h₁ : e.1 ∉ exc)
    (h₂ : tip e ∉ exc)
    (hF : ∀ v ∉ exc, ∀ l, (edgeAt v l.1, l.2) ∈ A.cutLines e → ∃ i, t.lineEnd ξ v l ⊆ F i) :
    TameList (A.lineSites exc ξ ∅ (A.cutLines e) (1600 * G.M ^ 2)) F Tm G.s (t.ecutGates H exc ξ e) R K :=
  { h with
    supp := fun g hg => (supp_ecutGates_cases t H ξ h₁ h₂ hg).imp_right fun ⟨v, hv, l, hl, hgl⟩ => by
      obtain ⟨i, hi⟩ := hF v hv l hl
      exact ⟨i, hgl.trans hi⟩ }

/-- **The cost of the gate at a corridor.** The cut lines have length `O(m)`, so the logarithmic cost of the
gate is `O(K m)`, where `K` is the cost of the local gates per unit length. -/
theorem ecutGate_costLE (h : TameList γ F Tm G.s (t.ecutGates H exc ξ e) R K) (h₁ : e.1 ∉ exc)
    (h₂ : tip e ∉ exc) : (t.ecutGate H exc ξ e).CostLE (3 * K * A.m) := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hs := G.s_le_side 0
  have h₃ : ((t.ecutGates H exc ξ e).map logCost).sum ≤ 3 * K * A.m := by
    rw [← LineLists.costOn_eq_sum (S := Gate.supp) (A := A.corr e ∪ A.band e) fun g hg => ?_]
    · refine (h.cost _ _ (corr_diamLE A e)).trans ?_
      have h₄ : (((2 * A.m : ℕ) : ℝ) + G.s) ≤ 3 * A.m := by
        exact_mod_cast (by omega : 2 * A.m + G.s ≤ 3 * A.m)
      calc K * (((2 * A.m : ℕ) : ℝ) + G.s) ≤ K * (3 * A.m) := mul_le_mul_of_nonneg_left h₄ h.nonneg
        _ = _ := by ring
    · obtain ⟨x, hx⟩ := supp_ecutGates_nonempty t H exc ξ e hg
      exact not_disjoint_iff.mpr ⟨x, hx, mem_union_right _
        (t.lineZone_subset_band ξ e (supp_of_mem_ecutGates h₁ h₂ hg hx))⟩
  obtain ⟨h₄, h₅⟩ := LineLists.norm_le_exp_sum _ h₃
  rw [(t.gprod_ecutGates H exc ξ e).1] at h₄
  rw [(t.gprod_ecutGates H exc ξ e).2] at h₅
  exact ⟨h₄, h₅⟩

end Tame

end CorridorOrder

/-! ### The scalars -/

namespace CorridorOrder

/-- The exponential function beats every power. -/
theorem exists_pow_le_exp (k : ℕ) (c : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, C ≤ x → c * x ^ k ≤ Real.exp x := by
  refine ⟨max 1 (|c| * (k + 1).factorial), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hf : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine le_trans ?_ (Real.pow_div_factorial_le_exp x (by linarith) (k + 1))
  rw [le_div_iff₀ hf]
  calc c * x ^ k * (k + 1).factorial ≤ |c| * x ^ k * (k + 1).factorial := by gcongr; exact le_abs_self c
    _ = |c| * (k + 1).factorial * x ^ k := by ring
    _ ≤ x * x ^ k := by gcongr; exact (le_max_right _ _).trans hx
    _ = x ^ (k + 1) := by ring

/-- **The sizes.** The cell size `s` is large, `log s ≥ C₀ (1 + b)`, and the pitch `m ≥ s` of the mesh
satisfies `log m ≤ s ^ (1 / 8)`. -/
structure Sizes (C₀ b : ℝ) (s m : ℕ) : Prop where
  b_nonneg : 0 ≤ b
  s_pos : 0 < s
  s_le : s ≤ m
  const : 128 ≤ C₀
  cells : C₀ * (1 + b) ≤ Real.log s
  pitch : Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ)

/-- Roots of `s` as exponentials. -/
theorem rpow_eq_exp {s : ℝ} (hs : 0 < s) (t : ℝ) : s ^ t = Real.exp (t * Real.log s) := by
  rw [Real.rpow_def_of_pos hs, mul_comm]

namespace Sizes
variable {C₀ b κ₀ : ℝ} {s m : ℕ} (h : Sizes C₀ b s m)
include h

theorem basic : (0 : ℝ) < s ∧ (0 : ℝ) < m ∧ (s : ℝ) ≤ m ∧ C₀ ≤ Real.log s ∧ 1 + b ≤ Real.log s ∧
    Real.log s ≤ s ∧ C₀ ≤ m ∧ 1 ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h.s_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  have hsm : (s : ℝ) ≤ m := by exact_mod_cast h.s_le
  have hb := h.b_nonneg
  have h9 := h.const
  have hC : C₀ ≤ Real.log s := (le_mul_of_one_le_right (by linarith) (by linarith)).trans h.cells
  have hy : 1 + b ≤ Real.log s := (le_mul_of_one_le_left (by linarith) (by linarith)).trans h.cells
  have hxs : Real.log s ≤ s := Real.log_le_self hs0.le
  exact ⟨hs0, hs0.trans_le hsm, hsm, hC, hy, hxs, by linarith, Real.one_le_rpow hs1 (by norm_num)⟩

/-- The roots of `s` are large. -/
theorem roots : C₀ * (s : ℝ) ^ (1 / 8 : ℝ) ≤ (s : ℝ) ^ (1 / 4 : ℝ) ∧ 3 * (s : ℝ) ^ (1 / 4 : ℝ) ≤ s ∧
    (s : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨hs0, -, -, hC, -⟩ := h.basic
  have h9 := h.const
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  set x := Real.log s with hx
  have h₁ : C₀ ≤ Real.exp (x / 8) := by
    have h₂ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 8 by linarith)
    have h₃ : 128 * C₀ ≤ x * x := mul_le_mul (h9.trans hC) hC (by linarith) (by linarith)
    linarith
  have e₁ : (s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (x / 8) := by rw [rpow_eq_exp hs0]; congr 1; ring
  have e₂ : (s : ℝ) ^ (1 / 4 : ℝ) = Real.exp (x / 8) * Real.exp (x / 8) := by
    rw [rpow_eq_exp hs0, ← Real.exp_add]; congr 1; ring
  have e₃ : (s : ℝ) = Real.exp (3 * x / 4) * (Real.exp (x / 8) * Real.exp (x / 8)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hs0]
    congr 1; ring
  refine ⟨?_, ?_, Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)⟩
  · rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  · rw [e₂]
    conv_rhs => rw [e₃]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [Real.add_one_le_exp (3 * x / 4)]

/-- Powers of `m` with bounded exponents are small compared with `exp (s ^ (1 / 4))`. -/
theorem rpow_le {t : ℝ} (ht : t ≤ C₀) : (m : ℝ) ^ t ≤ Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) ∧
    Real.exp (-(s : ℝ) ^ (1 / 4 : ℝ)) ≤ (m : ℝ) ^ (-t) := by
  obtain ⟨hs0, hm0, hsm, hC, -⟩ := h.basic
  have h9 := h.const
  have hl0 : 0 ≤ Real.log m := by
    have := Real.log_le_log hs0 hsm
    linarith
  have h₁ : Real.log m * t ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.log m * t ≤ Real.log m * C₀ := mul_le_mul_of_nonneg_left ht hl0
      _ ≤ (s : ℝ) ^ (1 / 8 : ℝ) * C₀ := mul_le_mul_of_nonneg_right h.pitch (by linarith)
      _ = C₀ * (s : ℝ) ^ (1 / 8 : ℝ) := mul_comm _ _
      _ ≤ _ := h.roots.1
  rw [Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hm0]
  exact ⟨Real.exp_le_exp.mpr h₁, Real.exp_le_exp.mpr (by linarith)⟩

theorem mono {t t' : ℝ} (ht : t ≤ t') : (m : ℝ) ^ t ≤ (m : ℝ) ^ t' := by
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := h.basic
  have h9 := h.const
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) ht

theorem cube {t : ℝ} (ht : 3 ≤ t) : (m : ℝ) * m * m = (m : ℝ) ^ (3 : ℝ) ∧ (m : ℝ) * m * m ≤ (m : ℝ) ^ t ∧
    (m : ℝ) * m * m ≤ Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) := by
  have h9 := h.const
  have e : (m : ℝ) * m * m = (m : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  exact ⟨e, e.trans_le (h.mono ht), e.trans_le (h.rpow_le (by linarith)).1⟩

theorem cost_le (hκ₀ : 0 ≤ κ₀) (hκ : 24 * κ₀ ≤ C₀) : 0 ≤ κ₀ * (1 + b) * m ∧
    24 * (κ₀ * (1 + b)) * m ≤ (m : ℝ) * m * m := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, -⟩ := h.basic
  have hb := h.b_nonneg
  have h₅ : 24 * κ₀ ≤ m := by linarith
  have h₆ : 1 + b ≤ m := by linarith
  refine ⟨by positivity, ?_⟩
  calc 24 * (κ₀ * (1 + b)) * m = 24 * κ₀ * (1 + b) * m := by ring
    _ ≤ m * m * m := by gcongr

/-- The time `s ^ (1 / 4)` in Proposition 9. -/
theorem time (hκ₀ : 0 ≤ κ₀) (hκ : 24 * κ₀ ≤ C₀) : 1 ≤ (s : ℝ) ^ (1 / 4 : ℝ) ∧
      (s : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) ^ (1 / 3 : ℝ) ∧
      4 * (3 * (κ₀ * (1 + b)) * m) ≤ Real.cosh ((s : ℝ) ^ (1 / 4 : ℝ)) ∧
      Real.exp (-s) * (s : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, hX1⟩ := h.basic
  have hcosh : Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) ≤ 2 * Real.cosh ((s : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(s : ℝ) ^ (1 / 4 : ℝ))]
  have h₄ := (h.cost_le hκ₀ hκ).2
  have h₅ := (h.cube (le_refl 3)).2.2
  refine ⟨hX1, h.roots.2.2, by linarith, ?_⟩
  have h₅ : 2 * (s : ℝ) ^ (1 / 4 : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ), h.roots.2.1]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- The number of sites. -/
theorem log_card_le {n : ℕ} (hn : n ≤ m * m) : Real.log (n + 2) ≤ s := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, hX1⟩ := h.basic
  have h9 := h.const
  have h₅ : ((n : ℝ) + 2) ≤ m * m * m := by
    have h₆ : (n : ℝ) ≤ m * m := by exact_mod_cast hn
    have h₇ : (9 : ℝ) ≤ m := by linarith
    nlinarith [mul_pos hm0 hm0]
  calc Real.log (n + 2) ≤ Real.log (m * m * m) := Real.log_le_log (by positivity) h₅
    _ ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact (h.cube (le_refl 3)).2.2
    _ ≤ s := by linarith [h.roots.2.1]

/-- The norms of the terms. -/
theorem norms_le {p₀ : ℝ} (hp₀ : 0 ≤ p₀) : (m : ℝ) * m * b + 8 * m * (m : ℝ) ^ p₀ ≤ (m : ℝ) ^ (p₀ + 4) := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, hX1⟩ := h.basic
  have h9 := h.const
  have hb := h.b_nonneg
  have e₁ : (m : ℝ) ^ (p₀ + 4) = m * (m : ℝ) ^ (p₀ + 3) := by
    rw [show p₀ + 4 = 1 + (p₀ + 3) by ring, Real.rpow_add hm0, Real.rpow_one]
  have e₂ : (m : ℝ) * m * b ≤ (m : ℝ) ^ (p₀ + 3) := by
    refine le_trans ?_ (h.cube (t := p₀ + 3) (by linarith)).2.1
    have : b ≤ m := by linarith
    gcongr
  have e₃ : (m : ℝ) * (m : ℝ) ^ p₀ ≤ (m : ℝ) ^ (p₀ + 3) := by
    have : (m : ℝ) * (m : ℝ) ^ p₀ = (m : ℝ) ^ (1 + p₀) := by rw [Real.rpow_add hm0, Real.rpow_one]
    rw [this]; exact h.mono (by linarith)
  have e₄ : 0 ≤ (m : ℝ) ^ (p₀ + 3) := (Real.rpow_pos_of_pos hm0 _).le
  calc (m : ℝ) * m * b + 8 * m * (m : ℝ) ^ p₀ ≤ 9 * (m : ℝ) ^ (p₀ + 3) := by linarith
    _ ≤ m * (m : ℝ) ^ (p₀ + 3) := mul_le_mul_of_nonneg_right (by linarith) e₄
    _ = _ := e₁.symm

/-- The errors for operators with norms at most a power of `m`. -/
theorem error_le {t c B : ℝ} (ht : t ≤ C₀) (hB : B ≤ 6 * (m : ℝ) ^ t) (hc : 0 < c) (hcC : 3 / c ≤ C₀) :
    B * Real.exp (-(c * s * Real.log s)) ≤ Real.exp (-s) := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, hX1⟩ := h.basic
  have h9 := h.const
  have h₅ : 3 ≤ c * Real.log s := by
    have : 3 / c ≤ Real.log s := by linarith
    rwa [div_le_iff₀' hc] at this
  have h₆ : 3 * (s : ℝ) ≤ c * s * Real.log s := by
    calc 3 * (s : ℝ) ≤ c * Real.log s * s := mul_le_mul_of_nonneg_right h₅ hs0.le
      _ = _ := by ring
  have h₇ : B ≤ 6 * Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) := hB.trans (by linarith [(h.rpow_le ht).1])
  have h₉ : (6 : ℝ) ≤ Real.exp 3 := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  calc B * Real.exp (-(c * s * Real.log s)) ≤ 6 * Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) *
        Real.exp (-(c * s * Real.log s)) := mul_le_mul_of_nonneg_right h₇ (Real.exp_pos _).le
    _ ≤ Real.exp 3 * Real.exp ((s : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(c * s * Real.log s)) := by gcongr
    _ = Real.exp (3 + (s : ℝ) ^ (1 / 4 : ℝ) + -(c * s * Real.log s)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.roots.2.1])

/-- **The total error** of the relative order at a corridor. -/
theorem order_le {a p₀ ε : ℝ} (ha : 0 ≤ a) (hp₀ : 0 ≤ p₀) (hκ₀ : 0 ≤ κ₀) (hκ : 24 * κ₀ ≤ C₀)
    (haC : a + 4 ≤ C₀) (hsC : 210 * (2 + 7 * slopeBound) ≤ C₀) (hε : ε ≤ (m : ℝ) ^ (-(a + 1))) :
    cutOrderErr (((m : ℝ) ^ (p₀ + 4)) ^ (-(a + 1))) ε (Real.exp (-s)) (3 * (κ₀ * (1 + b)) * m)
      ((s : ℝ) ^ (1 / 4 : ℝ)) ≤ (m : ℝ) ^ (-a) := by
  obtain ⟨hs0, hm0, hsm, hC, hy, hxs, hm, hX1⟩ := h.basic
  have hB := slopeBound_pos
  have hlarge := h.roots.2.1
  obtain ⟨hΛ0, hΛ⟩ := h.cost_le hκ₀ hκ
  set X := (s : ℝ) ^ (1 / 4 : ℝ) with hX
  set μ := (m : ℝ) ^ (-(a + 1)) with hμ
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hm0 _
  have eμ : (m : ℝ) ^ (-a) = m * μ := by
    rw [hμ, show -a = 1 + -(a + 1) by ring, Real.rpow_add hm0, Real.rpow_one]
  have f₁ : ((m : ℝ) ^ (p₀ + 4)) ^ (-(a + 1)) ≤ μ := by
    rw [← Real.rpow_mul hm0.le]
    refine h.mono ?_
    nlinarith
  have f₂ : Real.exp (-X) ≤ (m : ℝ) ^ (-(a + 4)) := (h.rpow_le haC).2
  have f₃ : Real.exp (-X) ≤ μ := f₂.trans (h.mono (by linarith))
  have f₄ : Real.exp (-s) * X ≤ μ := by
    have h₅ : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
    calc Real.exp (-s) * X ≤ Real.exp (-s) * Real.exp X := mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le
      _ = Real.exp (-s + X) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ μ := f₃
  have f₅ : 2 * (3 * (κ₀ * (1 + b)) * m) / Real.cosh X ≤ 2 * μ := by
    rw [div_le_iff₀ (Real.cosh_pos _)]
    have h₅ : (m : ℝ) * m * m = Real.exp X * ((m : ℝ) * m * m * Real.exp (-X)) := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h₆ : (m : ℝ) * m * m * Real.exp (-X) ≤ μ := by
      calc (m : ℝ) * m * m * Real.exp (-X) ≤ (m : ℝ) * m * m * (m : ℝ) ^ (-(a + 4)) :=
            mul_le_mul_of_nonneg_left f₂ (by positivity)
        _ = μ := by rw [(h.cube (le_refl 3)).1, ← Real.rpow_add hm0, hμ]; congr 1; ring
    have hcosh : Real.exp X ≤ 2 * Real.cosh X := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-X)]
    calc 2 * (3 * (κ₀ * (1 + b)) * m) ≤ m * m * m := by linarith
      _ = Real.exp X * ((m : ℝ) * m * m * Real.exp (-X)) := h₅
      _ ≤ Real.exp X * μ := mul_le_mul_of_nonneg_left h₆ (Real.exp_pos _).le
      _ ≤ 2 * Real.cosh X * μ := mul_le_mul_of_nonneg_right hcosh hμ0.le
      _ = _ := by ring
  have f₇ : cutMoveErr (Real.exp (-s)) (3 * (κ₀ * (1 + b)) * m) X ≤ 7 * slopeBound * μ := by
    unfold cutMoveErr
    calc slopeBound * (4 * (Real.exp (-s) * X) + 2 * (3 * (κ₀ * (1 + b)) * m) / Real.cosh X + Real.exp (-X))
        ≤ slopeBound * (4 * μ + 2 * μ + μ) := by gcongr
      _ = _ := by ring
  rw [cutOrderErr, eμ]
  calc _ ≤ 210 * (μ + μ + 7 * slopeBound * μ) := by gcongr
    _ = 210 * (2 + 7 * slopeBound) * μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsC.trans hm) hμ0.le

end Sizes

end CorridorOrder

end GibbsDepth
