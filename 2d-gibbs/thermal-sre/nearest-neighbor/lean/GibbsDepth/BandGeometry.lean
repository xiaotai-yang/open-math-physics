import GibbsDepth.MeshGeometry
import GibbsDepth.LineLists

/-!
# Bands around the disks, and numbers of cells near curves and lines

The first pass of Section 11.4 cuts the oriented base amplitude at the boundaries of all disks of the mesh.
This file contains the geometry of these cuts and of the linked operations of Proposition 10 near them, for
the mesh `A : MeshData G` with the disk `A.dsk v` at the junction `v`. The numbering is that of the
specification.

**1. Closed curves.** `MeshData.box v n` is the box about the junction `v` whose faces are the first
boundaries of cells at distance at least `n`. The boundary of the disk is the curve at the distance `r + D`,
and the curve `c` is the one at the distance `r + (D + 1) / 2`, see `disk_eq_box` and `cbox_eq_box`. A set `Z`
crosses the curve, `CrossesBox v n Z`, if it meets the box and is not contained in it. Most results need
`2 n ≤ 3 r`. This holds for `n ≤ r + 2 D`, see `two_mul_le_of_le`.
* `mem_box_congr`: no cell is cut. `lev_pos_of_cross_box`: so the crossing terms are restored terms.
* `rho_of_cross_box`: the crossing terms are at distance `n` from the center, up to `side 0 + ρ₀ + 1`.
* `box_subset_box`, `le_dist_of_box`, `thicken_box_subset`: the boxes are increasing, with margins.
* `sq_mem_around_of_mem_box`, `diamLE_box`, `dist_box_box`: the boxes lie in the four squares around their
  junction, their diameter is at most `m`, and boxes about different junctions are at distance at least
  `m / 2`.

**2. Bands.** `ann v n n'` is the set of the sites between two curves. The bands
`bandP₀ v ⊆ bandP v ⊆ bandW v` around the boundary of the disk have the half widths `D / 16`, `D / 8` and
`D / 4`. They are the regions `P₀`, `P` and `W` of `LinkedCut`.
* `bandW_inter_disk_subset_used`, `dist_cbox_bandW`: the part of `W` in the disk is used by the opened disk,
  and `W` is far from the curve `c`.
* `sq_mem_around_of_mem_bandW`, `dist_bandW_bandW`, `bandW_diamLE`, `card_bandW_le`: position, distances and
  size.
* `subset_or_disjoint_box`, `subset_or_disjoint_ann`: the terms that do not cross the curves.
* `nbhd_subset_bandP₀`, `nbhd_subset_outside`, `nbhd_subset_inside`: the regions of the gates near the three
  curves, in the form of the zones in Proposition 10.

**3. Cells near closed curves.** `Scales.FewCells Q n` says that a set of diameter `d` meets at most
`n (1 + d / s)` cells with sites in `Q`. This is the hypothesis of `exists_tameList_ratio`,
`exists_alongLines_ratio` and `oriented_cut_errors`.
* `fewCells_box`: it holds for the `κ s`-neighborhood of the terms that cross one closed curve, with a
  constant `curveCells κ` that depends only on `κ`. `fewCells_boxes`: several curves, also about different
  junctions.
* `card_cells_box_le`, `card_cells_boxes_le`: the total number of these cells, for `exists_norm_ratio_le`.
* `card_cells_all_le_of_small`, `card_cells_all_le`: the curves about all junctions together. A set of
  diameter at most `m / 4` meets the curves about at most one junction. In general there is a factor
  `1 + d / m`.

**4. Cells near lines.** `fewCells_edgeLine`, `fewCells_edgeLines`: the lines `A.linePos e j` along the edges.
`fewCells_marks`, `fewCells_diskLine`, `fewCells_cbox`, `fewCells_seams`: the designated lines of a disk and
the curve `c`. The total numbers are `card_cells_edgeLine_le`, `card_cells_edgeLines_le` and
`card_cells_seams_le`.

**5. Distances between the curves.** `le_dist_of_cross`: terms at two curves about the same junction.
`dist_edge_le`: the terms at the two edges of the narrow band are at distance at least `D / 32` from the
boundary of the disk and from the edges of the wide band. `disjoint_thicken_edge`: so the neighborhood of such
a term misses all gates near these three curves. `thicken_edge_subset_outside`, `thicken_edge_subset_inside`:
it stays on its side of the boundary of the disk. Its diameter is given by `DiamLE.thicken`.
-/

noncomputable section
open Finset

namespace GibbsDepth
variable {L ρ₀ : ℕ}

/-! ### Closed curves about a junction -/

namespace Scales
variable {G : Scales L ρ₀}

/-- The face of a closed curve is the first boundary of cells at distance at least `n`. -/
theorem faceAt_le {n k : ℕ} (h : n ≤ k) (c : Site L) (f : Fin 4) (he : G.IsEdge
    (![c.1 + (k : ZMod L), c.2 + (k : ZMod L), c.1 - (k : ZMod L), c.2 - (k : ZMod L)] f)) :
    G.faceAt n c f ≤ k := by
  have up : ∀ a : ZMod L, G.IsEdge (a + (k : ZMod L)) → n + G.up (a + (n : ZMod L)) ≤ k := fun a ha => by
    have h₁ : G.up (a + (n : ZMod L)) ≤ k - n := Nat.sInf_le (by
      change G.IsEdge _
      rwa [Nat.cast_sub h, add_assoc, add_sub_cancel])
    omega
  have down : ∀ a : ZMod L, G.IsEdge (a - (k : ZMod L)) → n + G.down (a - (n : ZMod L)) ≤ k := fun a ha => by
    have h₁ : G.down (a - (n : ZMod L)) ≤ k - n := Nat.sInf_le (by
      change G.IsEdge _
      rwa [Nat.cast_sub h, sub_sub, add_sub_cancel])
    omega
  obtain rfl | rfl | rfl | rfl := RingGeometry.fin4 f
  · exact up _ he
  · exact up _ he
  · exact down _ he
  · exact down _ he

/-- The closed curves are nested. -/
theorem faceAt_mono [NeZero L] (hs : 4 * G.side 0 + 8 ≤ L) {n n' : ℕ} (h : n ≤ n') (c : Site L) (f : Fin 4) :
    G.faceAt n c f ≤ G.faceAt n' c f :=
  faceAt_le (h.trans (faceAt_spec hs n' c f).2.1) c f (faceAt_spec hs n' c f).1

end Scales

namespace MeshData
open RingData DiskData RingGeometry Assembly

section Defs
variable {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

/-- **The closed curve at distance `n` from the junction `v`**, given by the box inside it. The faces are the
first boundaries of cells at distance at least `n` from the center of the disk at `v`. -/
def box (v : Vtx A.n) (n : ℕ) : Finset (Site L) := (A.dsk v).rect (G.faceAt n (A.dsk v).c)

/-- `Z` meets the box and is not contained in it, so it crosses the closed curve. -/
def CrossesBox (v : Vtx A.n) (n : ℕ) (Z : Finset (Site L)) : Prop :=
  ¬ Disjoint Z (A.box v n) ∧ ¬ Z ⊆ A.box v n

instance (v : Vtx A.n) (n : ℕ) : DecidablePred (A.CrossesBox v n) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Defs

section Boxes
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v v' : Vtx A.n} {n n' t : ℕ} {p q : Site L}
  {Z Z' : Finset (Site L)}

/-- The boundary of the disk is one of the closed curves. -/
theorem disk_eq_box (A : MeshData G) (v : Vtx A.n) : (A.dsk v).disk = A.box v (A.r + A.D) := rfl

/-- The curve `c` inside the disk is one of the closed curves. -/
theorem cbox_eq_box (A : MeshData G) (v : Vtx A.n) : (A.dsk v).cbox = A.box v (A.r + (A.D + 1) / 2) := rfl

theorem crossesBox_disk : A.CrossesBox v (A.r + A.D) Z ↔ ¬ Disjoint Z (A.dsk v).disk ∧ ¬ Z ⊆ (A.dsk v).disk :=
  Iff.rfl

theorem crossesBox_cbox :
    A.CrossesBox v (A.r + (A.D + 1) / 2) Z ↔ ¬ Disjoint Z (A.dsk v).cbox ∧ ¬ Z ⊆ (A.dsk v).cbox := Iff.rfl

theorem rho_le_of_mem_box (hp : p ∈ A.box v n) : (A.dsk v).rho p ≤ n + G.side 0 + 1 :=
  rho_le_of_mem_rect (fun f => (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).2.2) hp

theorem le_rho_of_notMem_box (hp : p ∉ A.box v n) : n ≤ (A.dsk v).rho p :=
  le_rho_of_notMem_rect (fun f => (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).2.1) hp

theorem mem_box_of_rho_lt (hp : (A.dsk v).rho p < n) : p ∈ A.box v n := by
  by_contra h
  exact absurd (le_rho_of_notMem_box h) (not_le.mpr hp)

theorem notMem_box_of_lt_rho (hp : n + G.side 0 + 1 < (A.dsk v).rho p) : p ∉ A.box v n := fun h =>
  absurd (rho_le_of_mem_box h) (not_le.mpr hp)

/-- **The boxes are increasing.** -/
theorem box_subset_box (h : n ≤ n') : A.box v n ⊆ A.box v n' := fun p hp => by
  have hf := fun f => Scales.faceAt_mono A.toDiskLengths.side_le h (A.dsk v).c f
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_rect.mp hp
  have := hf 0; have := hf 1; have := hf 2; have := hf 3
  exact mem_rect.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- **The boxes are increasing with margins**, as a lower bound for the distances. -/
theorem le_dist_of_box (h : n + t + G.side 0 + 1 ≤ n') (hp : p ∈ A.box v n) (hq : q ∉ A.box v n') :
    t ≤ Site.dist p q := by
  have h₁ := rho_le_of_mem_box hp
  have h₂ := le_rho_of_notMem_box hq
  exact (A.dsk v).le_dist_of_rho (by omega)

/-- **The boxes are increasing with margins**, for neighborhoods. -/
theorem thicken_box_subset (h : n + t + G.side 0 + 1 < n') : thicken (A.box v n) t ⊆ A.box v n' :=
  fun p hp => by
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hp
    have h₂ := rho_le_of_mem_box hz
    have h₃ := (A.dsk v).toRingData.rho_le_add p z
    have h₄ := supDist_le_dist p z
    exact mem_box_of_rho_lt (by omega)

/-- **No cell is cut.** -/
theorem mem_box_congr (hn : 2 * n ≤ 3 * A.r) (h : G.idx 0 p = G.idx 0 q) : p ∈ A.box v n ↔ q ∈ A.box v n :=
  mem_rect_congr (fun f => (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).1) (fun f => by
    have h₁ := (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).2.2
    have h₂ := A.toDiskLengths.scales
    change _ ≤ 2 * A.r
    omega) h

/-- A set that does not cross the curve lies on one side. -/
theorem subset_or_disjoint_box (h : ¬ A.CrossesBox v n Z) : Z ⊆ A.box v n ∨ Disjoint Z (A.box v n) := by
  by_contra h₁
  obtain ⟨h₂, h₃⟩ := not_or.mp h₁
  exact h ⟨h₃, h₂⟩

/-- **Position of the crossing terms.** A set of diameter at most `ρ₀` that crosses the curve at distance `n`
lies at distance `n` from the center, up to `G.side 0 + ρ₀ + 1`. -/
theorem rho_of_cross_box (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) (hp : p ∈ Z) :
    n ≤ (A.dsk v).rho p + ρ₀ ∧ (A.dsk v).rho p ≤ n + G.side 0 + ρ₀ + 1 := by
  have h₁ := rho_of_cross_rect (S := A.dsk v)
    (fun f => (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).2.1)
    (fun f => (Scales.faceAt_spec A.toDiskLengths.side_le n (A.dsk v).c f).2.2) hZ h.1 h.2 hp
  omega

/-- The crossing terms do not lie in a cell, so they are restored terms. -/
theorem lev_pos_of_cross_box (hn : 2 * n ≤ 3 * A.r) (h : A.CrossesBox v n Z) : 0 < G.lev Z := by
  obtain ⟨p, hp, hpX⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hq, hqX⟩ := not_subset.mp h.2
  refine Nat.pos_of_ne_zero fun h₀ => hqX ?_
  exact (mem_box_congr hn (G.lev_le_iff.mp h₀.le p hp q hq)).mp hpX

theorem mem_order_of_cross_box (hn : 2 * n ≤ 3 * A.r) (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) :
    Z ∈ G.order := G.mem_order.mpr ⟨lev_pos_of_cross_box hn h, hZ⟩

/-- **Terms at different curves** are far apart. -/
theorem le_dist_of_cross (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) (hZ' : DiamLE Z' ρ₀)
    (h' : A.CrossesBox v n' Z') (hn : n + t + G.side 0 + 2 * ρ₀ + 1 ≤ n') (hp : p ∈ Z) (hq : q ∈ Z') :
    t ≤ Site.dist p q := by
  have h₁ := rho_of_cross_box hZ h hp
  have h₂ := rho_of_cross_box hZ' h' hq
  exact (A.dsk v).le_dist_of_rho (by omega)

/-- The sites inside the curves are close to the junction. -/
theorem rho_le_two_mul_of_mem_box (hn : 2 * n ≤ 3 * A.r) (hp : p ∈ A.box v n) :
    (A.dsk v).rho p ≤ 2 * A.r := by
  have h₁ := rho_le_of_mem_box hp
  have h₂ := A.toDiskLengths.scales
  omega

/-- Sites near a junction lie in the four squares around it. -/
theorem sq_mem_around_of_rho_le (h : (A.dsk v).rho p ≤ 2 * A.r) : A.sq p ∈ around v := by
  have h₀ := A.sizes
  rw [rho_dsk false, max_le_iff] at h
  have hr : 2 * A.r < A.m := by omega
  have h₂ : A.col p.1 = v.1 ∨ A.col p.1 = v.1 - 1 := col_of_cyc_lt (lt_of_le_of_lt h.1 hr)
  have h₃ : A.col p.2 = v.2 ∨ A.col p.2 = v.2 - 1 := col_of_cyc_lt (lt_of_le_of_lt h.2 hr)
  rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> simp [around, sq, Prod.ext_iff, h₂, h₃]

/-- **The boxes lie in the four squares around the junction.** -/
theorem sq_mem_around_of_mem_box (hn : 2 * n ≤ 3 * A.r) (hp : p ∈ A.box v n) : A.sq p ∈ around v :=
  sq_mem_around_of_rho_le (rho_le_two_mul_of_mem_box hn hp)

/-- Sites near different junctions are far apart. -/
theorem le_dist_of_rho_le {R : ℕ} (h : v ≠ v') (hp : (A.dsk v).rho p ≤ R) (hq : (A.dsk v').rho q ≤ R) :
    A.m ≤ Site.dist p q + 2 * R := by
  rw [rho_dsk false, max_le_iff] at hp hq
  have h₃ := dist_eq false p q
  by_cases h₄ : lon false v = lon false v'
  · have h₅ : tra false v ≠ tra false v' := fun h₅ => h (Prod.ext h₄ h₅)
    have := le_cyc_of_start_ne (A := A) (a := tra false p) (a' := tra false q) h₅
    omega
  · have := le_cyc_of_start_ne (A := A) (a := lon false p) (a' := lon false q) h₄
    omega

/-- **Boxes about different junctions** are at distance at least `m / 2`. -/
theorem dist_box_box (h : v ≠ v') (hn : 2 * n ≤ 3 * A.r) (hn' : 2 * n' ≤ 3 * A.r) (hp : p ∈ A.box v n)
    (hq : q ∈ A.box v' n') : A.m ≤ 2 * Site.dist p q := by
  have h₀ := A.sizes
  have h₁ := le_dist_of_rho_le h (rho_le_two_mul_of_mem_box hn hp) (rho_le_two_mul_of_mem_box hn' hq)
  omega

theorem disjoint_box_box (h : v ≠ v') (hn : 2 * n ≤ 3 * A.r) (hn' : 2 * n' ≤ 3 * A.r) :
    Disjoint (A.box v n) (A.box v' n') := disjoint_left.mpr fun p hp hq => by
  have h₀ := A.sizes
  have h₁ := dist_box_box h hn hn' hp hq
  rw [Site.dist_self] at h₁
  omega

/-- The corridor and the bands of an edge are far from the boxes about all junctions except its two ends. -/
theorem dist_corr_box {e : Edg A.n} (h₁ : v ≠ e.1) (h₂ : v ≠ tip e) (hn : 2 * n ≤ 3 * A.r)
    (hp : p ∈ A.corr e ∪ A.band e) (hq : q ∈ A.box v n) : A.m ≤ 2 * Site.dist p q := by
  have h₀ := A.sizes
  obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem hp
  have h₅ := rho_le_two_mul_of_mem_box hn hq
  rw [rho_dsk e.2, max_le_iff] at h₅
  have h₆ := dist_eq e.2 p q
  have t₁ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  by_cases ht : tra e.2 e.1 = tra e.2 v
  · have key : ∀ w : Vtx A.n, tra e.2 w = tra e.2 v → lon e.2 w = lon e.2 v → v = w := fun w h h' => by
      obtain ⟨w₀, b⟩ := e
      cases b
      · exact Prod.ext h'.symm h.symm
      · exact Prod.ext h.symm h'.symm
    have h₇ : lon e.2 v ≠ lon e.2 e.1 := fun h => h₁ (key _ ht h.symm)
    have h₈ : lon e.2 v ≠ lon e.2 e.1 + 1 := fun h =>
      h₂ (key _ ((tra_tip e).trans ht) ((lon_tip e).trans h.symm))
    have h₉ := le_cyc_start h₃ h₇ h₈
    have h₁₀ := cyc_sub_le (lon e.2 p) (lon e.2 q) (A.start (lon e.2 v))
    omega
  · have := le_cyc_of_start_ne (A := A) (a := tra e.2 p) (a' := tra e.2 q) ht
    omega

/-- The diameter in terms of the distance from the center. -/
theorem dist_le_of_rho_le {R : ℕ} (hp : (A.dsk v).rho p ≤ R) (hq : (A.dsk v).rho q ≤ R) :
    Site.dist p q ≤ 4 * R := by
  have h₄ := dist_le_two_mul_supDist p q
  have h₅ := SeparatedSigns.supDist_triangle p (A.dsk v).c q
  rw [SeparatedSigns.supDist_comm (A.dsk v).c q] at h₅
  rw [rho] at hp hq
  omega

/-- **The diameter of the boxes** is small compared with the mesh. -/
theorem diamLE_box (A : MeshData G) (v : Vtx A.n) (hn : 2 * n ≤ 3 * A.r) : DiamLE (A.box v n) A.m :=
  fun p hp q hq => by
    have h₀ := A.sizes
    have h₁ := dist_le_of_rho_le (rho_le_two_mul_of_mem_box hn hp) (rho_le_two_mul_of_mem_box hn hq)
    omega

end Boxes

/-! ### Bands -/

section Defs
variable {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

/-- The sites between the closed curves at the distances `n` and `n'` from the junction `v`. -/
def ann (v : Vtx A.n) (n n' : ℕ) : Finset (Site L) := A.box v n' \ A.box v n

/-- **The narrow band `P₀`** around the boundary of the disk, of half width `D / 16`. -/
def bandP₀ (v : Vtx A.n) : Finset (Site L) := A.ann v (A.r + A.D - A.D / 16) (A.r + A.D + A.D / 16)

/-- **The wide band `P`** around the boundary of the disk, of half width `D / 8`. -/
def bandP (v : Vtx A.n) : Finset (Site L) := A.ann v (A.r + A.D - A.D / 8) (A.r + A.D + A.D / 8)

/-- **The region `W`** for all operators near the boundary of the disk, of half width `D / 4`. -/
def bandW (v : Vtx A.n) : Finset (Site L) := A.ann v (A.r + A.D - A.D / 4) (A.r + A.D + A.D / 4)

end Defs

section Bands
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v v' : Vtx A.n} {n n' m m' k t : ℕ} {p q : Site L}
  {Z : Finset (Site L)} {C : Finset (Finset (Site L))}

theorem mem_ann : p ∈ A.ann v n n' ↔ p ∈ A.box v n' ∧ p ∉ A.box v n := mem_sdiff

theorem rho_of_mem_ann (hp : p ∈ A.ann v n n') :
    n ≤ (A.dsk v).rho p ∧ (A.dsk v).rho p ≤ n' + G.side 0 + 1 :=
  ⟨le_rho_of_notMem_box (mem_ann.mp hp).2, rho_le_of_mem_box (mem_ann.mp hp).1⟩

theorem mem_ann_of_rho (h : n + G.side 0 + 1 < (A.dsk v).rho p) (h' : (A.dsk v).rho p < n') :
    p ∈ A.ann v n n' := mem_ann.mpr ⟨mem_box_of_rho_lt h', notMem_box_of_lt_rho h⟩

/-- No cell is cut by a band. -/
theorem mem_ann_congr (hn : 2 * n ≤ 3 * A.r) (hn' : 2 * n' ≤ 3 * A.r) (h : G.idx 0 p = G.idx 0 q) :
    p ∈ A.ann v n n' ↔ q ∈ A.ann v n n' := by
  rw [mem_ann, mem_ann, mem_box_congr hn h, mem_box_congr hn' h]

theorem ann_mono (h : m ≤ n) (h' : n' ≤ m') : A.ann v n n' ⊆ A.ann v m m' :=
  sdiff_subset_sdiff (box_subset_box h') (box_subset_box h)

theorem ann_subset_box : A.ann v n n' ⊆ A.box v n' := sdiff_subset

/-- The part of a band inside a curve. -/
theorem ann_inter_box (h : k ≤ n') : A.ann v n n' ∩ A.box v k = A.ann v n k := by
  ext p
  rw [mem_inter, mem_ann, mem_ann]
  exact ⟨fun h₁ => ⟨h₁.2, h₁.1.2⟩, fun h₁ => ⟨⟨box_subset_box h h₁.1, h₁.2⟩, h₁.1⟩⟩

/-- The part of a band outside a curve. -/
theorem ann_sdiff_box (h : n ≤ k) : A.ann v n n' \ A.box v k = A.ann v k n' := by
  ext p
  rw [mem_sdiff, mem_ann, mem_ann]
  exact ⟨fun h₁ => ⟨h₁.1.1, h₁.2⟩, fun h₁ => ⟨⟨h₁.1, fun h₂ => h₁.2 (box_subset_box h h₂)⟩, h₁.2⟩⟩

theorem ann_union_box (h : n ≤ k) (h' : k ≤ n') : A.ann v n n' ∪ A.box v k = A.box v n' := by
  ext p
  rw [mem_union, mem_ann]
  constructor
  · rintro (h₁ | h₁)
    · exact h₁.1
    · exact box_subset_box h' h₁
  · intro h₁
    by_cases h₂ : p ∈ A.box v k
    · exact .inr h₂
    · exact .inl ⟨h₁, fun h₃ => h₂ (box_subset_box h h₃)⟩

/-- Neighborhoods of bands. -/
theorem thicken_ann_subset (h : m + t + G.side 0 + 1 < n) (h' : n' + t + G.side 0 + 1 < m') :
    thicken (A.ann v n n') t ⊆ A.ann v m m' := fun p hp => by
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hp
  have h₂ := rho_of_mem_ann hz
  have h₃ := (A.dsk v).toRingData.rho_le_add p z
  have h₄ := (A.dsk v).toRingData.rho_le_add' p z
  have h₅ := supDist_le_dist p z
  exact mem_ann_of_rho (by omega) (by omega)

/-- Neighborhoods of the terms that cross a curve. -/
theorem nbhd_cross_subset (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v n Z)
    (h : m + t + G.side 0 + ρ₀ + 1 < n) (h' : n + t + G.side 0 + ρ₀ + 1 < m') :
    nbhd (C.biUnion id) t ⊆ A.ann v m m' := fun p hp => by
  obtain ⟨z, hz, h₁⟩ := mem_nbhd.mp hp
  obtain ⟨Z, hZ, hz⟩ := mem_biUnion.mp hz
  have h₂ := rho_of_cross_box (hC Z hZ).1 (hC Z hZ).2 hz
  have h₃ := (A.dsk v).toRingData.rho_le_add p z
  have h₄ := (A.dsk v).toRingData.rho_le_add' p z
  have h₅ := supDist_le_dist z p
  rw [SeparatedSigns.supDist_comm] at h₅
  exact mem_ann_of_rho (by omega) (by omega)

/-- The neighborhood of one term that crosses a curve. -/
theorem thicken_cross_subset (hZ : DiamLE Z ρ₀) (hc : A.CrossesBox v n Z)
    (h : m + t + G.side 0 + ρ₀ + 1 < n) (h' : n + t + G.side 0 + ρ₀ + 1 < m') :
    thicken Z t ⊆ A.ann v m m' := fun p hp => by
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hp
  refine nbhd_cross_subset (C := {Z}) (fun Z' hZ' => ?_) h h' (mem_nbhd.mpr ⟨z, ?_, ?_⟩)
  · rw [mem_singleton.mp hZ']
    exact ⟨hZ, hc⟩
  · exact mem_biUnion.mpr ⟨Z, mem_singleton_self Z, hz⟩
  · rwa [Site.dist_comm]

/-- **Splitting at the edges of a band.** A set that crosses neither of the two curves lies in the band or
outside. -/
theorem subset_or_disjoint_ann (h : ¬ A.CrossesBox v n Z) (h' : ¬ A.CrossesBox v n' Z) :
    Z ⊆ A.ann v n n' ∨ Disjoint Z (A.ann v n n') := by
  rcases subset_or_disjoint_box h' with h₁ | h₁
  · rcases subset_or_disjoint_box h with h₂ | h₂
    · exact .inr (disjoint_left.mpr fun p hp hp' => (mem_ann.mp hp').2 (h₂ hp))
    · exact .inl fun p hp => mem_ann.mpr ⟨h₁ hp, disjoint_left.mp h₂ hp⟩
  · exact .inr (disjoint_of_subset_right ann_subset_box h₁)

/-! #### Lengths -/

omit [NeZero L] in
/-- The lengths that enter the estimates for the bands. -/
theorem band_lengths (A : MeshData G) : 10000 * (G.side 0 + ρ₀ + 1) ≤ A.D ∧ 10000 * A.D ≤ A.r ∧
    1000 * A.r ≤ A.m := by
  have h := A.toDiskLengths.scales
  have h' := A.sizes
  omega

theorem bandP₀_subset_bandP (A : MeshData G) (v : Vtx A.n) : A.bandP₀ v ⊆ A.bandP v :=
  ann_mono (by omega) (by omega)

theorem bandP_subset_bandW (A : MeshData G) (v : Vtx A.n) : A.bandP v ⊆ A.bandW v :=
  ann_mono (by omega) (by omega)

/-- The region `W` together with the disk is one of the boxes. -/
theorem bandW_union_disk (A : MeshData G) (v : Vtx A.n) :
    A.bandW v ∪ (A.dsk v).disk = A.box v (A.r + A.D + A.D / 4) := by
  rw [disk_eq_box]
  exact ann_union_box (by omega) (by omega)

/-- The parts of the bands inside the disk. -/
theorem band_inter_disk (A : MeshData G) (v : Vtx A.n) :
    A.bandP₀ v ∩ (A.dsk v).disk = A.ann v (A.r + A.D - A.D / 16) (A.r + A.D) ∧
    A.bandP v ∩ (A.dsk v).disk = A.ann v (A.r + A.D - A.D / 8) (A.r + A.D) ∧
    A.bandW v ∩ (A.dsk v).disk = A.ann v (A.r + A.D - A.D / 4) (A.r + A.D) := by
  rw [disk_eq_box]
  exact ⟨ann_inter_box (by omega), ann_inter_box (by omega), ann_inter_box (by omega)⟩

/-- The parts of the bands outside the disk. -/
theorem band_sdiff_disk (A : MeshData G) (v : Vtx A.n) :
    A.bandP₀ v \ (A.dsk v).disk = A.ann v (A.r + A.D) (A.r + A.D + A.D / 16) ∧
    A.bandP v \ (A.dsk v).disk = A.ann v (A.r + A.D) (A.r + A.D + A.D / 8) ∧
    A.bandW v \ (A.dsk v).disk = A.ann v (A.r + A.D) (A.r + A.D + A.D / 4) := by
  rw [disk_eq_box]
  exact ⟨ann_sdiff_box (by omega), ann_sdiff_box (by omega), ann_sdiff_box (by omega)⟩

omit [NeZero L] in
theorem two_mul_le_of_le (h : n ≤ A.r + 2 * A.D) : 2 * n ≤ 3 * A.r := by
  have := A.band_lengths
  omega

theorem mem_bandW_union_disk (hp : p ∈ A.bandW v ∪ (A.dsk v).disk) : p ∈ A.box v (A.r + A.D + A.D / 4) :=
  A.bandW_union_disk v ▸ hp

/-- **The opened disk uses the sites of `W` in the disk.** -/
theorem bandW_inter_disk_subset_used (A : MeshData G) (v : Vtx A.n) :
    A.bandW v ∩ (A.dsk v).disk ⊆ (A.dsk v).used := fun p hp => by
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hp
  have h₃ := (rho_of_mem_ann h₁).1
  refine mem_filter.mpr ⟨h₂, ?_⟩
  change A.r ≤ (A.dsk v).rho p + 5 * (A.N * A.g)
  omega

/-- **The region `W` is far from the curve `c`** and from everything inside it. -/
theorem dist_cbox_bandW (hp : p ∈ (A.dsk v).cbox) (hq : q ∈ A.bandW v) : A.D ≤ 16 * Site.dist p q := by
  have h₀ := A.band_lengths
  have h₁ : p ∈ A.box v (A.r + (A.D + 1) / 2) := hp
  have h₂ := rho_le_of_mem_box h₁
  have h₃ := (rho_of_mem_ann hq).1
  have := (A.dsk v).le_dist_of_rho (p := p) (q := q) (n := A.D / 4 - G.side 0 - 3) (by omega)
  omega

theorem disjoint_cbox_bandW (A : MeshData G) (v : Vtx A.n) : Disjoint (A.dsk v).cbox (A.bandW v) :=
  disjoint_left.mpr fun p hp hq => by
    have h₀ := A.band_lengths
    have h₁ := dist_cbox_bandW hp hq
    rw [Site.dist_self] at h₁
    omega

/-- **The disk and the region `W` lie in the four squares around the junction.** -/
theorem sq_mem_around_of_mem_bandW (hp : p ∈ A.bandW v ∪ (A.dsk v).disk) : A.sq p ∈ around v :=
  sq_mem_around_of_mem_box (two_mul_le_of_le (by omega)) (mem_bandW_union_disk hp)

/-- **The disks and the regions `W` of different junctions** are at distance at least `m / 4`. -/
theorem dist_bandW_bandW (h : v ≠ v') (hp : p ∈ A.bandW v ∪ (A.dsk v).disk)
    (hq : q ∈ A.bandW v' ∪ (A.dsk v').disk) : A.m ≤ 4 * Site.dist p q := by
  have := dist_box_box h (two_mul_le_of_le (by omega)) (two_mul_le_of_le (by omega)) (mem_bandW_union_disk hp)
    (mem_bandW_union_disk hq)
  omega

theorem disjoint_bandW (h : v ≠ v') :
    Disjoint (A.bandW v ∪ (A.dsk v).disk) (A.bandW v' ∪ (A.dsk v').disk) :=
  disjoint_left.mpr fun p hp hq => by
    have h₀ := A.sizes
    have h₁ := dist_bandW_bandW h hp hq
    rw [Site.dist_self] at h₁
    omega

/-- **Neighborhoods of the region `W`**, for the cones of the gates. By `disjoint_box_box` they are disjoint
for different junctions. -/
theorem thicken_bandW_subset (A : MeshData G) (v : Vtx A.n) (ht : 8 * t ≤ A.D) :
    thicken (A.bandW v) t ⊆ A.ann v (A.r + A.D / 2) (A.r + A.D + A.D / 2) := by
  have h₀ := A.band_lengths
  exact thicken_ann_subset (by omega) (by omega)

/-- **The diameter** of the disk with the region `W`. -/
theorem bandW_diamLE (A : MeshData G) (v : Vtx A.n) : DiamLE (A.bandW v ∪ (A.dsk v).disk) A.m := by
  rw [bandW_union_disk]
  exact A.diamLE_box v (two_mul_le_of_le (by omega))

/-! #### Numbers of sites -/

/-- The number of sites at distance between `n` and `n'` from the center. -/
theorem card_rho_le (A : MeshData G) (v : Vtx A.n) (n n' : ℕ) :
    #{p | n ≤ (A.dsk v).rho p ∧ (A.dsk v).rho p ≤ n'} ≤ 4 * ((n' + 1 - n) * (2 * n' + 1)) := by
  have h (f : Fin 4) : #{p | (n ≤ (A.dsk v).rho p ∧ (A.dsk v).rho p ≤ n') ∧
      (A.dsk v).nrm f p = (A.dsk v).rho p} ≤ (n' + 1 - n) * (2 * n' + 1) := by
    have h₁ : #(Icc (n : ℤ) n' ×ˢ Icc (-(n' : ℤ)) n') = (n' + 1 - n) * (2 * n' + 1) := by
      rw [card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega
    rw [← h₁]
    refine card_le_card_of_injOn (fun p => ((A.dsk v).nrm f p, (A.dsk v).tan f p)) (fun p hp => ?_)
      fun p _ q _ hpq => ?_
    · obtain ⟨⟨h₂, h₃⟩, h₄⟩ := (mem_filter_univ p).mp hp
      have h₅ := (A.dsk v).toRingData.rho_eq f p
      refine mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩)
      · dsimp only; omega
      · dsimp only; omega
    · exact ext_face f (Prod.ext_iff.mp hpq).1 (Prod.ext_iff.mp hpq).2
  refine (card_le_card (t := (univ : Finset (Fin 4)).biUnion fun f => {p | (n ≤ (A.dsk v).rho p ∧
    (A.dsk v).rho p ≤ n') ∧ (A.dsk v).nrm f p = (A.dsk v).rho p}) fun p hp => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ fun f _ => h f).trans (by rw [card_univ, Fintype.card_fin]))
  exact mem_biUnion.mpr ⟨(A.dsk v).face p, mem_univ _, (mem_filter_univ p).mpr
    ⟨(mem_filter_univ p).mp hp, (A.dsk v).toRingData.nrm_face p⟩⟩

/-- **The number of sites of a band.** -/
theorem card_ann_le (A : MeshData G) (v : Vtx A.n) (n n' : ℕ) :
    #(A.ann v n n') ≤ 4 * ((n' + G.side 0 + 2 - n) * (2 * (n' + G.side 0 + 1) + 1)) :=
  (card_le_card fun p hp => (mem_filter_univ p).mpr (rho_of_mem_ann hp)).trans
    (A.card_rho_le v n (n' + G.side 0 + 1))

/-- **The number of sites of the region `W`** is at most `12 r D`. -/
theorem card_bandW_le (A : MeshData G) (v : Vtx A.n) : #(A.bandW v) ≤ 12 * (A.r * A.D) := by
  have h₀ := A.band_lengths
  refine (A.card_ann_le v _ _).trans ?_
  calc _ ≤ 4 * (A.D * (3 * A.r)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring

end Bands

/-! ### The regions of the linked operations -/

section Zones
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v : Vtx A.n} {n n' t l : ℕ} {p q : Site L}
  {Z Z' : Finset (Site L)} {C : Finset (Finset (Site L))}

/-- **The gates near the boundary of the disk** act in the narrow band. -/
theorem nbhd_subset_bandP₀ (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v (A.r + A.D) Z) (ht : 32 * t ≤ A.D) :
    nbhd (C.biUnion id) t ⊆ A.bandP₀ v := by
  have h₀ := A.band_lengths
  exact nbhd_cross_subset hC (by omega) (by omega)

/-- **The gates near the outer edge of the wide band** act in the region `W`, outside of the disk and of the
narrow band. -/
theorem nbhd_subset_outside (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v (A.r + A.D + A.D / 8) Z)
    (ht : 32 * t ≤ A.D) : nbhd (C.biUnion id) t ⊆ A.bandW v \ (A.bandP₀ v ∪ (A.dsk v).disk) := by
  have h₀ := A.band_lengths
  have h₁ : A.bandP₀ v ∪ (A.dsk v).disk = A.box v (A.r + A.D + A.D / 16) := by
    rw [disk_eq_box]; exact ann_union_box (by omega) (by omega)
  rw [h₁, bandW, ann_sdiff_box (by omega)]
  exact nbhd_cross_subset hC (by omega) (by omega)

/-- **The gates near the inner edge of the wide band** act in the region `W` inside the disk, off the narrow
band. -/
theorem nbhd_subset_inside (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v (A.r + A.D - A.D / 8) Z)
    (ht : 32 * t ≤ A.D) : nbhd (C.biUnion id) t ⊆ (A.bandW v ∩ (A.dsk v).disk) \ A.bandP₀ v := by
  have h₀ := A.band_lengths
  refine (nbhd_cross_subset (m := A.r + A.D - A.D / 4) (m' := A.r + A.D - A.D / 16) hC (by omega)
    (by omega)).trans fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := mem_ann.mp hp
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_ann.mpr ⟨box_subset_box (by omega) h₁, h₂⟩, ?_⟩, fun h => ?_⟩
  · rw [disk_eq_box]; exact box_subset_box (by omega) h₁
  · exact (mem_ann.mp h).2 h₁

/-- **The terms at the edges of the narrow band** are at distance at least `D / 32` from the terms at the
boundary of the disk and at the edges of the wide band. -/
theorem dist_edge_le (hn : n = A.r + A.D - A.D / 16 ∨ n = A.r + A.D + A.D / 16)
    (hn' : n' = A.r + A.D - A.D / 8 ∨ n' = A.r + A.D ∨ n' = A.r + A.D + A.D / 8) (hZ : DiamLE Z ρ₀)
    (h : A.CrossesBox v n Z) (hZ' : DiamLE Z' ρ₀) (h' : A.CrossesBox v n' Z') (hp : p ∈ Z) (hq : q ∈ Z') :
    A.D ≤ 32 * Site.dist p q := by
  have h₀ := A.band_lengths
  have h₁ : n + A.D / 16 - 1 ≤ n' ∨ n' + A.D / 16 - 1 ≤ n := by omega
  rcases h₁ with h₁ | h₁
  · have := le_dist_of_cross (t := A.D / 16 - G.side 0 - 2 * ρ₀ - 2) hZ h hZ' h' (by omega) hp hq
    omega
  · have := le_dist_of_cross (t := A.D / 16 - G.side 0 - 2 * ρ₀ - 2) hZ' h' hZ h (by omega) hq hp
    rw [Site.dist_comm] at this
    omega

/-- The neighborhood of a term at the outer edge of the narrow band lies in the wide band, outside of the
disk. -/
theorem thicken_edge_subset_outside (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v (A.r + A.D + A.D / 16) Z)
    (hl : 32 * l ≤ A.D) : thicken Z l ⊆ A.bandP v \ (A.dsk v).disk := by
  have h₀ := A.band_lengths
  rw [(A.band_sdiff_disk v).2.1]
  exact thicken_cross_subset hZ h (by omega) (by omega)

/-- The neighborhood of a term at the inner edge of the narrow band lies in the wide band, inside the disk. -/
theorem thicken_edge_subset_inside (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v (A.r + A.D - A.D / 16) Z)
    (hl : 32 * l ≤ A.D) : thicken Z l ⊆ A.bandP v ∩ (A.dsk v).disk := by
  have h₀ := A.band_lengths
  rw [(A.band_inter_disk v).2.1]
  exact thicken_cross_subset hZ h (by omega) (by omega)

/-- The neighborhood of a term at an edge of the narrow band misses the gates near the other curves. -/
theorem disjoint_thicken_edge (hn : n = A.r + A.D - A.D / 16 ∨ n = A.r + A.D + A.D / 16)
    (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) (hC : ∀ Z' ∈ C, DiamLE Z' ρ₀ ∧
      (A.CrossesBox v (A.r + A.D - A.D / 8) Z' ∨ A.CrossesBox v (A.r + A.D) Z' ∨
        A.CrossesBox v (A.r + A.D + A.D / 8) Z')) (hl : 32 * (l + t) < A.D) :
    Disjoint (thicken Z l) (nbhd (C.biUnion id) t) := disjoint_left.mpr fun x hx hx' => by
  obtain ⟨p, hp, h₁⟩ := mem_thicken.mp hx
  obtain ⟨q, hq, h₂⟩ := mem_nbhd.mp hx'
  obtain ⟨Z', hZ', hq⟩ := mem_biUnion.mp hq
  obtain ⟨h₃, h₄⟩ := hC Z' hZ'
  have h₅ : A.D ≤ 32 * Site.dist p q := by
    rcases h₄ with h₄ | h₄ | h₄
    · exact dist_edge_le hn (.inl rfl) hZ h h₃ h₄ hp hq
    · exact dist_edge_le hn (.inr (.inl rfl)) hZ h h₃ h₄ hp hq
    · exact dist_edge_le hn (.inr (.inr rfl)) hZ h h₃ h₄ hp hq
  have h₆ := Site.dist_triangle p x q
  rw [Site.dist_comm p x, Site.dist_comm x q] at h₆
  omega

end Zones

end MeshData

/-! ### Numbers of cells near closed curves -/

/-- The constant for the number of cells within distance `κ s` of the terms that cross one line. -/
def lineCells (κ : ℕ) : ℕ := 3 * (2 * κ + 5)

/-- The constant for the number of cells within distance `κ s` of the terms that cross one closed curve. -/
def curveCells (κ : ℕ) : ℕ := 4 * lineCells κ

namespace BandGeometry
open MeshData RingData DiskData RingGeometry Assembly

section Lines
variable [NeZero L] {G : Scales L ρ₀} {C : Finset (Finset (Site L))} {k t κ : ℕ}

/-- **Cells near terms along lines.** Every term in `C` has a site within `ρ₀` of one of the lines
`(b, y) ∈ T`, where the coordinate `tra b` is equal to `y`. -/
theorem fewCells_of_lines {T : Finset (Bool × ZMod L)} (hT : #T ≤ k)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ z ∈ Z, ∃ i ∈ T, cyc (i.2 - tra i.1 z) ≤ ρ₀) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (k * lineCells κ) := by
  have h₀ := G.hs
  refine (G.fewCells_cut (ρ := κ * G.s) (a := κ + 1) (({i ∈ T | i.1 = true}).image Prod.snd)
    (({i ∈ T | ¬ i.1 = true}).image Prod.snd) (fun Z hZ => ?_) (by rw [add_mul, one_mul]; omega)).mono
      Subset.rfl ?_
  · obtain ⟨h₁, z, hz, ⟨b, y⟩, hi, h₂⟩ := hC Z hZ
    refine ⟨h₁, z, hz, ?_⟩
    cases b
    · exact .inr ⟨y, mem_image.mpr ⟨(false, y), mem_filter.mpr ⟨hi, Bool.false_ne_true⟩, rfl⟩, h₂⟩
    · exact .inl ⟨y, mem_image.mpr ⟨(true, y), mem_filter.mpr ⟨hi, rfl⟩, rfl⟩, h₂⟩
  · refine Nat.mul_le_mul ?_ (by rw [lineCells]; omega)
    have h₁ := card_filter_add_card_filter_not (s := T) (fun i => i.1 = true)
    have h₂ : #(({i ∈ T | i.1 = true}).image Prod.snd) ≤ #({i ∈ T | i.1 = true}) := card_image_le
    have h₃ : #(({i ∈ T | ¬ i.1 = true}).image Prod.snd) ≤ #({i ∈ T | ¬ i.1 = true}) := card_image_le
    omega

/-- **The total number of cells** near a set of terms that lies in a set of diameter `c R`. -/
theorem card_cells_le {c R N : ℕ} (h : G.FewCells (nbhd (C.biUnion id) (κ * G.s)) N)
    (hd : DiamLE (C.biUnion id) (c * R)) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤ (2 * κ + c + 1) * N * (1 + R / G.s) := by
  have h₁ := h _ _ (hd.nbhd (κ * G.s))
  rw [inter_self, ← mul_assoc, Nat.add_mul_div_right _ _ G.s_pos] at h₁
  have h₂ : c * R / G.s ≤ c * (R / G.s) + c := by
    refine Nat.div_le_of_le_mul ?_
    calc c * R ≤ c * (R / G.s * G.s + G.s) := Nat.mul_le_mul_left c (Nat.lt_div_mul_add G.s_pos).le
      _ = _ := by ring
  have h₃ : c * (R / G.s) ≤ (2 * κ + c + 1) * (R / G.s) := Nat.mul_le_mul_right _ (by omega)
  calc _ ≤ N * (1 + (c * R / G.s + 2 * κ)) := h₁
    _ ≤ N * ((2 * κ + c + 1) + (2 * κ + c + 1) * (R / G.s)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The total number of cells near a union of sets of terms. -/
theorem card_cells_union_le {ι : Type*} {I : Finset ι} {N : ℕ} (hI : #I ≤ k)
    (R : ι → Finset (Site L) → Prop) [∀ i, DecidablePred (R i)] (hC : ∀ Z ∈ C, ∃ i ∈ I, R i Z)
    (h : ∀ i ∈ I, #((nbhd ({Z ∈ C | R i Z}.biUnion id) t).image (G.idx 0)) ≤ N) :
    #((nbhd (C.biUnion id) t).image (G.idx 0)) ≤ k * N := by
  classical
  refine (card_le_card (t := I.biUnion fun i =>
    (nbhd ({Z ∈ C | R i Z}.biUnion id) t).image (G.idx 0)) fun c hc => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ h).trans (Nat.mul_le_mul_right _ hI))
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  obtain ⟨z, hz, h₂⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hz⟩ := mem_biUnion.mp hz
  obtain ⟨i, hi, h₃⟩ := hC Z hZ
  exact mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_nbhd.mpr
    ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZ, h₃⟩, hz⟩, h₂⟩)⟩

omit [NeZero L] in
/-- The distance from the point `c + t` in terms of the displacement from `c`. -/
theorem cyc_add_sub_le (a c : ZMod L) (t : ℤ) :
    cyc (c + (t : ZMod L) - a) ≤ ((a - c).valMinAbs - t).natAbs := by
  have h : ((-((a - c).valMinAbs - t) : ℤ) : ZMod L) = c + (t : ZMod L) - a := by
    rw [Int.cast_neg, Int.cast_sub, ZMod.coe_valMinAbs]; ring
  rw [← h, ← Int.natAbs_neg]
  exact cyc_intCast_le _

end Lines

section Faces
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v : Vtx A.n} {n : ℕ} {Z : Finset (Site L)}

/-- The lines through the four faces of the closed curve at distance `i.2` from the junction `i.1`. -/
def faces (A : MeshData G) (i : Vtx A.n × ℕ) : Finset (Bool × ZMod L) :=
  {(true, A.start i.1.1 + ((G.faceAt i.2 (A.center i.1) 0 : ℤ) : ZMod L)),
    (false, A.start i.1.2 + ((G.faceAt i.2 (A.center i.1) 1 : ℤ) : ZMod L)),
    (true, A.start i.1.1 + ((-(G.faceAt i.2 (A.center i.1) 2 : ℤ) : ℤ) : ZMod L)),
    (false, A.start i.1.2 + ((-(G.faceAt i.2 (A.center i.1) 3 : ℤ) : ℤ) : ZMod L))}

omit [NeZero L] in
theorem card_faces_le (A : MeshData G) (i : Vtx A.n × ℕ) : #(faces A i) ≤ 4 := card_le_four

/-- A term that crosses a closed curve has a site within `ρ₀` of one of its faces. -/
theorem exists_face (hn : 2 * n ≤ 3 * A.r) (hZ : DiamLE Z ρ₀) (h : A.CrossesBox v n Z) :
    ∃ z ∈ Z, ∃ i ∈ faces A (v, n), cyc (i.2 - tra i.1 z) ≤ ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨p, hp, hpX⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hq, hqX⟩ := not_subset.mp h.2
  -- the coordinates of the two sites
  have h₁ := rho_le_two_mul_of_mem_box hn hpX
  have h₂ := (supDist_le_dist p q).trans (hZ p hp q hq)
  have h₃ := (A.dsk v).toRingData.rho_le_add' p q
  rw [(A.dsk v).toRingData.supDist_eq_max (by omega)] at h₂
  have h₄ := mem_rect.mp hpX
  have h₅ := mt mem_rect.mpr hqX
  have a₁ := cyc_add_sub_le p.1 (A.start v.1)
  have a₂ := cyc_add_sub_le p.2 (A.start v.2)
  have e₁ : (p.1 - A.start v.1).valMinAbs = (A.dsk v).X p := rfl
  have e₂ : (p.2 - A.start v.2).valMinAbs = (A.dsk v).Y p := rfl
  rw [e₁] at a₁
  rw [e₂] at a₂
  change (-(G.faceAt n (A.center v) 2 : ℤ) ≤ (A.dsk v).X p ∧ (A.dsk v).X p < G.faceAt n (A.center v) 0) ∧
    -(G.faceAt n (A.center v) 3 : ℤ) ≤ (A.dsk v).Y p ∧ (A.dsk v).Y p < G.faceAt n (A.center v) 1 at h₄
  change ¬ ((-(G.faceAt n (A.center v) 2 : ℤ) ≤ (A.dsk v).X q ∧
    (A.dsk v).X q < G.faceAt n (A.center v) 0) ∧ -(G.faceAt n (A.center v) 3 : ℤ) ≤ (A.dsk v).Y q ∧
      (A.dsk v).Y q < G.faceAt n (A.center v) 1) at h₅
  refine ⟨p, hp, ?_⟩
  simp only [faces, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  change cyc (_ - p.1) ≤ _ ∨ cyc (_ - p.2) ≤ _ ∨ cyc (_ - p.1) ≤ _ ∨ cyc (_ - p.2) ≤ _
  have b₀ := a₁ (G.faceAt n (A.center v) 0)
  have b₁ := a₂ (G.faceAt n (A.center v) 1)
  have b₂ := a₁ (-(G.faceAt n (A.center v) 2 : ℤ))
  have b₃ := a₂ (-(G.faceAt n (A.center v) 3 : ℤ))
  omega

end Faces

end BandGeometry

namespace MeshData
open RingData DiskData RingGeometry Assembly BandGeometry

section Curves
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v : Vtx A.n} {n k : ℕ} {C : Finset (Finset (Site L))}

/-- **Few cells near several closed curves**, also about different junctions. The curves have the distances
`i.2` from the junctions `i.1`, for `i ∈ I`. -/
theorem fewCells_boxes {I : Finset (Vtx A.n × ℕ)} (hI : #I ≤ k) (hn : ∀ i ∈ I, 2 * i.2 ≤ 3 * A.r)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ i ∈ I, A.CrossesBox i.1 i.2 Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (k * curveCells κ) := by
  rw [curveCells, ← mul_assoc]
  refine fewCells_of_lines (T := I.biUnion (faces A)) ((card_biUnion_le_card_mul _ _ 4 fun i _ =>
    card_faces_le A i).trans (Nat.mul_le_mul_right 4 hI)) (fun Z hZ => ?_) κ
  obtain ⟨h₁, i, hi, h₂⟩ := hC Z hZ
  obtain ⟨z, hz, j, hj, h₃⟩ := exists_face (hn i hi) h₁ h₂
  exact ⟨h₁, z, hz, j, mem_biUnion.mpr ⟨i, hi, hj⟩, h₃⟩

/-- **Few cells near a closed curve.** Let `C` be a set of terms that cross a closed curve about a junction.
Then the sites within distance `κ s` of these terms which lie in a set of diameter `d` belong to at most
`curveCells κ * (1 + d / s)` cells. This is the hypothesis of `exists_tameList_ratio`,
`exists_alongLines_ratio` and `oriented_cut_errors`. -/
theorem fewCells_box (hn : 2 * n ≤ 3 * A.r) (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v n Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (curveCells κ) := by
  have h := fewCells_boxes (I := {(v, n)}) (k := 1) (card_singleton _).le
    (fun i hi => by rw [mem_singleton.mp hi]; exact hn)
    (fun Z hZ => ⟨(hC Z hZ).1, (v, n), mem_singleton_self _, (hC Z hZ).2⟩) κ
  rwa [one_mul] at h

/-- The terms that cross closed curves about one junction lie in a set of diameter `8 r`. -/
theorem diamLE_of_cross_box (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ n, 2 * n ≤ 3 * A.r ∧ A.CrossesBox v n Z) :
    DiamLE (C.biUnion id) (8 * A.r) := fun p hp q hq => by
  have h₀ := A.band_lengths
  have key : ∀ x ∈ C.biUnion id, (A.dsk v).rho x ≤ 2 * A.r := fun x hx => by
    obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, n, h₂, h₃⟩ := hC Z hZ
    have h₄ := (rho_of_cross_box h₁ h₃ hx).2
    omega
  exact (dist_le_of_rho_le (key p hp) (key q hq)).trans (by omega)

/-- **The total number of cells near a closed curve.** This is the number in `exists_norm_ratio_le`. -/
theorem card_cells_box_le (hn : 2 * n ≤ 3 * A.r) (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesBox v n Z) (κ : ℕ) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤ (2 * κ + 9) * curveCells κ * (1 + A.r / G.s) :=
  card_cells_le (fewCells_box hn hC κ) (diamLE_of_cross_box fun Z hZ => ⟨(hC Z hZ).1, n, hn, (hC Z hZ).2⟩)

/-- **The total number of cells near several closed curves**, also about different junctions. -/
theorem card_cells_boxes_le {I : Finset (Vtx A.n × ℕ)} (hI : #I ≤ k) (hn : ∀ i ∈ I, 2 * i.2 ≤ 3 * A.r)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ i ∈ I, A.CrossesBox i.1 i.2 Z) (κ : ℕ) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤
      k * ((2 * κ + 9) * curveCells κ * (1 + A.r / G.s)) :=
  card_cells_union_le hI (fun i Z => A.CrossesBox i.1 i.2 Z) (fun Z hZ => (hC Z hZ).2) fun i hi =>
    card_cells_box_le (hn i hi) (fun Z hZ => ⟨(hC Z (mem_filter.mp hZ).1).1, (mem_filter.mp hZ).2⟩) κ

end Curves

end MeshData

/-! ### All junctions together -/

namespace BandGeometry
open MeshData RingData DiskData RingGeometry Assembly

/-- The number of arcs that meet a ball, for `n` arcs of length at least `w`. -/
theorem card_arcs_near_le [NeZero L] {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (h : w * n ≤ L) (x : ZMod L)
    (r : ℕ) : #(({y | cyc (x - y) ≤ r} : Finset (ZMod L)).image (arcIdx n)) ≤ 2 * (r / w) + 3 := by
  refine (TorusGeometry.card_arcIdx_ball_le hn x r).trans ?_
  have h₁ := Nat.lt_div_mul_add (a := r) hw
  have h₂ : 2 * r * n / L < 2 * (r / w) + 2 := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos L)]
    calc 2 * r * n < 2 * (r / w * w + w) * n :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₁ two_pos) hn
      _ = (2 * (r / w) + 2) * (w * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  omega

/-- The scalars in the bound for all junctions. -/
theorem all_le {d m r s : ℕ} (hs : 0 < s) (hsm : s ≤ m) (hr : 12 * r ≤ m) :
    (2 * ((d + 3 * r) / m) + 3) ^ 2 * (1 + min d (12 * r) / s) ≤ 75 * (1 + d / m) * (1 + d / s) := by
  have hm : 0 < m := hs.trans_le hsm
  have h₁ : (d + 3 * r) / m ≤ d / m + 1 := by
    rw [← Nat.add_div_right _ hm]
    exact Nat.div_le_div_right (by omega)
  have h₂ : (2 * ((d + 3 * r) / m) + 3) ^ 2 ≤ 25 * (1 + d / m) ^ 2 := by
    generalize (d + 3 * r) / m = x at *
    generalize d / m = y at *
    calc _ ≤ (5 * (1 + y)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have h₃ : (1 + d / m) * (1 + min d (12 * r) / s) ≤ 3 * (1 + d / s) := by
    rcases lt_or_ge d m with h | h
    · rw [Nat.div_eq_of_lt h, add_zero, one_mul]
      have := Nat.div_le_div_right (c := s) (min_le_left d (12 * r))
      omega
    · have a₁ : min d (12 * r) / s ≤ m / s := Nat.div_le_div_right ((min_le_right _ _).trans hr)
      have a₂ : d / m * (m / s) ≤ d / s := by
        refine (Nat.mul_div_le_mul_div_assoc _ _ _).trans (Nat.div_le_div_right ?_)
        exact Nat.div_mul_le_self d m
      have a₃ : d / m ≤ d / s := Nat.div_le_div_left hsm hs
      have a₄ : m / s ≤ d / s := Nat.div_le_div_right h
      calc _ ≤ (1 + d / m) * (1 + m / s) := Nat.mul_le_mul_left _ (by omega)
        _ = 1 + d / m + m / s + d / m * (m / s) := by ring
        _ ≤ _ := by omega
  calc _ ≤ 25 * (1 + d / m) ^ 2 * (1 + min d (12 * r) / s) := Nat.mul_le_mul_right _ h₂
    _ = 25 * (1 + d / m) * ((1 + d / m) * (1 + min d (12 * r) / s)) := by ring
    _ ≤ 25 * (1 + d / m) * (3 * (1 + d / s)) := Nat.mul_le_mul_left _ h₃
    _ = _ := by ring

section Junctions
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v : Vtx A.n} {k t κ : ℕ} {J : Finset ℕ} {x : Site L}
  {C : Finset (Finset (Site L))}

/-- The number of junctions near a site. -/
theorem card_junctions_le (A : MeshData G) (z : Site L) (R : ℕ) :
    #{v : Vtx A.n | (A.dsk v).rho z ≤ R} ≤ (2 * (R / A.m) + 3) ^ 2 := by
  have h₀ := A.sizes
  have key : ∀ a : ZMod L, #{i : ZMod A.n | cyc (a - A.start i) ≤ R} ≤ 2 * (R / A.m) + 3 := fun a => by
    refine le_trans (card_le_card_of_injOn (fun i => arcIdx A.n (A.start i)) (fun i hi => ?_)
      fun i _ j _ hij => ?_) (card_arcs_near_le A.n_pos (w := A.m) (by omega) h₀.2.2.1 a R)
    · exact mem_coe.mpr (mem_image_of_mem _ ((mem_filter_univ _).mpr ((mem_filter_univ i).mp hi)))
    · have h₁ : A.col (A.start i) = A.col (A.start j) := congrArg (Nat.cast : ℕ → ZMod A.n) hij
      rwa [col_start, col_start] at h₁
  refine (card_le_card (t := ({i | cyc (z.1 - A.start i) ≤ R} : Finset (ZMod A.n)) ×ˢ
    ({i | cyc (z.2 - A.start i) ≤ R} : Finset (ZMod A.n))) fun v hv => ?_).trans ?_
  · have h₁ := (mem_filter_univ v).mp hv
    rw [rho_dsk false, max_le_iff] at h₁
    exact mem_product.mpr ⟨(mem_filter_univ _).mpr h₁.1, (mem_filter_univ _).mpr h₁.2⟩
  · rw [card_product, pow_two]
    exact Nat.mul_le_mul (key _) (key _)

/-- The terms in `C` that cross one of the curves about the junction `v` with a distance in `J`. -/
def termsAt (A : MeshData G) (C : Finset (Finset (Site L))) (J : Finset ℕ) (v : Vtx A.n) :
    Finset (Finset (Site L)) := {Z ∈ C | ∃ n ∈ J, A.CrossesBox v n Z}

variable (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ v, ∃ n ∈ J, A.CrossesBox v n Z)
include hC

theorem exists_mem_termsAt (hx : x ∈ nbhd (C.biUnion id) t) :
    ∃ v, x ∈ nbhd ((termsAt A C J v).biUnion id) t := by
  obtain ⟨z, hz, h₁⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hz⟩ := mem_biUnion.mp hz
  obtain ⟨-, v, h₂⟩ := hC Z hZ
  exact ⟨v, mem_nbhd.mpr ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZ, h₂⟩, hz⟩, h₁⟩⟩

variable (hJ : ∀ n ∈ J, 2 * n ≤ 3 * A.r)
include hJ

theorem rho_le_of_mem_termsAt (ht : t ≤ A.r) (hx : x ∈ nbhd ((termsAt A C J v).biUnion id) t) :
    (A.dsk v).rho x ≤ 3 * A.r := by
  have h₀ := A.band_lengths
  obtain ⟨z, hz, h₁⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hz⟩ := mem_biUnion.mp hz
  obtain ⟨hZ, n, hn, h₂⟩ := mem_filter.mp hZ
  have h₃ := (rho_of_cross_box (hC Z hZ).1 h₂ hz).2
  have h₄ := hJ n hn
  have h₅ := (A.dsk v).toRingData.rho_le_add' z x
  have h₆ := supDist_le_dist z x
  omega

theorem fewCells_termsAt (hJk : #J ≤ k) (v : Vtx A.n) (κ : ℕ) :
    G.FewCells (nbhd ((termsAt A C J v).biUnion id) (κ * G.s)) (k * curveCells κ) := by
  refine fewCells_boxes (I := {v} ×ˢ J) (by rw [card_product, card_singleton, one_mul]; exact hJk)
    (fun i hi => hJ _ (mem_product.mp hi).2) (fun Z hZ => ?_) κ
  obtain ⟨hZ, n, hn, h⟩ := mem_filter.mp hZ
  exact ⟨(hC Z hZ).1, (v, n), mem_product.mpr ⟨mem_singleton_self v, hn⟩, h⟩

end Junctions

end BandGeometry

namespace MeshData
open RingData DiskData RingGeometry Assembly BandGeometry

section All
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {k κ : ℕ} {J : Finset ℕ} {C : Finset (Finset (Site L))}

/-- **All junctions, small sets.** A set of diameter at most `m / 4` meets the curves about at most one
junction. So the bound of `fewCells_boxes` for the curves about one junction, with distances `n ∈ J`, holds
for the curves about all junctions together. -/
theorem card_cells_all_le_of_small (hJk : #J ≤ k) (hJ : ∀ n ∈ J, 2 * n ≤ 3 * A.r)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ v, ∃ n ∈ J, A.CrossesBox v n Z) (hκ : κ * G.s ≤ A.r) {W : Finset (Site L)}
    {d : ℕ} (hW : DiamLE W d) (hd : 4 * d ≤ A.m) :
    #((W ∩ nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤ k * curveCells κ * (1 + d / G.s) := by
  have h₀ := A.sizes
  rcases (W ∩ nbhd (C.biUnion id) (κ * G.s)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, image_empty, card_empty]
    exact Nat.zero_le _
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hx₀
  obtain ⟨v, hv⟩ := exists_mem_termsAt hC h₂
  refine (card_le_card (image_subset_image fun x hx => ?_)).trans (fewCells_termsAt hC hJ hJk v κ W d hW)
  obtain ⟨h₃, h₄⟩ := mem_inter.mp hx
  obtain ⟨v', hv'⟩ := exists_mem_termsAt hC h₄
  have h₅ : v' = v := by
    by_contra hne
    have := le_dist_of_rho_le hne (rho_le_of_mem_termsAt hC hJ hκ hv') (rho_le_of_mem_termsAt hC hJ hκ hv)
    have := hW x h₃ x₀ h₁
    omega
  exact mem_inter.mpr ⟨h₃, h₅ ▸ hv'⟩

/-- **All junctions.** For sets of arbitrary diameter `d` there is the additional factor `1 + d / m`, because
such a set can meet the curves about many junctions. -/
theorem card_cells_all_le (hJk : #J ≤ k) (hJ : ∀ n ∈ J, 2 * n ≤ 3 * A.r)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ v, ∃ n ∈ J, A.CrossesBox v n Z) (hκ : κ * G.s ≤ A.r) {W : Finset (Site L)}
    {d : ℕ} (hW : DiamLE W d) : #((W ∩ nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤
      75 * (k * curveCells κ) * (1 + d / A.m) * (1 + d / G.s) := by
  have h₀ := A.sizes
  rcases W.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [empty_inter, image_empty, card_empty]
    exact Nat.zero_le _
  -- the bound for one junction
  have h₁ : ∀ v ∈ ({v | (A.dsk v).rho z ≤ d + 3 * A.r} : Finset (Vtx A.n)),
      #((W ∩ nbhd ((termsAt A C J v).biUnion id) (κ * G.s)).image (G.idx 0)) ≤
        k * curveCells κ * (1 + min d (12 * A.r) / G.s) := fun v _ => by
    have h₂ : DiamLE (W ∩ nbhd ((termsAt A C J v).biUnion id) (κ * G.s)) (min d (12 * A.r)) :=
      fun p hp q hq => by
        obtain ⟨p₁, p₂⟩ := mem_inter.mp hp
        obtain ⟨q₁, q₂⟩ := mem_inter.mp hq
        have h₃ := dist_le_of_rho_le (rho_le_of_mem_termsAt hC hJ hκ p₂) (rho_le_of_mem_termsAt hC hJ hκ q₂)
        exact le_min (hW p p₁ q q₁) (by omega)
    have h₃ := fewCells_termsAt hC hJ hJk v κ _ _ h₂
    rwa [inter_assoc, inter_self] at h₃
  refine (card_le_card (t := ({v | (A.dsk v).rho z ≤ d + 3 * A.r} : Finset (Vtx A.n)).biUnion fun v =>
    (W ∩ nbhd ((termsAt A C J v).biUnion id) (κ * G.s)).image (G.idx 0)) fun c hc => ?_).trans
    ((card_biUnion_le_card_mul _ _ _ h₁).trans ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    obtain ⟨h₂, h₃⟩ := mem_inter.mp hx
    obtain ⟨v, hv⟩ := exists_mem_termsAt hC h₃
    refine mem_biUnion.mpr ⟨v, (mem_filter_univ v).mpr ?_, mem_image_of_mem _ (mem_inter.mpr ⟨h₂, hv⟩)⟩
    have h₄ := rho_le_of_mem_termsAt hC hJ hκ hv
    have h₅ := (A.dsk v).toRingData.rho_le_add z x
    have h₆ := (supDist_le_dist z x).trans (hW z hz x h₂)
    omega
  · calc _ ≤ (2 * ((d + 3 * A.r) / A.m) + 3) ^ 2 * (k * curveCells κ * (1 + min d (12 * A.r) / G.s)) :=
          Nat.mul_le_mul_right _ (card_junctions_le A z _)
      _ = k * curveCells κ * ((2 * ((d + 3 * A.r) / A.m) + 3) ^ 2 * (1 + min d (12 * A.r) / G.s)) := by ring
      _ ≤ k * curveCells κ * (75 * (1 + d / A.m) * (1 + d / G.s)) :=
          Nat.mul_le_mul_left _ (all_le G.s_pos (G.s_le_side A.im) (by omega))
      _ = _ := by ring

omit [NeZero L] in
/-- The radius `κ s` is small compared with the disks, for the constants that occur. -/
theorem mul_s_le_r (A : MeshData G) (hκ : κ ≤ 10 ^ 14) : κ * G.s ≤ A.r := by
  have h := A.toDiskLengths.scales
  have h₁ := G.s_le_side 0
  calc κ * G.s ≤ 10 ^ 14 * G.s := Nat.mul_le_mul_right _ hκ
    _ ≤ _ := by omega

end All

end MeshData

/-! ### Numbers of cells near the lines of the edges and of the disks -/

namespace BandGeometry
open MeshData RingData DiskData RingGeometry Assembly

section Lines
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {j : Fin 6} {Z : Finset (Site L)}

/-- The line `i.2` of the edge `i.1` as a line of the torus. -/
def edgeLine (A : MeshData G) (i : Edg A.n × Fin 6) : Bool × ZMod L :=
  (i.1.2, A.start (tra i.1.2 i.1.1) + (A.linePos i.1 i.2 : ZMod L))

/-- A term that crosses the line `j` of an edge has a site within `ρ₀` of the line. -/
theorem exists_edgeLine (hZ : DiamLE Z ρ₀) (h : A.CrossesLine e j Z) :
    ∃ z ∈ Z, cyc ((edgeLine A (e, j)).2 - tra (edgeLine A (e, j)).1 z) ≤ ρ₀ := by
  have h₀ := A.sizes
  obtain ⟨⟨p, hp, hps, hp'⟩, q, hq, hqs, hq'⟩ := h
  have p₂ := (tr_of_sq hps).2
  have q₂ := (tr_of_sq hqs).2
  have h₁ := hZ p hp q hq
  rw [dist_eq e.2] at h₁
  have h₂ : cyc (tra e.2 p - tra e.2 q) = (A.tr e p - A.tr e q).natAbs := cyc_sub_eq_displ (by
    change 2 * (A.tr e p - A.tr e q).natAbs < L; omega)
  have h₃ : cyc ((edgeLine A (e, j)).2 - tra (edgeLine A (e, j)).1 p) ≤ (A.tr e p - A.linePos e j).natAbs :=
    cyc_add_sub_le _ _ _
  exact ⟨p, hp, by omega⟩

/-- The terms that cross the line `j` of an edge lie in a set of diameter `4 m`. -/
theorem diamLE_of_crossesLine {C : Finset (Finset (Site L))}
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesLine e j Z) : DiamLE (C.biUnion id) (4 * A.m) := fun x hx y hy => by
  have h₀ := A.sizes
  have h₀' := A.band_lengths
  have key : ∀ x ∈ C.biUnion id, ∃ p, Site.dist x p ≤ ρ₀ ∧ (A.sq p = side1 e ∨ A.sq p = side2 e) :=
    fun x hx => by
      obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
      obtain ⟨h₁, ⟨p, hp, hps, -⟩, -⟩ := hC Z hZ
      exact ⟨p, h₁ x hx p hp, hps⟩
  obtain ⟨p, h₁, hp⟩ := key x hx
  obtain ⟨q, h₂, hq⟩ := key y hy
  obtain ⟨p₁, p₂⟩ := tr_of_sq hp
  obtain ⟨q₁, q₂⟩ := tr_of_sq hq
  have h₃ := disp_of_col p₁
  have h₄ := disp_of_col q₁
  have h₅ := len_bounds (A := A) (lon e.2 e.1)
  have h₆ := cyc_sub_le_displ (lon e.2 p) (lon e.2 q) (A.start (lon e.2 e.1))
  have h₇ : cyc (tra e.2 p - tra e.2 q) ≤ (A.tr e p - A.tr e q).natAbs := cyc_sub_le_displ _ _ _
  have h₈ := dist_eq e.2 p q
  have h₉ := Site.dist_triangle x p y
  have h₁₀ := Site.dist_triangle p q y
  rw [Site.dist_comm q y] at h₁₀
  omega

/-- The line of a mark as a line of the torus. -/
def markLine (S : DiskData G) (μ : S.Mark) : Bool × ZMod L :=
  (![false, true, false, true] μ.1, ![S.c.2, S.c.1, S.c.2, S.c.1] μ.1 + (S.pos μ.1 μ.2 : ZMod L))

/-- A term of a disk that crosses the line of a mark has a site within `ρ₀` of the line. -/
theorem exists_markLine {S : DiskData G} {μ : S.Mark} (hZ : DiamLE Z ρ₀) (hd : Z ⊆ S.disk)
    (h : S.Crosses μ Z) : ∃ z ∈ Z, cyc ((markLine S μ).2 - tra (markLine S μ).1 z) ≤ ρ₀ := by
  have h₀ := S.lengths
  obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := h
  have h₁ := (supDist_le_dist p q).trans (hZ p hp q hq)
  have h₂ := rho_le_two_mul hd hp
  have h₃ := rho_le_two_mul hd hq
  rw [S.toRingData.supDist_eq_face μ.1 (by omega)] at h₁
  have h₄ : cyc ((markLine S μ).2 - tra (markLine S μ).1 p) ≤ (S.tan μ.1 p - S.pos μ.1 μ.2).natAbs := by
    obtain ⟨f, i⟩ := μ
    obtain rfl | rfl | rfl | rfl := fin4 f <;> exact cyc_add_sub_le _ _ _
  exact ⟨p, hp, by omega⟩

end Lines

end BandGeometry

namespace MeshData
open RingData DiskData RingGeometry Assembly BandGeometry

section LineCounts
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v : Vtx A.n} {e : Edg A.n} {j : Fin 6} {k : ℕ}
  {C : Finset (Finset (Site L))}

/-- **Few cells near several lines of edges**, the lines `i.2` of the edges `i.1` for `i ∈ I`. No condition on
removed sites is needed. -/
theorem fewCells_edgeLines {I : Finset (Edg A.n × Fin 6)} (hI : #I ≤ k)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ i ∈ I, A.CrossesLine i.1 i.2 Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (k * lineCells κ) :=
  fewCells_of_lines (T := I.image (edgeLine A)) (card_image_le.trans hI) (fun Z hZ => by
    obtain ⟨h₁, i, hi, h₂⟩ := hC Z hZ
    obtain ⟨z, hz, h₃⟩ := exists_edgeLine h₁ h₂
    exact ⟨h₁, z, hz, _, mem_image_of_mem _ hi, h₃⟩) κ

/-- **Few cells near a line of an edge.** -/
theorem fewCells_edgeLine (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesLine e j Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (lineCells κ) := by
  have h := fewCells_edgeLines (I := {(e, j)}) (k := 1) (card_singleton _).le (fun Z hZ =>
    ⟨(hC Z hZ).1, (e, j), mem_singleton_self _, (hC Z hZ).2⟩) κ
  rwa [one_mul] at h

/-- **The total number of cells near a line of an edge.** -/
theorem card_cells_edgeLine_le (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ A.CrossesLine e j Z) (κ : ℕ) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤ (2 * κ + 5) * lineCells κ * (1 + A.m / G.s) :=
  card_cells_le (fewCells_edgeLine hC κ) (diamLE_of_crossesLine hC)

/-- **The total number of cells near several lines of edges.** -/
theorem card_cells_edgeLines_le {I : Finset (Edg A.n × Fin 6)} (hI : #I ≤ k)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ∃ i ∈ I, A.CrossesLine i.1 i.2 Z) (κ : ℕ) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤
      k * ((2 * κ + 5) * lineCells κ * (1 + A.m / G.s)) :=
  card_cells_union_le hI (fun i Z => A.CrossesLine i.1 i.2 Z) (fun Z hZ => (hC Z hZ).2) fun _ _ =>
    card_cells_edgeLine_le (fun Z hZ => ⟨(hC Z (mem_filter.mp hZ).1).1, (mem_filter.mp hZ).2⟩) κ

/-- **Few cells near several mark lines of a disk**, for instance the designated lines. The terms lie in the
disk. -/
theorem fewCells_marks {I : Finset (A.dsk v).Mark} (hI : #I ≤ k)
    (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ Z ⊆ (A.dsk v).disk ∧ ∃ μ ∈ I, (A.dsk v).Crosses μ Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (k * lineCells κ) :=
  fewCells_of_lines (T := I.image (markLine (A.dsk v))) (card_image_le.trans hI) (fun Z hZ => by
    obtain ⟨h₁, h₂, μ, hμ, h₃⟩ := hC Z hZ
    obtain ⟨z, hz, h₄⟩ := exists_markLine h₁ h₂ h₃
    exact ⟨h₁, z, hz, _, mem_image_of_mem _ hμ, h₄⟩) κ

/-- **Few cells near one designated line of a disk.** -/
theorem fewCells_diskLine {l : Fin 4 × Fin 6} (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ Z ⊆ (A.dsk v).disk ∧
      (A.dsk v).Crosses ((A.dsk v).line l) Z) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (lineCells κ) := by
  have h := fewCells_marks (I := {(A.dsk v).line l}) (k := 1) (card_singleton _).le (fun Z hZ =>
    ⟨(hC Z hZ).1, (hC Z hZ).2.1, _, mem_singleton_self _, (hC Z hZ).2.2⟩) κ
  rwa [one_mul] at h

/-- **Few cells near the curve `c`** inside a disk. -/
theorem fewCells_cbox (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧ ¬ Disjoint Z (A.dsk v).cbox ∧ ¬ Z ⊆ (A.dsk v).cbox)
    (κ : ℕ) : G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (curveCells κ) :=
  fewCells_box (v := v) (n := A.r + (A.D + 1) / 2) (two_mul_le_of_le (by omega)) hC κ

/-- **Few cells near the curve `c` and all designated lines of a disk.** -/
theorem fewCells_seams (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧
      (¬ Disjoint Z (A.dsk v).cbox ∧ ¬ Z ⊆ (A.dsk v).cbox ∨
        Z ⊆ (A.dsk v).disk ∧ ∃ l, (A.dsk v).Crosses ((A.dsk v).line l) Z)) (κ : ℕ) :
    G.FewCells (nbhd (C.biUnion id) (κ * G.s)) (28 * lineCells κ) := by
  refine fewCells_of_lines (T := faces A (v, A.r + (A.D + 1) / 2) ∪
    (univ : Finset (Fin 4 × Fin 6)).image fun l => markLine (A.dsk v) ((A.dsk v).line l)) ?_
      (fun Z hZ => ?_) κ
  · have h₁ := card_faces_le A (v, A.r + (A.D + 1) / 2)
    have h₂ : #((univ : Finset (Fin 4 × Fin 6)).image fun l => markLine (A.dsk v) ((A.dsk v).line l)) ≤ 24 :=
      card_image_le.trans_eq (by simp)
    exact (card_union_le _ _).trans (by omega)
  · obtain ⟨h₁, h₂ | ⟨h₂, l, h₃⟩⟩ := hC Z hZ
    · obtain ⟨z, hz, i, hi, h₃⟩ := exists_face (v := v) (n := A.r + (A.D + 1) / 2)
        (two_mul_le_of_le (by omega)) h₁ h₂
      exact ⟨h₁, z, hz, i, mem_union_left _ hi, h₃⟩
    · obtain ⟨z, hz, h₄⟩ := exists_markLine h₁ h₂ h₃
      exact ⟨h₁, z, hz, _, mem_union_right _ (mem_image_of_mem _ (mem_univ l)), h₄⟩

/-- **The total number of cells near the curve `c` and the designated lines of a disk.** -/
theorem card_cells_seams_le (hC : ∀ Z ∈ C, DiamLE Z ρ₀ ∧
      (¬ Disjoint Z (A.dsk v).cbox ∧ ¬ Z ⊆ (A.dsk v).cbox ∨
        Z ⊆ (A.dsk v).disk ∧ ∃ l, (A.dsk v).Crosses ((A.dsk v).line l) Z)) (κ : ℕ) :
    #((nbhd (C.biUnion id) (κ * G.s)).image (G.idx 0)) ≤
      (2 * κ + 9) * (28 * lineCells κ) * (1 + A.r / G.s) := by
  have h₀ := A.band_lengths
  have key : ∀ x ∈ C.biUnion id, (A.dsk v).rho x ≤ 2 * A.r := fun x hx => by
    obtain ⟨Z, hZ, hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂ | ⟨h₂, -⟩⟩ := hC Z hZ
    · have := (rho_of_cross_box (v := v) (n := A.r + (A.D + 1) / 2) h₁ h₂ hx).2
      omega
    · exact rho_le_of_mem (h₂ hx)
  exact card_cells_le (c := 8) (fewCells_seams hC κ) fun p hp q hq =>
    (dist_le_of_rho_le (key p hp) (key q hq)).trans (by omega)

end LineCounts

end MeshData

end GibbsDepth
