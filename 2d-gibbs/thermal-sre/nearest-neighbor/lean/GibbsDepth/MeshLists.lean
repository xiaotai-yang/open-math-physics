import GibbsDepth.MeshLocality

/-!
# The gates of the opened mesh as tame lists

The gates of the replaced amplitude `t.mamp exc ξ H` of `MeshAmplitude.lean` lie along the closed curves about
the opened disks, along the designated lines of the edges, and in the end regions of these lines. This file
shows that the lists of gates in the cuts and in the regular forms are tame in the sense of `LineLists.lean`.
Then their similarities can be used in the locality theorem of `MeshLocality.lean` and in the estimates of
`OrientedBase.lean`.

**The setting.** Let `V` be a set of at most two junctions with opened disks, for example the two ends of an
edge. Let `s = G.s`.
* `A.curvesAt V` and `A.linesAt V`: the closed curves at the disks in `V`, and the designated lines of all
  edges at these junctions. `A.termsAt exc ξ V`: the kept terms that cross them.
* `A.gateSites exc ξ V`: the sites within `770 M² s` of these terms. By `MeshData.inBalls_gateSites` they lie
  in two balls of radius `2 m`.
* `t.ends ξ V`: the end regions of these lines. They are farther apart than `margin G = 40000 M² s`, by
  `endsApart`.
* `t.GateList exc ξ V N R K`: the list `N` is tame for these sites and end regions, with cones of radius `R`
  and with costs at most `K` per unit length, and its total cost is at most `10 K m`. It is closed under
  `append`, `inverse`, `ratio` and `adjSymm`. The consequences are `GateList.costLE` for the cost of the
  product, `GateList.alongLines` for `oriented_errors`, and `GateList.lineGates` for the locality theorem.

**Results.** The constants depend only on the range `ρ₀`, on the ratio `M` of the lengths, and on `Cs` with
`t.h₀ ≤ Cs s`. The conditions are `log s ≥ C₀ (1 + b)` for the right gates, and none for the steps.
* `tame_seams`: the seams in the disks at `V`, with their regions and with the costs of the steps, for every
  part of the list of seams. The radius is `1536 M² s`, and the cost is `seamPrice ρ₀ M Cs * b`.
  `gateList_steps` and `exists_gateList_seams` are the lists of the steps, in the second case without the
  steps at zero operators.
* `exists_tame_base`: the right gates of the base near the curves and lines.
* `exists_gateList_boundary`: the ratio `A.dg H v` at the boundary of an opened disk, with the radius
  `1536 M² s`.
* `exists_gateList_lines` and `exists_gateList_left_lines`: the right and the left ratios for every set of
  terms that cross designated lines of one edge, with the radius `4608 M² s`. The operators are arbitrary
  parts of the operators of the replaced amplitude, so these are the ratio lists of all cuts at a corridor,
  one after the other. The left gates are unitary.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Schedule Assembly OrientedBase LineLists

/-! ### The curves, the lines and the end regions at some junctions -/

namespace MeshData
open RingData DiskData RingGeometry

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) (exc : Finset (Vtx A.n))
  (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n))

/-- The closed curves at the junctions in `V`: the curve `c` and the boundary of the disk. -/
def curvesAt : Finset (Vtx A.n × ℕ) := V ×ˢ {A.r + (A.D + 1) / 2, A.r + A.D}

/-- The designated lines of the edges at the junctions in `V`. -/
def linesAt : Finset (Edg A.n × Fin 6) :=
  (V ×ˢ (univ : Finset (Fin 4 × Fin 6))).image fun i => (edgeAt i.1 i.2.1, i.2.2)

/-- The kept terms that cross a curve or a line at one of the junctions in `V`. -/
abbrev termsAt : Finset (Finset (Site L)) := A.crossTerms exc ξ (A.curvesAt V) (A.linesAt V)

/-- **The sites near the curves and lines at the junctions in `V`**, within `770 M ^ 2 s` of the crossing
terms. All small gates near these junctions act there. -/
def gateSites : Finset (Site L) := A.lineSites exc ξ (A.curvesAt V) (A.linesAt V) (770 * G.M ^ 2)

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)} {v : Vtx A.n} {e : Edg A.n} {j : Fin 6} {f : Fin 4}
  {I₁ : Finset (Vtx A.n × ℕ)} {I₂ : Finset (Edg A.n × Fin 6)} {n : ℕ} {Z : Finset (Site L)} {x : Site L}

theorem card_curvesAt_le (h : #V ≤ 2) : #(A.curvesAt V) ≤ 4 := by
  rw [curvesAt, card_product]
  have := card_le_two (a := A.r + (A.D + 1) / 2) (b := A.r + A.D)
  nlinarith

theorem card_linesAt_le (h : #V ≤ 2) : #(A.linesAt V) ≤ 48 := by
  refine card_image_le.trans ?_
  have h₁ : Fintype.card (Fin 4 × Fin 6) = 24 := by simp
  rw [card_product, card_univ, h₁]
  omega

theorem mem_curvesAt (hv : v ∈ V) : (v, A.r + (A.D + 1) / 2) ∈ A.curvesAt V ∧ (v, A.r + A.D) ∈ A.curvesAt V :=
  ⟨mem_product.mpr ⟨hv, by simp⟩, mem_product.mpr ⟨hv, by simp⟩⟩

theorem mem_linesAt (hv : v ∈ V) (f : Fin 4) (j : Fin 6) : (edgeAt v f, j) ∈ A.linesAt V :=
  mem_image.mpr ⟨(v, (f, j)), mem_product.mpr ⟨hv, mem_univ _⟩, rfl⟩

/-- The lines of an edge belong to the junctions at its two ends. -/
theorem mem_linesAt_of_edge (h : e.1 ∈ V) (j : Fin 6) : (e, j) ∈ A.linesAt V := by
  have := mem_linesAt (A := A) h (out e.2) j
  rwa [edgeAt_fst] at this

theorem curvesAt_bounds {i : Vtx A.n × ℕ} (h : i ∈ A.curvesAt V) :
    i.1 ∈ V ∧ A.r + A.D / 4 ≤ i.2 ∧ i.2 ≤ A.r + 2 * A.D := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp h
  refine ⟨h₁, ?_⟩
  rcases mem_insert.mp h₂ with h₂ | h₂
  · omega
  · rw [mem_singleton.mp h₂]; omega

/-- **The crossing terms lie near few cells.** -/
theorem fewCells_crossTerms (hI₁ : ∀ i ∈ I₁, 2 * i.2 ≤ 3 * A.r) (κ : ℕ) :
    G.FewCells (nbhd ((A.crossTerms exc ξ I₁ I₂).biUnion id) (κ * G.s))
      (#I₁ * curveCells κ + #I₂ * lineCells κ) := by
  classical
  set C := A.crossTerms exc ξ I₁ I₂ with hC
  set C₁ := C.filter fun Z => ∃ i ∈ I₁, A.CrossesBox i.1 i.2 Z with hC₁
  set C₂ := C.filter fun Z => ∃ i ∈ I₂, A.CrossesLine i.1 i.2 Z with hC₂
  have h₁ := A.fewCells_boxes (C := C₁) le_rfl hI₁
    (fun Z hZ => ⟨(mem_crossTerms.mp (mem_filter.mp hZ).1).1, (mem_filter.mp hZ).2⟩) κ
  have h₂ := A.fewCells_edgeLines (I := I₂) (C := C₂) le_rfl
    (fun Z hZ => ⟨(mem_crossTerms.mp (mem_filter.mp hZ).1).1, (mem_filter.mp hZ).2⟩) κ
  refine (h₁.union h₂).mono (fun x hx => ?_) le_rfl
  obtain ⟨p, hp, h₃⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hp⟩ := mem_biUnion.mp hp
  rcases (mem_crossTerms.mp hZ).2.2 with h | h
  · exact mem_union_left _ (mem_nbhd.mpr ⟨p, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZ, h⟩, hp⟩, h₃⟩)
  · exact mem_union_right _ (mem_nbhd.mpr ⟨p, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZ, h⟩, hp⟩, h₃⟩)

/-- The number of cells near the curves and lines at two junctions. -/
def seamCells (κ : ℕ) : ℕ := 4 * curveCells κ + 48 * lineCells κ

theorem fewCells_termsAt (hV : #V ≤ 2) (κ : ℕ) :
    G.FewCells (nbhd ((A.termsAt exc ξ V).biUnion id) (κ * G.s)) (seamCells κ) :=
  (fewCells_crossTerms (fun _ hi => two_mul_le_of_le (curvesAt_bounds hi).2.2) κ).mono Subset.rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (card_curvesAt_le hV))
      (Nat.mul_le_mul_right _ (card_linesAt_le hV)))

end Facts

end MeshData

namespace SeamScales
open RingData DiskData RingGeometry MeshData

section Defs
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A)
  (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n))

/-- **The end regions at the junctions in `V`**: one region for each designated line of each of these disks.
-/
def ends (j : Vtx A.n × (Fin 4 × Fin 6)) : Finset (Site L) := if j.1 ∈ V then t.lineEnd ξ j.1 j.2 else ∅

/-- The common margin of all lists of gates, a multiple of the cell size. -/
def margin {L ρ₀ : ℕ} (G : Scales L ρ₀) : ℕ := 40000 * G.M ^ 2 * G.s

end Defs

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)} {v : Vtx A.n} {l : Fin 4 × Fin 6}
  {Z : Finset (Site L)} {x : Site L} {j : Vtx A.n × (Fin 4 × Fin 6)}

theorem ends_of_mem (h : v ∈ V) : t.ends ξ V (v, l) = t.lineEnd ξ v l := if_pos h

/-- The margin is small compared with all lengths of the mesh. -/
theorem margin_le (t : SeamScales A) :
    40 * margin G ≤ A.u ∧ 16 * (3 * t.h₀ + margin G + 770 * G.M ^ 2 * G.s) ≤ A.D := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.scales
  have e : margin G = 40000 * (G.M ^ 2 * G.s) := by rw [margin]; ring
  have e' : 770 * G.M ^ 2 * G.s = 770 * (G.M ^ 2 * G.s) := by ring
  omega

/-- The number of end regions. -/
theorem card_ends_le (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (hV : #V ≤ 2) :
    #{j | (t.ends ξ V j).Nonempty} ≤ 48 := by
  have h₁ : Fintype.card (Fin 4 × Fin 6) = 24 := by simp
  refine (card_le_card (t := V ×ˢ univ) fun j hj => mem_product.mpr ⟨?_, mem_univ _⟩).trans ?_
  · by_contra h
    have h₂ := (mem_filter.mp hj).2
    rw [ends, if_neg h] at h₂
    exact not_nonempty_empty h₂
  · rw [card_product, card_univ, h₁]
    omega

/-- **Different end regions are far apart.** -/
theorem endsApart (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n)) :
    EndsApart (t.ends ξ V) (margin G) := fun i j hij x hx y hy => by
  have h₀ := A.toDiskLengths.scales
  have h₁ := t.margin_le
  by_cases hi : i.1 ∈ V
  · by_cases hj : j.1 ∈ V
    · rw [ends, if_pos hi] at hx
      rw [ends, if_pos hj] at hy
      have := dist_lineEnd (t := t) (ξ := ξ) (v := i.1) (l := i.2) (v' := j.1) (l' := j.2) hij hx hy
      omega
    · rw [ends, if_neg hj] at hy; exact absurd hy (notMem_empty y)
  · rw [ends, if_neg hi] at hx; exact absurd hx (notMem_empty x)

/-- **Few balls at the ends.** The gates near the lines and curves that come close to an end region lie in few
balls. -/
theorem inBalls_ends (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (hV : ∀ v ∈ V, v ∉ exc) (hV' : #V ≤ 2)
    (j : Vtx A.n × (Fin 4 × Fin 6)) : InBalls (A.gateSites exc ξ V ∩ thicken (t.ends ξ V j) (margin G)) 97
      ((5390 * G.M ^ 2 + 6) * (3 * t.h₀ + margin G)) := by
  have h₁ := t.scales
  have h₂ := t.margin_le
  have h₃ := card_linesAt_le (A := A) hV'
  have e : margin G = 40000 * (G.M ^ 2 * G.s) := by rw [margin]; ring
  have e' : 770 * G.M ^ 2 * G.s = 770 * (G.M ^ 2 * G.s) := by ring
  by_cases hj : j.1 ∈ V
  · rw [ends, if_pos hj]
    have h₄ := t.inBalls_markEnd (exc := exc) (ξ := ξ) (I₁ := A.curvesAt V) (I₂ := A.linesAt V)
      (κ := 770 * G.M ^ 2) (κ' := 770 * G.M ^ 2) (T := margin G) (hV _ hj) ((A.dsk j.1).line j.2)
      (fun i hi => (curvesAt_bounds hi).2) (Nat.mul_le_mul_left _ (by have := G.s_le_side 0; omega)) h₂.2
    exact h₄.mono Subset.rfl (by omega) (Nat.mul_le_mul_right _ (by omega))
  · rw [ends, if_neg hj]
    exact (InBalls.empty _ _).mono (fun x hx => absurd (mem_inter.mp hx).2 (by simp [mem_thicken])) le_rfl
      le_rfl

end Facts

end SeamScales

/-! ### The seams as a list of positions along lines -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData

/-- The ratio of the radius of the few balls at an end region to the cell size. -/
def endRatio (M Cs : ℕ) : ℕ := (5390 * M ^ 2 + 6) * (3 * Cs + 40000 * M ^ 2)

/-- The factor for the costs if the end regions are added to a list of small gates. -/
def endFactor (M Cs : ℕ) : ℕ := 1 + 97 * (2 * endRatio M Cs + 1)

/-- The cost of the seams with sites in one cell, for one unit of the strength and of the cell size. -/
def cellPrice (ρ₀ M : ℕ) : ℝ := flowConst * (324 * ρ₀ * M)

/-- The cost of the seams for one unit of length and of the strength. -/
def seamPrice (ρ₀ M Cs : ℕ) : ℝ :=
  (2 * (endFactor M Cs * (seamCells 0 * (1 + 2 * M ^ 2))) + 49 * (seamCells 0 * (1 + 3 * Cs)) : ℕ) *
    cellPrice ρ₀ M

theorem cellPrice_nonneg (ρ₀ M : ℕ) : 0 ≤ cellPrice ρ₀ M := by
  have := flowConst_nonneg
  unfold cellPrice; positivity

theorem seamPrice_nonneg (ρ₀ M Cs : ℕ) : 0 ≤ seamPrice ρ₀ M Cs :=
  mul_nonneg (Nat.cast_nonneg _) (cellPrice_nonneg ρ₀ M)

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)} {v : Vtx A.n} {Z : Finset (Site L)}
  {x : Site L} {j : Vtx A.n × (Fin 4 × Fin 6)} {l : List (Finset (Site L))} {Cs : ℕ}

/-- **The seams are kept terms that cross a curve or a line.** -/
theorem mem_termsAt_of_mem_seams (hV : ∀ v ∈ V, v ∉ exc) (hZ : Z ∈ (t.seams exc ξ).seams) (hv : v ∈ V)
    (hd : Z ⊆ (A.dsk v).disk) : Z ∈ A.termsAt exc ξ V := by
  obtain ⟨h₁, h₂⟩ := mem_seams.mp hZ
  have hZ := (G.mem_order.mp h₁).2
  have hne : Z.Nonempty := G.nonempty_of_lev_pos (G.mem_order.mp h₁).1
  have hv' := hV v hv
  -- a term that crosses a designated line of the disk at `v`
  have key : ∀ l, (A.dsk v).IsOuter (ξ v).σ Z → (A.dsk v).Crosses ((A.dsk v).line l) Z →
      Z ∈ A.termsAt exc ξ V := fun l ho hl => by
    have hr := disjoint_removed_of_subset_used (outer_subset_used hZ ho hd)
    refine mem_crossTerms.mpr ⟨hZ, (kept_iff_isOuter hv' hne hd).mpr ho, .inr ⟨_, mem_linesAt hv l.1 l.2, ?_⟩⟩
    exact (crossesMark_edgeAt_iff (central_labAt A l.2) hZ hr hd).mpr hl
  rcases h₂ with ⟨v', -, l, h₂⟩ | ⟨v', -, l, h₂⟩ | ⟨v', -, h₂⟩
  · obtain rfl := vtx_of_subset_disk hne hd (h₂.1.trans (cbox_subset v'))
    exact key l h₂.2.1 h₂.2.2.1
  · obtain rfl := vtx_of_subset_disk hne hd (h₂.1.trans (cbox_subset v'))
    exact key l h₂.2.1 h₂.2.2.1
  · obtain rfl := vtx_of_subset_disk hne hd (subset_disk_of_straddles hZ h₂)
    exact mem_crossTerms.mpr ⟨hZ, (kept_iff_isOuter hv' hne hd).mpr (isOuter_of_straddles _ hZ h₂),
      .inl ⟨_, (mem_curvesAt hv).1, crossesBox_cbox.mpr h₂⟩⟩

/-- The radius of the balls at the seams in terms of the cell size. -/
theorem radius_le (t : SeamScales A) : t.lb + ρ₀ ≤ G.M ^ 2 * G.s ∧ 768 * G.side 1 ≤ 768 * G.M ^ 2 * G.s := by
  have h₁ := t.scales
  have e : 768 * G.M ^ 2 * G.s = 768 * (G.M ^ 2 * G.s) := by ring
  omega

/-- The radius of the few balls at the end regions. -/
theorem endRadius_le (hh : t.h₀ ≤ Cs * G.s) :
    (5390 * G.M ^ 2 + 6) * (3 * t.h₀ + margin G) ≤ endRatio G.M Cs * G.s := by
  have e : endRatio G.M Cs * G.s = (5390 * G.M ^ 2 + 6) * (3 * (Cs * G.s) + 40000 * G.M ^ 2 * G.s) := by
    rw [endRatio]; ring
  rw [e, margin]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The anchors of crossing terms. -/
theorem anchor_mem_nbhd (hZ : Z ∈ A.termsAt exc ξ V) (hne : Z.Nonempty) :
    Scales.anchor Z ∈ nbhd ((A.termsAt exc ξ V).biUnion id) (0 * G.s) :=
  mem_nbhd.mpr ⟨Scales.anchor Z, mem_biUnion.mpr ⟨Z, hZ, Scales.anchor_mem hne⟩, by
    rw [Site.dist_self]; exact Nat.zero_le _⟩

/-- The costs of the seams in one cell. -/
theorem sum_cell_flow_le (H : Interaction L q ρ₀ b) (hl : l.Sublist G.order) (k : ℕ × ℕ) :
    ((l.filter fun Z => decide (G.idx 0 (Scales.anchor Z) = k)).map fun Z => flowConst * ‖H.term Z‖).sum ≤
      cellPrice ρ₀ G.M * b * G.s := by
  rw [List.sum_map_mul_left]
  exact (mul_le_mul_of_nonneg_left (G.sum_cell_le H hl k) flowConst_nonneg).trans_eq
    (by rw [cellPrice]; ring)

/-- **The seams outside of the end blocks**, for a part of the list. -/
theorem tame_small (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc) (hV' : #V ≤ 2)
    (hh : t.h₀ ≤ Cs * G.s) (hl : l.Sublist G.order) (hlow : ∀ Z ∈ l, ¬ t.IsLower exc ξ Z)
    (hc : ∀ Z ∈ l, Z ∈ A.termsAt exc ξ V) :
    Tame (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s (t.region exc ξ) (fun Z => flowConst * ‖H.term Z‖)
      l (768 * G.M ^ 2 * G.s) ((endFactor G.M Cs * (seamCells 0 * (1 + 2 * G.M ^ 2)) : ℕ) *
        (cellPrice ρ₀ G.M * b)) := by
  have hb := WeightedEvolution.strength_nonneg H
  have hp := cellPrice_nonneg ρ₀ G.M
  have hκ := flowConst_nonneg
  obtain ⟨h₁, h₂⟩ := t.radius_le
  have hne : ∀ Z ∈ l, Z.Nonempty := fun Z hZ => G.nonempty_of_lev_pos (G.mem_order.mp (hl.subset hZ)).1
  have h := Tame.of_cells (noEnds L) 0 (S := t.region exc ξ) (c := fun Z => flowConst * ‖H.term Z‖) (l := l)
    (pos := Scales.anchor) (cell := fun Z => G.idx 0 (Scales.anchor Z)) (n := seamCells 0) (a := G.M ^ 2)
    (γ := A.gateSites exc ξ V) (R := 768 * G.M ^ 2 * G.s) G.s_pos (K := cellPrice ρ₀ G.M * b) (by positivity)
    (fun Z hZ => by
      rw [region_of_not_lower (hlow Z hZ)]
      refine thicken_subset_lineSites (hc Z hZ) ?_
      have e : 770 * G.M ^ 2 * G.s = 770 * (G.M ^ 2 * G.s) := by ring
      omega)
    (fun W => (t.reach_ball_subset hl hlow W).trans (thicken_mono Subset.rfl h₂))
    (fun Z hZ x hx => by
      rw [region_of_not_lower (hlow Z hZ)] at hx
      obtain ⟨y, hy, h₃⟩ := mem_thicken.mp hx
      have h₄ := (G.mem_order.mp (hl.subset hZ)).2 y hy _ (Scales.anchor_mem (hne Z hZ))
      have := Site.dist_triangle x y (Scales.anchor Z)
      omega)
    (fun Z _ => by positivity) (sum_cell_flow_le H hl)
    ((fewCells_termsAt hV' 0).positions fun Z hZ => anchor_mem_nbhd (hc Z hZ) (hne Z hZ))
  refine (h.withEnds (E' := t.ends ξ V) (T := margin G) (n := 97) (endRadius_le hh)
    (t.inBalls_ends ξ hV hV')).mono_const (le_of_eq ?_)
  rw [endFactor]; push_cast; ring

open Classical in
/-- The end region of a seam in an end block. -/
def endOf (t : SeamScales A) (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n)) (Z : Finset (Site L)) :
    Vtx A.n × (Fin 4 × Fin 6) :=
  if h : ∃ j : Vtx A.n × (Fin 4 × Fin 6), j.1 ∈ V ∧ (A.dsk j.1).Lower (ξ j.1).σ t.h₀ j.2 Z then h.choose
  else (0, (0, 0))

theorem endOf_spec (h : ∃ j : Vtx A.n × (Fin 4 × Fin 6), j.1 ∈ V ∧ (A.dsk j.1).Lower (ξ j.1).σ t.h₀ j.2 Z) :
    (t.endOf ξ V Z).1 ∈ V ∧
      (A.dsk (t.endOf ξ V Z).1).Lower (ξ (t.endOf ξ V Z).1).σ t.h₀ (t.endOf ξ V Z).2 Z := by
  rw [endOf, dif_pos h]
  exact h.choose_spec

/-- **The seams in the end blocks**, for a part of the list. -/
theorem tame_lower (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc) (hV' : #V ≤ 2)
    (hh : t.h₀ ≤ Cs * G.s) (hl : l.Sublist G.order) (hlow : ∀ Z ∈ l, ∃ j : Vtx A.n × (Fin 4 × Fin 6),
      j.1 ∈ V ∧
      (A.dsk j.1).Lower (ξ j.1).σ t.h₀ j.2 Z) (hc : ∀ Z ∈ l, Z ∈ A.termsAt exc ξ V) :
    Tame (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s (t.region exc ξ) (fun Z => flowConst * ‖H.term Z‖)
      l
      0 ((49 * (seamCells 0 * (1 + 3 * Cs)) : ℕ) * (cellPrice ρ₀ G.M * b)) := by
  classical
  have hb := WeightedEvolution.strength_nonneg H
  have hp := cellPrice_nonneg ρ₀ G.M
  have hκ := flowConst_nonneg
  have hne : ∀ Z ∈ l, Z.Nonempty := fun Z hZ => G.nonempty_of_lev_pos (G.mem_order.mp (hl.subset hZ)).1
  have hd : ∀ Z ∈ l, DiamLE Z ρ₀ := fun Z hZ => (G.mem_order.mp (hl.subset hZ)).2
  refine (Tame.of_ends (A.gateSites exc ξ V) (t.endOf ξ V) (n := 48) (K := (seamCells 0 * (1 + 3 * Cs) : ℕ) *
    (cellPrice ρ₀ G.M * b)) (by positivity) (fun Z hZ => ?_) (t.endsApart ξ V)
    (EndsLE.of_card (t.card_ends_le ξ hV') 0 G.s univ) (fun Z _ => by positivity) fun j => ?_).mono_const
      (le_of_eq (by push_cast; ring))
  · obtain ⟨h₁, h₂⟩ := endOf_spec (hlow Z hZ)
    rw [region_of_lower (hd Z hZ) (hV _ h₁) h₂]
    exact (ends_of_mem h₁).symm.subset
  · -- the costs at one end
    set l' := l.filter fun Z => decide (t.endOf ξ V Z = j) with hl'
    have hl₁ : l'.Sublist l := List.filter_sublist
    set W := t.markStart ξ j.1 ((A.dsk j.1).line j.2) with hW
    have hmem : ∀ Z ∈ l', Scales.anchor Z ∈ W := fun Z hZ => by
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hZ
      have h₃ := (endOf_spec (hlow Z h₁)).2
      rw [of_decide_eq_true h₂] at h₃
      exact h₃.subset_lineStart t.w_le (hd Z h₁) (Scales.anchor_mem (hne Z h₁))
    have h₁ := costOn_eq_sum (S := fun Z => {Scales.anchor Z}) (c := fun Z => flowConst * ‖H.term Z‖)
      (l := l') (A := W) fun Z hZ => by rw [disjoint_singleton_left, not_not]; exact hmem Z hZ
    have h₂ := costOn_le_card_mul (S := fun Z => {Scales.anchor Z}) (c := fun Z => flowConst * ‖H.term Z‖)
      (l := l') (A := W) (cell := fun Z => G.idx 0 (Scales.anchor Z))
      (Q := (W ∩ nbhd ((A.termsAt exc ξ V).biUnion id) (0 * G.s)).image (G.idx 0)) (fun Z _ => by positivity)
      (fun Z hZ _ => mem_image_of_mem _ (mem_inter.mpr ⟨hmem Z hZ,
        anchor_mem_nbhd (hc Z (hl₁.subset hZ)) (hne Z (hl₁.subset hZ))⟩))
      (sum_cell_flow_le H (hl₁.trans hl))
    rw [h₁] at h₂
    refine h₂.trans ?_
    have h₃ := fewCells_termsAt (A := A) (exc := exc) (ξ := ξ) hV' 0 W (3 * t.h₀) (t.diamLE_markStart ξ _ _)
    have h₄ : 3 * t.h₀ / G.s ≤ 3 * Cs := Nat.div_le_of_le_mul (by
      calc 3 * t.h₀ ≤ 3 * (Cs * G.s) := Nat.mul_le_mul_left _ hh
        _ = G.s * (3 * Cs) := by ring)
    have h₅ : #((W ∩ nbhd ((A.termsAt exc ξ V).biUnion id) (0 * G.s)).image (G.idx 0)) ≤
        seamCells 0 * (1 + 3 * Cs) := h₃.trans (Nat.mul_le_mul_left _ (by omega))
    calc _ ≤ ((seamCells 0 * (1 + 3 * Cs) : ℕ) : ℝ) * (cellPrice ρ₀ G.M * b * G.s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h₅) (by positivity)
      _ = _ := by ring

/-- **The seams at two disks as positions along lines.** The regions are those of the restoration, and the
costs are those of the steps of the flow. This holds for every part of the list of seams that lies in the
disks at the junctions in `V`. -/
theorem tame_seams (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc) (hV' : #V ≤ 2)
    (hh : t.h₀ ≤ Cs * G.s) (hl : l.Sublist (t.seams exc ξ).seams)
    (hd : ∀ Z ∈ l, ∃ v ∈ V, Z ⊆ (A.dsk v).disk) :
    Tame (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s (t.region exc ξ) (fun Z => flowConst * ‖H.term Z‖)
      l (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) := by
  have hc : ∀ Z ∈ l, Z ∈ A.termsAt exc ξ V := fun Z hZ => by
    obtain ⟨v, hv, h⟩ := hd Z hZ
    exact mem_termsAt_of_mem_seams hV (hl.subset hZ) hv h
  obtain ⟨l₁, l', rfl, hl₁, hl'⟩ := List.sublist_append_iff.mp hl
  obtain ⟨l₂, l₃, rfl, hl₂, hl₃⟩ := List.sublist_append_iff.mp hl'
  have hE := t.endsApart ξ V
  have hM : margin G = 40000 * G.M ^ 2 * G.s := rfl
  have e : ∀ n, n * G.M ^ 2 * G.s = n * (G.M ^ 2 * G.s) := fun n => by ring
  have h₁ := t.tame_small H hV hV' hh (hl₁.trans List.filter_sublist) (fun Z hZ => by
    obtain ⟨h₁, h₂⟩ := mem_upper.mp (hl₁.subset hZ)
    exact not_lower_of_upper (G.mem_order.mp h₁).2 h₂) fun Z hZ => hc Z (List.mem_append_left _ hZ)
  have h₂ := t.tame_lower H hV hV' hh (hl₂.trans List.filter_sublist) (fun Z hZ => by
    obtain ⟨h₁, v, hv, l, h₂⟩ := mem_lower.mp (hl₂.subset hZ)
    obtain ⟨v', hv', h₃⟩ := hd Z (List.mem_append_right _ (List.mem_append_left _ hZ))
    obtain rfl := vtx_of_subset_disk h₂.2.1.nonempty h₃ (h₂.1.trans (cbox_subset v))
    exact ⟨(v', l), hv', h₂⟩) fun Z hZ => hc Z (List.mem_append_right _ (List.mem_append_left _ hZ))
  have h₃ := t.tame_small H hV hV' hh (hl₃.trans List.filter_sublist) (fun Z hZ => by
    obtain ⟨h₁, h₂⟩ := mem_curve.mp (hl₃.subset hZ)
    exact not_lower_of_curve (G.mem_order.mp h₁).2 h₂)
    fun Z hZ => hc Z (List.mem_append_right _ (List.mem_append_right _ hZ))
  have h₄ := h₁.append (h₂.append h₃ (hE.mono (by rw [hM, e, e]; omega))) (hE.mono (by rw [hM, e, e]; omega))
  refine h₄.mono Subset.rfl le_rfl le_rfl (by rw [e, e]; omega) (le_of_eq ?_)
  rw [seamPrice]; push_cast; ring

end Facts

end SeamScales

/-! ### Lists of gates near some junctions -/

namespace MeshData
open RingData DiskData RingGeometry

section Total
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {exc : Finset (Vtx A.n)}
  {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)} {v : Vtx A.n} {Z : Finset (Site L)} {x : Site L}

/-- **All gates near two junctions lie in two balls** of radius `2 m`. -/
theorem inBalls_gateSites (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q)
    (hzw : 1600 * (G.M ^ 2 * G.s) ≤ A.u) (hV : #V ≤ 2) : InBalls (A.gateSites exc ξ V) 2 (2 * A.m) := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  refine ⟨V.image A.center, card_image_le.trans hV, fun x hx => ?_⟩
  obtain ⟨p, hp, h₁⟩ := mem_thicken.mp hx
  obtain ⟨Z, hZ, hp⟩ := mem_biUnion.mp hp
  obtain ⟨hZ, -, hc⟩ := mem_crossTerms.mp hZ
  have e : 770 * G.M ^ 2 * G.s = 770 * (G.M ^ 2 * G.s) := by ring
  suffices h : ∃ v ∈ V, Site.dist p (A.center v) ≤ A.m + A.r + ρ₀ + 1 by
    obtain ⟨v, hv, h₂⟩ := h
    have := Site.dist_triangle x p (A.center v)
    exact mem_thicken.mpr ⟨_, mem_image_of_mem _ hv, by omega⟩
  rcases hc with ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
  · obtain ⟨h₂, -, h₃⟩ := curvesAt_bounds hi
    have h₄ := (rho_of_cross_box hZ hc hp).2
    have h₅ : (A.dsk i.1).rho (A.center i.1) = 0 := by
      change supDist (A.center i.1) (A.center i.1) = 0
      rw [supDist, sub_self, sub_self, cyc_zero]; rfl
    have h₆ := A.dist_le_of_rho_le (v := i.1) (R := 2 * A.r) (p := p) (q := A.center i.1) (by omega)
      (by omega)
    exact ⟨i.1, h₂, by omega⟩
  · obtain ⟨⟨v, f, j⟩, hv, rfl⟩ := mem_image.mp hi
    have hv := (mem_product.mp hv).1
    dsimp only at hc hv ⊢
    refine ⟨v, hv, ?_⟩
    obtain ⟨p₀, hp₀, h₂, h₃⟩ := tr_le_of_crossesMark hZ hc
    have hk := central_labAt A j (edgeAt v f)
    have h₄ := hZ p hp p₀ hp₀
    have h₅ := Site.dist_triangle p p₀ (A.center v)
    have h₆ := dist_eq (edgeAt v f).2 p₀ (A.center v)
    have h₇ := disp_of_col h₂
    have h₈ := disp_of_col' h₂
    have h₉ := (len_bounds (A := A) (lon (edgeAt v f).2 (edgeAt v f).1)).2
    have e₁ : ∀ b, lon b (A.center v) = A.start (lon b v) ∧ tra b (A.center v) = A.start (tra b v) :=
      fun b => by cases b <;> exact ⟨rfl, rfl⟩
    have h₁₀ : cyc (tra (edgeAt v f).2 p₀ - A.start (tra (edgeAt v f).2 (edgeAt v f).1)) =
        (A.tr (edgeAt v f) p₀).natAbs := rfl
    rw [(e₁ _).1, (e₁ _).2] at h₆
    rcases edgeAt_spec v f with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at h₇ h₈ h₉ h₁₀
      have h₁₁ : cyc (lon (edgeAt v f).2 p₀ - A.start (lon (edgeAt v f).2 v)) =
        ((lon (edgeAt v f).2 p₀ - A.start (lon (edgeAt v f).2 v)).valMinAbs).natAbs := rfl
      omega
    · have h₁₂ := lon_tip (edgeAt v f)
      have h₁₃ := tra_tip (edgeAt v f)
      rw [h] at h₁₂ h₁₃
      rw [← h₁₂] at h₈
      rw [← h₁₃] at h₁₀
      have h₁₁ : cyc (lon (edgeAt v f).2 p₀ - A.start (lon (edgeAt v f).2 v)) =
        ((lon (edgeAt v f).2 p₀ - A.start (lon (edgeAt v f).2 v)).valMinAbs).natAbs := rfl
      omega

end Total

end MeshData

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality

/-- **A list of gates near the junctions in `V`.** The gates form a tame list: the small gates lie near the
closed curves about these junctions or near the designated lines of the edges at these junctions, and the
other gates lie in the end regions of these lines. The radius of the cones is `R`, and the costs are at most
`K` per unit length. -/
structure GateList {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A)
    (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n)) (N : List (Gate (Site L) q))
    (R : ℕ) (K : ℝ) : Prop where
  tame : TameList (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s N R K
  /-- The total cost. -/
  total : (N.map logCost).sum ≤ 10 * K * A.m

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}
  {N N' : List (Gate (Site L) q)} {R R' : ℕ} {K K' κ₀ : ℝ} {Cs : ℕ} {ι : Type*} {S : ι →
    Finset (Site L)} {c : ι → ℝ}
  {l : List ι} {g : ι → Gate (Site L) q}

/-- **Gates at positions along lines.** -/
theorem GateList.of_tame (t : SeamScales A) (hV : #V ≤ 2)
    (h : Tame (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s S c l R K) (hne : ∀ i ∈ l, (S i).Nonempty)
    (hS : ∀ i ∈ l, (g i).supp ⊆ S i) (hc : ∀ i ∈ l, (g i).CostLE (c i)) : t.GateList exc ξ V
    (l.map g) R K where
  tame := h.gates hS hc
  total := by
    have h₀ := A.toDiskLengths.scales
    have h₀' := A.sizes
    have h₁ := t.scales
    have h₂ := h.sum_le_of_ends hne (A.inBalls_gateSites exc ξ (by omega) hV) (t.card_ends_le ξ hV)
    have h₃ := h.nonneg
    have h₄ : ((l.map g).map logCost).sum ≤ (l.map c).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun i hi => logCost_le (hc i hi) (h.cost_nonneg i hi)
    have h₅ : 2 * (2 * (2 * A.m) + G.s) + 48 * G.s ≤ 10 * A.m := by have := G.s_le_side 0; omega
    refine (h₄.trans h₂).trans ?_
    calc _ ≤ (10 * A.m : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast h₅) h₃
      _ = _ := by ring

namespace GateList

theorem nil (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (V : Finset (Vtx A.n)) :
    t.GateList exc ξ V [] 0 0 := ⟨Tame.nil _ _ _ _ _ _ _ le_rfl, by simp⟩

theorem nonneg (h : t.GateList exc ξ V N R K) : 0 ≤ K := h.tame.nonneg

theorem mono (h : t.GateList exc ξ V N R K) (hR : R ≤ R') (hK : K ≤ K') : t.GateList exc ξ V N R' K' where
  tame := h.tame.mono Subset.rfl le_rfl le_rfl hR hK
  total := h.total.trans (by gcongr)

theorem append (h : t.GateList exc ξ V N R K) (h' : t.GateList exc ξ V N' R' K') (hR : R + R' ≤ margin G) :
    t.GateList exc ξ V (N ++ N') (R + R') (K + K') where
  tame := h.tame.append h'.tame ((t.endsApart ξ V).mono hR)
  total := by
    rw [List.map_append, List.sum_append]
    exact (add_le_add h.total h'.total).trans (le_of_eq (by ring))

/-- The gates of the inverse product. -/
theorem inverse (h : t.GateList exc ξ V N R K) : t.GateList exc ξ V (N.reverse.map Gate.symm) R K where
  tame := TameList.inverse h.tame
  total := by
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    exact (le_of_eq (congrArg List.sum (List.map_congr_left fun g _ => logCost_symm g))).trans h.total

/-- The gates of the ratio of two products. -/
theorem ratio (h' : t.GateList exc ξ V N' R' K') (h : t.GateList exc ξ V N R K) (hR : R' + R ≤ margin G) :
    t.GateList exc ξ V (N'.reverse.map Gate.symm ++ N) (R' + R) (K' + K) := h'.inverse.append h hR

/-- The adjoints of the inverse gates. The product of this list is `(ginv N)ᴴ`. -/
theorem adjSymm (h : t.GateList exc ξ V N R K) : t.GateList exc ξ V (N.map fun g => g.adj.symm) R K where
  tame := TameList.map_adj_symm h.tame
  total := by
    have h₁ : ∀ g : Gate (Site L) q, logCost g.adj.symm = logCost g := fun g => by
      rw [logCost_symm, logCost_adj]
    have h₂ : (N.map fun g => g.adj.symm).map logCost = N.map logCost := by
      rw [List.map_map]
      exact List.map_congr_left fun g _ => h₁ g
    rw [h₂]
    exact h.total

/-- **The norm of the product.** -/
theorem norm_le (h : t.GateList exc ξ V N R K) :
    ‖gprod N‖ ≤ Real.exp (10 * K * A.m) ∧ ‖ginv N‖ ≤ Real.exp (10 * K * A.m) := norm_le_exp_sum N h.total

/-- **The cost of the product as one gate.** -/
theorem costLE (h : t.GateList exc ξ V N R K) : (Gate.ofList N).CostLE (10 * K * A.m) := h.norm_le

/-- **The hypothesis of the locality theorem.** -/
theorem lineGates (h : t.GateList exc ξ V N R K) (ht : t.Tight Cs) (hκ₀ : 0 ≤ κ₀)
    (hs : cellConst ρ₀ (770 * G.M ^ 2) 48 48 (40000 * G.M ^ 2) Cs κ₀ * (1 + b) ≤ Real.log G.s) (hV : #V ≤ 2)
    (hR : R ≤ margin G) (hK : K ≤ κ₀ * (1 + b)) : t.LineGates exc ξ (A.curvesAt V) (A.linesAt V)
    (t.ends ξ V) N
      (770 * G.M ^ 2) 48 48 (40000 * G.M ^ 2) Cs κ₀ b where
  tight := ht
  cells := hs
  curves _ hi := (curvesAt_bounds hi).2
  lines := card_linesAt_le hV
  ends := t.card_ends_le ξ hV
  slope := hκ₀
  gates := ⟨margin G, R, K, h.tame, hR, hR, hK⟩

/-- **Costs seen from sets of bounded diameter**, the hypothesis of `oriented_errors`. -/
theorem alongLines (h : t.GateList exc ξ V N R K) (hV : #V ≤ 2) (hR : R ≤ margin G) (X : Finset (Site L)) :
    AlongLines N X ((1 + 2 * (40000 * G.M ^ 2 : ℕ) + 48) * K) G.s :=
  TameList.alongLines h.tame hR (n := 48) hR (EndsLE.of_card (t.card_ends_le ξ hV) _ _ _)

end GateList

/-! ### The operators of the base -/

variable {H : Interaction L q ρ₀ b} {Z : Finset (Site L)}

open Classical in
/-- The atoms of the base in a part of the replaced amplitude are the terms of the interaction with this
condition. -/
def BaseTerm (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) →
      Prop)
    (Z : Finset (Site L)) : Prop := (t.seams exc ξ).Old Z ∧ B Z ∧ A.Kept exc ξ Z

instance (t : SeamScales A) (exc : Finset (Vtx A.n)) (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) :
    DecidablePred (t.BaseTerm exc ξ B) := fun _ => Classical.dec _

/-- **The base of a part of the replaced amplitude** consists of terms of the interaction. -/
theorem base_keep_eq (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) [DecidablePred B] :
    (t.seams exc ξ).base ((t.ops exc ξ H).keep B) = G.ops (H.only (t.BaseTerm exc ξ B)) := by
  ext1 Z
  change (if (t.seams exc ξ).Old Z then (if B Z then A.kop H exc ξ Z else 0) else 0) =
    (H.only (t.BaseTerm exc ξ B)).term Z
  by_cases ho : (t.seams exc ξ).Old Z
  · rw [if_pos ho]
    have hf : A.fieldAt exc ξ Z = 0 := by
      by_contra h
      obtain ⟨v, hv, a, h⟩ := fieldAt_ne_zero h
      exact ho.1 (mem_extra.mpr ⟨v, hv, .inl ⟨a, h⟩⟩)
    by_cases hB : B Z
    · rw [if_pos hB, kop, hf, sub_zero]
      by_cases hk : A.Kept exc ξ Z
      · rw [if_pos hk, Interaction.only_term_of_pos (show t.BaseTerm exc ξ B Z from ⟨ho, hB, hk⟩)]
      · rw [if_neg hk, Interaction.only_term_of_neg fun h : t.BaseTerm exc ξ B Z => hk h.2.2]
    · rw [if_neg hB, Interaction.only_term_of_neg fun h : t.BaseTerm exc ξ B Z => hB h.2.1]
  · rw [if_neg ho, Interaction.only_term_of_neg fun h : t.BaseTerm exc ξ B Z => ho h.1]

end Facts

end SeamScales

namespace MeshLists
variable {V' : Type*} [Fintype V'] [DecidableEq V'] {q : ℕ}

/-- Two lists with the same product define the same similarity. -/
theorem ginv_congr {N N' : List (Gate V' q)} (h : gprod N = gprod N') : ginv N = ginv N' :=
  calc ginv N = ginv N * (gprod N' * ginv N') := by rw [gprod_mul_ginv, Matrix.mul_one]
    _ = ginv N * gprod N * ginv N' := by rw [h, Matrix.mul_assoc]
    _ = ginv N' := by rw [ginv_mul_gprod, Matrix.one_mul]

end MeshLists

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality MeshLists

section Facts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}
  {l : List (Finset (Site L))} {g : Finset (Site L) → Gate (Site L) q} {B : Finset (Site L) → Prop}
  [DecidablePred B] {Z : Finset (Site L)} {Cs : ℕ}

/-- The values of a part of the operators at terms of small diameter. -/
theorem norm_keep_le (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (B : Finset (Site L) → Prop) [DecidablePred B] (hZ : DiamLE Z ρ₀) :
    ‖(t.ops exc ξ H).keep B Z‖ ≤ ‖H.term Z‖ := by
  change ‖if B Z then A.kop H exc ξ Z else 0‖ ≤ _
  split_ifs
  · by_cases h : A.Kept exc ξ Z
    · rw [kop_of_kept hZ h]
    · rw [kop_of_not_kept hZ h, norm_zero]; exact norm_nonneg _
  · rw [norm_zero]; exact norm_nonneg _

/-- **The steps at the seams.** Let the nonzero seams in a part of the list lie in the disks at the junctions
in `V`. Then the product of gates with the regions and the costs of the steps is the product of a list of
gates near these junctions. The gates at the zero operators are left out. -/
theorem exists_gateList_seams (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc)
    (hV' : #V ≤ 2) (hh : t.h₀ ≤ Cs * G.s) (hl : l.Sublist (t.seams exc ξ).seams)
    (hd : ∀ Z ∈ l, (t.ops exc ξ H).keep B Z ≠ 0 → ∃ v ∈ V, Z ⊆ (A.dsk v).disk)
    (hS : ∀ Z ∈ l, (g Z).supp ⊆ t.region exc ξ Z)
    (hc : ∀ Z ∈ l, (g Z).CostLE (flowConst * ‖(t.ops exc ξ H).keep B Z‖))
    (h₁ : ∀ Z ∈ l, (t.ops exc ξ H).keep B Z = 0 → (g Z).op = 1) :
    ∃ N, t.GateList exc ξ V N (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) ∧
      gprod N = gprod (l.map g) := by
  classical
  have hκ := flowConst_nonneg
  set l' := l.filter fun Z => decide ((t.ops exc ξ H).keep B Z ≠ 0) with hl'
  have hsub : l'.Sublist l := List.filter_sublist
  have hmem : ∀ Z ∈ l', Z ∈ l ∧ (t.ops exc ξ H).keep B Z ≠ 0 := fun Z hZ => by
    obtain ⟨h₂, h₃⟩ := List.mem_filter.mp hZ
    exact ⟨h₂, of_decide_eq_true h₃⟩
  have hdiam : ∀ Z ∈ l', DiamLE Z ρ₀ := fun Z hZ =>
    (G.mem_order.mp (mem_seams.mp (hl.subset (hmem Z hZ).1)).1).2
  have h₂ := (t.tame_seams H hV hV' hh (hsub.trans hl) fun Z hZ => hd Z (hmem Z hZ).1 (hmem Z hZ).2).anti
    (S' := t.region exc ξ) (c' := fun Z => flowConst * ‖(t.ops exc ξ H).keep B Z‖) (fun _ _ => Subset.rfl)
    (fun Z hZ => mul_le_mul_of_nonneg_left (norm_keep_le t H exc ξ B (hdiam Z hZ)) hκ) fun Z _ =>
    by positivity
  refine ⟨l'.map g, GateList.of_tame t hV' h₂ (fun Z hZ => ?_) (fun Z hZ => hS Z (hmem Z hZ).1)
    (fun Z hZ => hc Z (hmem Z hZ).1), RegularAmplitude.gprod_map_filter _ g l fun Z hZ h => h₁ Z hZ ?_⟩
  · have h₃ := (mem_seams.mp (hl.subset (hmem Z hZ).1)).1
    exact (G.nonempty_of_lev_pos (G.mem_order.mp h₃).1).mono (subset_region (hdiam Z hZ))
  · by_contra h₃
    exact absurd h (by simp [h₃])

/-- **The steps at seams in the disks at the junctions in `V`**, for either kernel. -/
theorem gateList_steps (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc) (hV' : #V ≤ 2)
    (hh : t.h₀ ≤ Cs * G.s) (hl : l.Sublist (t.seams exc ξ).seams) (hd : ∀ Z ∈ l, ∃ v ∈ V, Z ⊆ (A.dsk v).disk)
    (B : Finset (Site L) → Prop) [DecidablePred B] {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    t.GateList exc ξ V (l.map (((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).gate hν))
      (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) := by
  have hκ := flowConst_nonneg
  have hdiam : ∀ Z ∈ l, DiamLE Z ρ₀ := fun Z hZ => (G.mem_order.mp (mem_seams.mp (hl.subset hZ)).1).2
  have h₁ := (t.tame_seams H hV hV' hh hl hd).anti (S' := t.region exc ξ)
    (c' := fun Z => flowConst * ‖(t.ops exc ξ H).keep B Z‖) (fun _ _ => Subset.rfl)
    (fun Z hZ => mul_le_mul_of_nonneg_left (norm_keep_le t H exc ξ B (hdiam Z hZ)) hκ) fun Z _ =>
    by positivity
  exact GateList.of_tame t hV' h₁ (fun Z hZ => (G.nonempty_of_lev_pos (G.mem_order.mp
      (mem_seams.mp (hl.subset hZ)).1).1).mono (subset_region (hdiam Z hZ)))
    (fun Z hZ => ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).gate_supp_subset hν (hl.subset hZ))
    fun Z _ => ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).gate_costLE hν Z

end Facts

end SeamScales

/-! ### The right gates -/

open MeshData SeamScales in
/-- **The right gates of the base** at anchors near the curves and lines of two junctions. -/
theorem exists_tame_base (ρ₀ M Cs : ℕ) : ∃ C₀ κ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.h₀ ≤ Cs * G.s → (∀ v ∈ V, v ∉ exc) → #V ≤ 2 →
        ∀ {l : List (Finset (Site L))}, l.Sublist G.order →
          (∀ Z ∈ l, G.patch Z ⊆ nbhd ((A.termsAt exc ξ V).biUnion id) (769 * M ^ 2 * G.s)) →
            Tame (A.gateSites exc ξ V) (t.ends ξ V) (margin G) G.s G.patch
              (fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) l (768 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_tame_right ρ₀ M (seamCells (769 * M ^ 2))
  refine ⟨C₀, endFactor M Cs * κ, hC₀, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ V hM hs hh hV hV' l hl hp
  subst hM
  have h₂ := h₁ H G rfl hs hl (fewCells_termsAt (A := A) (exc := exc) (ξ := ξ) hV' (769 * G.M ^ 2))
    (fun Z hZ => hp Z hZ (G.anchor_mem_patch Z)) (γ := A.gateSites exc ξ V)
    (fun Z hZ => (hp Z hZ).trans (by
      rw [gateSites, lineSites, nbhd_eq_thicken]
      exact thicken_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))))) 0
  refine (h₂.withEnds (E' := t.ends ξ V) (T := margin G) (n := 97) (endRadius_le hh)
    (t.inBalls_ends ξ hV hV')).mono_const (le_of_eq ?_)
  rw [endFactor]; push_cast; ring

/-! ### The ratio lists of the cuts -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality MeshLists

section Reach
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}
  {e : Edg A.n} {v : Vtx A.n} {C : Finset (Finset (Site L))} {Z : Finset (Site L)}

/-- **The zone of a cut along the lines of an edge**, for the left and for the right gates. The terms in `C`
cross designated lines of the edge `e`. -/
theorem zone_lines (t : SeamScales A) (q : ℕ) (ξ : ∀ v, Cfg (A.dsk v) q) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    (hC : ∀ Z ∈ C, ∃ j, Z ∈ A.lcut exc ξ e j) :
    (t.leftRule exc ξ).zone C ⊆ univ.biUnion (fun j => t.lineZone ξ e j) ∧
      (t.rightRule exc ξ).zone C ⊆ univ.biUnion fun j => t.lineZone ξ e j := by
  classical
  have h₃ : C ∪ suppUnion (A.lcut exc ξ e) (univ : Finset (Fin 6)).toList =
      suppUnion (A.lcut exc ξ e) (univ : Finset (Fin 6)).toList := union_eq_right.mpr fun Z hZ => by
    obtain ⟨j, hj⟩ := hC Z hZ
    exact mem_suppUnion.mpr ⟨j, by simp, hj⟩
  have key : ∀ Λ : (t.seams exc ξ).full.Layout, (∀ j, Λ.zone (A.lcut exc ξ e j) ⊆ t.lineZone ξ e j) →
      Λ.zone C ⊆ univ.biUnion fun j => t.lineZone ξ e j := fun Λ hΛ => by
    have h₄ := Λ.zone_union (C₁ := C) (C₂ := suppUnion (A.lcut exc ξ e) (univ : Finset (Fin 6)).toList)
    rw [h₃] at h₄
    refine (show Λ.zone C ⊆ Λ.zone (suppUnion (A.lcut exc ξ e) (univ : Finset (Fin 6)).toList) by
      rw [h₄]; exact subset_union_left).trans ?_
    rw [Layout.zone_suppUnion]
    exact suppUnion_subset_iff.mpr fun j _ => (hΛ j).trans
      (subset_biUnion_of_mem (fun j => t.lineZone ξ e j) (mem_univ j))
  exact ⟨key _ fun j => (t.zone_lcut h₁ h₂ j).1, key _ fun j => (t.zone_lcut h₁ h₂ j).2⟩

/-- **The seams that are reached from the lines of an edge** lie in the disks at the two ends of the edge. -/
theorem vtx_of_region_subset (t : SeamScales A) (hZ : Z ∈ (t.seams exc ξ).seams)
    (h : t.region exc ξ Z ⊆ univ.biUnion fun j => t.lineZone ξ e j) :
    ∃ v ∈ ({e.1, tip e} : Finset (Vtx A.n)), Z ⊆ (A.dsk v).disk := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨v, -, ⟨x, hx⟩, h₁, -⟩ := exists_vtx_of_mem_seams hZ
  have hd := (G.mem_order.mp (mem_seams.mp hZ).1).2
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp (h (subset_region hd hx))
  obtain ⟨h₂, h₃, -⟩ := mem_markStrip.mp (t.lineZone_subset_strip ξ e j hj)
  have h₄ := central_labAt A j e
  have h₅ := rho_le_of_mem (h₁ hx)
  refine ⟨v, ?_, h₁⟩
  rcases vtx_of_near_axis (v := v) h₂ (by omega) (by omega) with rfl | rfl <;> simp

/-- **The anchors reached from a cut along the lines of an edge**: anchors of the base near the terms in `C`,
and seams in the disks at the two ends of the edge. The regions of the base are given by a layout `Λ₀`. -/
theorem reach_lines (t : SeamScales A) {Λ₀ : G.schedule.Layout}
    (hz : Λ₀.zone C ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s))
    (hz' : ((t.seams exc ξ).glueLayout Λ₀ (t.seams exc ξ).seamLayout).zone C ⊆
      univ.biUnion fun j => t.lineZone ξ e j) : ∃ l₀ l₁ : List (Finset (Site L)),
      ((t.seams exc ξ).glueLayout Λ₀ (t.seams exc ξ).seamLayout).reach C = l₀ ++ l₁ ∧ l₀.Sublist G.order ∧
      (∀ Z ∈ l₀, (t.seams exc ξ).Old Z ∧ Λ₀.Ω Z ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s)) ∧
      l₁.Sublist (t.seams exc ξ).seams ∧
      ∀ Z ∈ l₁, ∃ v ∈ ({e.1, tip e} : Finset (Vtx A.n)), Z ⊆ (A.dsk v).disk := by
  have hr := (t.seams exc ξ).reach_glue (Λ₀ := Λ₀) (Λ₁ := (t.seams exc ξ).seamLayout) C
  have hs₀ : ((Λ₀.sub (t.seams exc ξ).Old).reach C).Sublist (G.schedule.sub (t.seams exc ξ).Old).order :=
    Layout.reach_sublist _ _
  have hs₁ : ((t.seams exc ξ).reachSeams (t.seams exc ξ).seamLayout C
      ((Λ₀.sub (t.seams exc ξ).Old).zone C)).Sublist (t.seams exc ξ).seams := reached_sublist _ _ _ _
  refine ⟨_, _, hr, hs₀.trans List.filter_sublist, fun Z hZ => ?_, hs₁, fun Z hZ => ?_⟩
  · obtain ⟨h₃, h₄⟩ := mem_sub_order.mp (hs₀.subset hZ)
    exact ⟨h₄, ((Layout.region_subset_zone (Λ := Λ₀.sub (t.seams exc ξ).Old) hZ).trans
      ((Λ₀.sub_subset _).1 C)).trans hz⟩
  · have h₃ := hs₁.subset hZ
    refine t.vtx_of_region_subset h₃ (Subset.trans ?_ hz')
    have h₄ : Z ∈ ((t.seams exc ξ).glueLayout Λ₀ (t.seams exc ξ).seamLayout).reach C := by
      rw [hr]; exact List.mem_append_right _ hZ
    have h₅ := Layout.region_subset_zone h₄
    rwa [Seams.region_glue_seam h₃] at h₅

end Reach

end SeamScales

section
open MeshData SeamScales MeshLists

/-- A ratio list as the list of the inverse followed by a list. -/
theorem MeshLists.ratioList_eq {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ}
    {σ : Schedule V ι} (R : GateRule σ q) (k' k : σ.Ops q) (C : Finset ι) : R.ratioList k' k C =
      ((R.reach C).map (R.gate k')).reverse.map Gate.symm ++ (R.reach C).map (R.gate k) := by
  rw [GateRule.ratioList, ← List.map_reverse, List.map_map]; rfl

/-- The junctions at the two ends of an edge between opened disks. -/
theorem MeshLists.ends_notMem {n : ℕ} {exc : Finset (Vtx n)} {e : Edg n} (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    ∀ v ∈ ({e.1, tip e} : Finset (Vtx n)), v ∉ exc := fun v hv => by
  rcases mem_insert.mp hv with rfl | hv
  exacts [h₁, mem_singleton.mp hv ▸ h₂]

/-- The terms that cross the lines of an edge. -/
theorem MeshData.lines_subset_termsAt {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
    {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {C : Finset (Finset (Site L))}
    (hC : ∀ Z ∈ C, ∃ j, Z ∈ A.lcut exc ξ e j) : C ⊆ A.termsAt exc ξ {e.1, tip e} := fun Z hZ => by
  obtain ⟨j, hj⟩ := hC Z hZ
  obtain ⟨h₃, h₄, h₅⟩ := mem_mcut.mp hj
  exact mem_crossTerms.mpr ⟨h₃, h₄, .inr ⟨_, mem_linesAt_of_edge (by simp) j, h₅⟩⟩

/-- The zones of such terms for the gates of the base. -/
theorem MeshData.zone_base_lines {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
    {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n} {C : Finset (Finset (Site L))}
    (hC : ∀ Z ∈ C, ∃ j, Z ∈ A.lcut exc ξ e j) {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    (G.stepRule (q := q) hν).zone C ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) ∧
      (G.tiltRule (q := q)).zone C ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) :=
  G.zone_subset (fun Z hZ => by
    obtain ⟨j, hj⟩ := hC Z hZ
    exact (G.mem_order.mp (mem_order_of_mem_mcut hj)).1) hν

/-- **The gate at the boundary of a disk**, as a list of gates. The product of the list is `A.dg H v`. -/
def MeshData.boundaryList {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ}
    (H : Interaction L q ρ₀ b) (v : Vtx A.n) : List (Gate (Site L) q) :=
  G.tiltRule.ratioList ((G.ops H).cut (A.dcut v)) (G.ops H) (A.dcut v)

theorem MeshData.gprod_boundaryList {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ}
    (H : Interaction L q ρ₀ b) (v : Vtx A.n) : gprod (A.boundaryList H v) = A.dg H v :=
  (GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h).1

/-- The terms that cross the boundary of an opened disk. -/
theorem MeshData.dcut_subset {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G}
    {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)} {v : Vtx A.n} (hv : v ∈ V)
    (hv' : v ∉ exc) :
    A.dcut v ⊆ A.termsAt exc ξ V := fun Z hZ => by
  obtain ⟨h₁, h₂⟩ := mem_dcut.mp hZ
  exact mem_crossTerms.mpr ⟨h₁, kept_of_straddles h₁ hv' h₂,
      .inl ⟨_, (mem_curvesAt hv).2, crossesBox_disk.mpr h₂⟩⟩

/-- **The gate at the boundary of an opened disk** is the product of a list of gates near this disk. -/
theorem exists_gateList_boundary (ρ₀ M Cs : ℕ) : ∃ C₀ κ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.h₀ ≤ Cs * G.s → (∀ v ∈ V, v ∉ exc) → #V ≤ 2 → ∀ v ∈ V,
        t.GateList exc ξ V (A.boundaryList H v) (1536 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_tame_base ρ₀ M Cs
  refine ⟨C₀, 2 * κ, hC₀, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ V hM hs hh hV hV' v hv
  have e : 768 * M ^ 2 * G.s + 768 * M ^ 2 * G.s = 1536 * M ^ 2 * G.s := by ring
  have hM' : margin G = 40000 * M ^ 2 * G.s := by rw [margin, hM]
  set C := A.dcut v with hC
  set r := (G.tiltRule (q := q)).reach C with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  have hp : ∀ Z ∈ r, G.patch Z ⊆ nbhd ((A.termsAt exc ξ V).biUnion id) (769 * M ^ 2 * G.s) := fun Z hZ => by
    have h₂ := (G.zone_subset (q := q) (C := C) (fun Z hZ => lev_pos_of_mem_dcut hZ) rapid_A).2
    rw [hM] at h₂
    rw [← G.tiltRule_region (q := q) (hr'.subset hZ)]
    exact ((Layout.region_subset_zone hZ).trans h₂).trans
      (nbhd_mono (biUnion_subset_biUnion_of_subset_left _ (dcut_subset hv (hV v hv))) le_rfl)
  have key : ∀ H' : Interaction L q ρ₀ b, t.GateList exc ξ V (r.map (G.tiltRule.gate (G.ops H')))
      (768 * M ^ 2 * G.s) (κ * (1 + b)) := fun H' =>
    GateList.of_tame t hV' (h₁ H' t hM hs hh hV hV' hr' hp) (fun Z _ => ⟨_, G.anchor_mem_patch Z⟩)
      (fun Z hZ => (G.tiltRule.gate_supp (G.ops H') Z (hr'.subset hZ)).trans
        (G.tiltRule_region (hr'.subset hZ)).subset) fun Z _ => costLE_logCost _
  have h₂ := (key (H.only fun Z => Z ∉ C)).ratio (key H) (by rw [e, hM']; gcongr; norm_num)
  rw [e, ← two_mul, ← mul_assoc] at h₂
  have e₁ : A.boundaryList H v = (r.map (G.tiltRule.gate (G.ops (H.only fun Z => Z ∉ C)))).reverse.map
    Gate.symm ++
      r.map (G.tiltRule.gate (G.ops H)) := by
    rw [boundaryList, MeshLists.ratioList_eq, G.ops_cut]
  rw [e₁]
  exact h₂

/-- **The right ratios of the cuts along the lines of an edge** are products of lists of gates near the two
ends of the edge. The operators are arbitrary parts of the operators of the replaced amplitude. -/
theorem exists_gateList_lines (ρ₀ M Cs : ℕ) : ∃ C₀ κ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.h₀ ≤ Cs * G.s → e.1 ∉ exc → tip e ∉ exc →
        ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, ∃ j, Z ∈ A.lcut exc ξ e j) →
          ∀ (B' B : Finset (Site L) → Prop) [DecidablePred B'] [DecidablePred B],
            t.GateList exc ξ {e.1, tip e} ((t.rightRule exc ξ).ratioList ((t.ops exc ξ H).keep B')
              ((t.ops exc ξ H).keep B) C) (4608 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_tame_base ρ₀ M Cs
  refine ⟨C₀, 2 * (κ + seamPrice ρ₀ M Cs), hC₀, by have := seamPrice_nonneg ρ₀ M Cs; positivity, ?_⟩
  intro L q _ b H G A t exc ξ e hM hs hh he he' C hC B' B _ _
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  have hsp := seamPrice_nonneg ρ₀ G.M Cs
  have hV := ends_notMem he he'
  have hV' : #({e.1, tip e} : Finset (Vtx A.n)) ≤ 2 := card_le_two
  have e₁ : 768 * G.M ^ 2 * G.s + 1536 * G.M ^ 2 * G.s = 2304 * G.M ^ 2 * G.s := by ring
  have e₂ : 2304 * G.M ^ 2 * G.s + 2304 * G.M ^ 2 * G.s = 4608 * G.M ^ 2 * G.s := by ring
  have hM' : margin G = 40000 * G.M ^ 2 * G.s := rfl
  obtain ⟨l₀, l₁, hr, hl₀, h₀, hl₁, h₂⟩ := t.reach_lines (Λ₀ := (G.tiltRule (q := q)).toLayout)
    (zone_base_lines hC rapid_A).2 (t.zone_lines q ξ he he' hC).2
  have key : ∀ (B : Finset (Site L) → Prop) [DecidablePred B], t.GateList exc ξ {e.1, tip e}
      (((t.rightRule exc ξ).reach C).map ((t.rightRule exc ξ).gate ((t.ops exc ξ H).keep B)))
      (2304 * G.M ^ 2 * G.s) (κ * (1 + b) + seamPrice ρ₀ G.M Cs * b) := fun B _ => by
    have g₁ : t.GateList exc ξ {e.1, tip e} (l₀.map ((t.rightRule exc ξ).gate ((t.ops exc ξ H).keep B)))
        (768 * G.M ^ 2 * G.s) (κ * (1 + b)) := by
      have h₃ : l₀.map ((t.rightRule exc ξ).gate ((t.ops exc ξ H).keep B)) =
          l₀.map (G.tiltRule.gate (G.ops (H.only (t.BaseTerm exc ξ B)))) :=
        List.map_congr_left fun Z hZ => by
          rw [← base_keep_eq]
          exact Seams.glue_gate_base (h₀ Z hZ).1.2
      rw [h₃]
      refine GateList.of_tame t hV' (h₁ _ t rfl hs hh hV hV' hl₀ fun Z hZ => ?_)
        (fun Z _ => ⟨_, G.anchor_mem_patch Z⟩) (fun Z hZ => ?_) fun Z _ => costLE_logCost _
      · rw [← G.tiltRule_region (q := q) (hl₀.subset hZ)]
        exact (h₀ Z hZ).2.trans (nbhd_mono (biUnion_subset_biUnion_of_subset_left _ (lines_subset_termsAt hC))
            le_rfl)
      · exact (G.tiltRule.gate_supp _ Z (hl₀.subset hZ)).trans (G.tiltRule_region (hl₀.subset hZ)).subset
    have g₂ : t.GateList exc ξ {e.1, tip e} (l₁.map ((t.rightRule exc ξ).gate ((t.ops exc ξ H).keep B)))
        (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) := by
      have h₃ : l₁.map ((t.rightRule exc ξ).gate ((t.ops exc ξ H).keep B)) =
          l₁.map (((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).gate rapid_F) :=
        List.map_congr_left fun Z hZ => Seams.glue_gate_seam (hl₁.subset hZ)
      rw [h₃]
      exact t.gateList_steps H hV hV' hh hl₁ h₂ B rapid_F
    have g₃ := g₁.append g₂ (by rw [e₁, hM']; gcongr; norm_num)
    rw [e₁, ← List.map_append, ← hr] at g₃
    exact g₃
  have h₃ := (key B').ratio (key B) (by rw [e₂, hM']; gcongr; norm_num)
  rw [e₂] at h₃
  rw [MeshLists.ratioList_eq]
  refine h₃.mono le_rfl ?_
  nlinarith

/-- **The left ratios of the cuts along the lines of an edge** are products of lists of unitary gates near the
two ends of the edge. -/
theorem exists_gateList_left_lines (ρ₀ M Cs : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}, G.M = M →
      t.h₀ ≤ Cs * G.s → e.1 ∉ exc →
      tip e ∉ exc → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, ∃ j, Z ∈ A.lcut exc ξ e j) →
        ∀ (B' B : Finset (Site L) → Prop) [DecidablePred B'] [DecidablePred B],
          t.GateList exc ξ {e.1, tip e} ((t.leftRule exc ξ).ratioList ((t.ops exc ξ H).keep B')
            ((t.ops exc ξ H).keep B) C) (4608 * M ^ 2 * G.s) (κ * (1 + b)) ∧
          ∀ g ∈ (t.leftRule exc ξ).ratioList ((t.ops exc ξ H).keep B') ((t.ops exc ξ H).keep B) C,
            g.IsUnitary := by
  have hsp := seamPrice_nonneg ρ₀ M Cs
  have hcp := cellPrice_nonneg ρ₀ M
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (endFactor M Cs * (seamCells (769 * M ^ 2) * 3) : ℕ) * cellPrice ρ₀ M :=
    ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  refine ⟨2 * (κ + seamPrice ρ₀ M Cs), by positivity, ?_⟩
  intro L q _ b H G A t exc ξ e hM hh he he' C hC B' B _ _
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  have hV := ends_notMem he he'
  have hV' : #({e.1, tip e} : Finset (Vtx A.n)) ≤ 2 := card_le_two
  have hflow := flowConst_nonneg
  have e₁ : 768 * G.M ^ 2 * G.s + 1536 * G.M ^ 2 * G.s = 2304 * G.M ^ 2 * G.s := by ring
  have e₂ : 2304 * G.M ^ 2 * G.s + 2304 * G.M ^ 2 * G.s = 4608 * G.M ^ 2 * G.s := by ring
  have hM' : margin G = 40000 * G.M ^ 2 * G.s := rfl
  refine ⟨?_, fun g hg => ?_⟩
  swap
  · -- all gates are unitary
    have hU := t.leftRule_isUnitary (q := q) exc ξ
    have ho : ∀ Z ∈ (t.leftRule (q := q) exc ξ).reach C, Z ∈ (t.seams exc ξ).full.order := fun Z hZ =>
      Layout.mem_order_of_mem_reach hZ
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      have h₁ := hU ((t.ops exc ξ H).keep B') Z (ho Z (List.mem_reverse.mp hZ))
      exact h₁.symm
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      exact hU ((t.ops exc ξ H).keep B) Z (ho Z hZ)
  obtain ⟨l₀, l₁, hr, hl₀, h₀, hl₁, h₂⟩ := t.reach_lines (Λ₀ := (G.stepRule (q := q) rapid_A).toLayout)
    (zone_base_lines hC rapid_A).1 (t.zone_lines q ξ he he' hC).1
  have key : ∀ (B : Finset (Site L) → Prop) [DecidablePred B], t.GateList exc ξ {e.1, tip e}
      (((t.leftRule exc ξ).reach C).map ((t.leftRule exc ξ).gate ((t.ops exc ξ H).keep B)))
      (2304 * G.M ^ 2 * G.s) (κ * b + seamPrice ρ₀ G.M Cs * b) := fun B _ => by
    have g₁ : t.GateList exc ξ {e.1, tip e} (l₀.map ((t.leftRule exc ξ).gate ((t.ops exc ξ H).keep B)))
        (768 * G.M ^ 2 * G.s) (κ * b) := by
      have h₃ : l₀.map ((t.leftRule exc ξ).gate ((t.ops exc ξ H).keep B)) =
          l₀.map ((G.stepRule rapid_A).gate ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))) :=
        List.map_congr_left fun Z hZ => Seams.glue_gate_base (h₀ Z hZ).1.2
      rw [h₃]
      have hp : ∀ Z ∈ l₀, G.region 0 Z ⊆ nbhd ((A.termsAt exc ξ {e.1, tip e}).biUnion id)
          (769 * G.M ^ 2 * G.s) := fun Z hZ =>
        (h₀ Z hZ).2.trans (nbhd_mono (biUnion_subset_biUnion_of_subset_left _ (lines_subset_termsAt hC))
          le_rfl)
      have ha : ∀ Z ∈ l₀, Scales.anchor Z ∈ G.region 0 Z := fun Z hZ => by
        rw [G.region_of_lt (G.mem_order.mp (hl₀.subset hZ)).1, Scales.mem_ball, Site.dist_self]
        exact Nat.zero_le _
      have h₄ := (G.tame_steps hl₀ (fewCells_termsAt (A := A) (exc := exc) (ξ := ξ) hV' (769 * G.M ^ 2))
        (fun Z hZ => hp Z hZ (ha Z hZ)) H (γ := A.gateSites exc ξ {e.1, tip e})
        (fun Z hZ => (hp Z hZ).trans (by
          rw [gateSites, lineSites, nbhd_eq_thicken]
          exact thicken_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))))
            0).withEnds
        (E' := t.ends ξ {e.1, tip e}) (T := margin G) (n := 97) (endRadius_le hh) (t.inBalls_ends ξ hV hV')
      refine (GateList.of_tame t hV' h₄ (fun Z hZ => ⟨_, ha Z hZ⟩)
        (fun Z hZ => (G.stepRule rapid_A).gate_supp _ Z (hl₀.subset hZ)) fun Z hZ => ?_).mono ?_ (le_of_eq ?_)
      · exact (MeshAmplitude.stepRule_isUnitary G q _ Z (hl₀.subset hZ)).costLE (by positivity)
      · have h₅ : G.M ≤ G.M ^ 2 := Nat.le_self_pow (by norm_num) _
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h₅)
      · rw [hκ, endFactor, cellPrice]; push_cast; ring
    have g₂ : t.GateList exc ξ {e.1, tip e} (l₁.map ((t.leftRule exc ξ).gate ((t.ops exc ξ H).keep B)))
        (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) := by
      have h₃ : l₁.map ((t.leftRule exc ξ).gate ((t.ops exc ξ H).keep B)) =
          l₁.map (((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).gate rapid_A) :=
        List.map_congr_left fun Z hZ => Seams.glue_gate_seam (hl₁.subset hZ)
      rw [h₃]
      exact t.gateList_steps H hV hV' hh hl₁ h₂ B rapid_A
    have g₃ := g₁.append g₂ (by rw [e₁, hM']; gcongr; norm_num)
    rw [e₁, ← List.map_append, ← hr] at g₃
    exact g₃
  have h₃ := (key B').ratio (key B) (by rw [e₂, hM']; gcongr; norm_num)
  rw [e₂] at h₃
  rw [MeshLists.ratioList_eq]
  refine h₃.mono le_rfl ?_
  nlinarith

end

end GibbsDepth
