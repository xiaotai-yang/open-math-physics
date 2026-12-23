import GibbsDepth.RingGeometry
import GibbsDepth.Restoration

/-!
# The geometry of one opened disk

A disk of the mesh contains a ring (`RingGeometry.lean`). All cuts of the construction run along boundaries of
cells, the tiles of level `0`. For one disk they are the boundary of the disk, a closed curve `c` halfway
between the ring and this boundary, and six straight designated lines on every face, which start in the
openings of six marks. For a choice `σ` of the openings, the Hamiltonian of the opened disk has

* ordinary terms on sets `Z` of diameter at most `r₀` without sites in the openings and with some site of
  level less than `-1`, see `RingData.IsOuter`, and
* one term of arbitrary norm on every arc `a`, with support `RingData.fld σ a`: all sites of the arc with
  level at least `-30`, up to the depth `4 N g`. They contain the band and the room of the arc, by
  `RingData.band_union_room_subset_fld`, and also the sites directly behind the openings.

**Mark lines.** The line of a mark `μ` is `{tan = pos μ}`, and `Crosses μ Z` means that `Z` has sites on both
sides. The height `elev σ μ x` is measured from the center of the opening, and `off μ x` is the distance from
the line. Assume `r₀ ≤ w`, so that a term cannot jump over an opening.

* `RingData.sec_eq_or_crosses`, `crosses_unique`: a term lies in one arc or crosses exactly one mark line.
* `RingData.elev_of_crosses`: then all its sites are within `r₀` of the line and higher than `w`.
* `RingData.elev_le_dist`, `dist_rim_le`, `elev_bounds_of_crosses`: the distance from a site above an opening
  to the supports of the fields is at least `elev / 2` and at most `elev + 2 w + 1`. `lev_le_of_elev`: such
  sites lie in the exterior.
* `RingData.wall μ`: a level function on all sites, the number of mark lines between `μ` and the site, up to
  `wallCap μ`. It is constant on the supports of the fields (`wall_of_mem_fld`), terms change it by at most
  one (`wall_le_add_one`), and the terms that change it from `j` to `j + 1` near the fields lie in a set of
  `O(r₀ (l + r₀))` sites (`subset_wallBox`, `card_wallBox_le`). Sites of low level are close to the line
  (`off_le_of_wall_le`).

**Disks.** `DiskData G` extends `RingData L` by the two closed curves and the designated lines. In the order
of the specification:

1. `DiskData.rho_of_cross_cbox`, `rho_of_cross_disk`: position of the terms that cross the closed curves.
   `dist_fld_cbox`, `dist_fld_of_notMem_cbox`, `dist_cbox_disk`: the ring, `c` and the boundary are far apart.
   `outer_subset_used`, `fld_subset_used`: the opened disk uses only the sites in `used`.
2. `DiskData.piece`: the piece of a site, with the descriptions `piece_eq_inl_iff`, `piece_eq_cpos_iff`,
   `piece_eq_cneg_iff`. `piece_eq_or_crosses`, `line_unique`, `piece_of_crosses`: a term lies in one piece or
   crosses exactly one designated line. `exists_subset_part`, `fld_subset_part`: after the crossing terms have
   been deleted, every term and every field inside `c` lies in one of the disjoint sets `part κ`.
3. `DiskData.elev_of_crosses_disk`, `elev_bounds_disk`: heights of the crossing terms.
4. `DiskData.wall_le_disk`, `subset_wallBox_disk`, `le_wallCap_line`, `off_line_le`: walls at a designated
   line.
5. `DiskData.card_disk_le`, `card_used_le`, `le_card_unused`: numbers of sites.
6. `DiskLengths.disk`: the disk with given lengths and a given center. The positions of the marks on a face
   depend only on the tangential coordinate of the center, and the labels depend only on the lengths.

**Cells.** `Scales.IsEdge a` means that `a` is the first coordinate of a cell. `DiskData.mem_disk_congr`,
`mem_cbox_congr`, `pos_le_tan_congr`, `sec_eq_of_idx_eq`, `piece_eq_of_idx_eq`: no curve or line cuts a cell.
-/

noncomputable section
open Finset

namespace GibbsDepth
variable {L : ℕ}

/-! ### Cell boundaries -/

namespace Scales
variable {r₀ : ℕ} (G : Scales L r₀)

/-- `a` is the first coordinate of a cell, that is, of a tile of level `0`. -/
def IsEdge (a : ZMod L) : Prop := arcIdx (G.num 0) (a - 1) ≠ arcIdx (G.num 0) a

instance : DecidablePred G.IsEdge := fun _ => inferInstanceAs (Decidable (_ ≠ _))

/-- The number of steps from `a` to the next edge. -/
def up (a : ZMod L) : ℕ := sInf {n : ℕ | G.IsEdge (a + n)}

/-- The number of steps from `a` back to the previous edge. -/
def down (a : ZMod L) : ℕ := sInf {n : ℕ | G.IsEdge (a - n)}

/-- The distance of a face of a closed curve about `c`: the first edge at distance at least `n` in the
direction of the face, for the faces right, top, left, bottom. -/
def faceAt (n : ℕ) (c : Site L) (f : Fin 4) : ℕ :=
  ![n + G.up (c.1 + (n : ZMod L)), n + G.up (c.2 + (n : ZMod L)), n + G.down (c.1 - (n : ZMod L)),
    n + G.down (c.2 - (n : ZMod L))] f

variable {G} [NeZero L]

/-- **Cells are not cut at edges.** Two points of one cell lie on the same side of an edge, in the coordinate
`x ↦ (x - c).valMinAbs` near `c`. -/
theorem IsEdge.le_iff {c x y : ZMod L} {t : ℤ} (ht : G.IsEdge (c + t))
    (hxy : arcIdx (G.num 0) x = arcIdx (G.num 0) y) (hs : 4 * G.side 0 < L)
    (hx : 4 * (x - c).valMinAbs.natAbs ≤ L) (hy : 4 * (y - c).valMinAbs.natAbs ≤ L) :
    t ≤ (x - c).valMinAbs ↔ t ≤ (y - c).valMinAbs := by
  -- it is enough to exclude one of the two orders
  suffices key : ∀ x y : ZMod L, arcIdx (G.num 0) x = arcIdx (G.num 0) y →
      4 * (x - c).valMinAbs.natAbs ≤ L → 4 * (y - c).valMinAbs.natAbs ≤ L →
      t ≤ (y - c).valMinAbs → t ≤ (x - c).valMinAbs from
    ⟨key y x hxy.symm hy hx, key x y hxy hx hy⟩
  intro x y hxy hx hy h
  by_contra hcon
  have hn := G.num_pos 0
  have hk := arcIdx_lt hn x
  obtain ⟨i, hi, hix⟩ := (arcIdx_eq_iff_exists hn hk (x := x)).mp rfl
  obtain ⟨j, hj, hjy⟩ := (arcIdx_eq_iff_exists hn hk (x := y)).mp hxy.symm
  have hin : ∀ m < arcLen L (G.num 0) (arcIdx (G.num 0) x), arcIdx (G.num 0)
      ((arcStart L (G.num 0) (arcIdx (G.num 0) x) : ZMod L) + (m : ZMod L)) = arcIdx (G.num 0) x :=
    fun m hm => (arcIdx_eq_iff_exists hn hk).mpr ⟨m, hm, rfl⟩
  have hlen := arcLen_le (L := L) hn (arcIdx (G.num 0) x)
  have hside : G.side 0 = L / G.num 0 := rfl
  have hξ : ((x - c).valMinAbs : ZMod L) = x - c := ZMod.coe_valMinAbs _
  have hη : ((y - c).valMinAbs : ZMod L) = y - c := ZMod.coe_valMinAbs _
  generalize (x - c).valMinAbs = ξ at *
  generalize (y - c).valMinAbs = η at *
  generalize arcLen L (G.num 0) (arcIdx (G.num 0) x) = len at *
  generalize (arcStart L (G.num 0) (arcIdx (G.num 0) x) : ZMod L) = s at *
  generalize arcIdx (G.num 0) x = k at *
  -- the two representations of `y - x` agree
  have h₁ : (((η - ξ) - (j - i) : ℤ) : ZMod L) = 0 := by
    push_cast
    rw [hξ, hη, ← hix, ← hjy]
    ring
  have h₂ : η - ξ = j - i := by
    have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp h₁
    have h₄ := Int.eq_zero_of_abs_lt_dvd h₃ (by rw [Int.abs_eq_natAbs]; omega)
    omega
  -- so `c + t` and its predecessor lie in the same cell
  obtain ⟨e, he⟩ : ∃ e : ℕ, t = ξ + e + 1 := ⟨(t - ξ - 1).toNat, by omega⟩
  refine ht ?_
  have h₃ : c + (t : ZMod L) - 1 = s + ((i + e : ℕ) : ZMod L) := by
    rw [he]
    push_cast
    rw [hξ, ← hix]
    ring
  have h₄ : c + (t : ZMod L) = s + ((i + e + 1 : ℕ) : ZMod L) := by
    rw [he]
    push_cast
    rw [hξ, ← hix]
    ring
  rw [h₃, h₄, hin _ (by omega), hin _ (by omega)]

/-- **Rounding.** Among `side 0 + 2` consecutive points there is an edge. -/
theorem exists_isEdge_add (hs : 4 * G.side 0 + 8 ≤ L) (a : ZMod L) :
    ∃ n ≤ G.side 0 + 1, G.IsEdge (a + n) := by
  by_contra hcon
  have h₁ : ∀ n ≤ G.side 0 + 1,
      arcIdx (G.num 0) (a + (n : ZMod L) - 1) = arcIdx (G.num 0) (a + (n : ZMod L)) := fun n hn => by
    by_contra h
    exact hcon ⟨n, hn, h⟩
  have h₂ : ∀ n ≤ G.side 0 + 1, arcIdx (G.num 0) (a - 1) = arcIdx (G.num 0) (a + (n : ZMod L)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have := h₁ 0 hn
      simpa using this
    | succ n ih =>
      intro hn
      rw [ih (by omega), ← h₁ (n + 1) hn]
      congr 1
      push_cast
      ring
  have h₃ := cyc_le_of_arcIdx_eq (G.num_pos 0) (h₂ (G.side 0 + 1) le_rfl).symm
  have h₄ : a + ((G.side 0 + 1 : ℕ) : ZMod L) - (a - 1) = ((G.side 0 + 2 : ℕ) : ZMod L) := by
    push_cast
    ring
  rw [h₄, cyc, ZMod.valMinAbs_natCast_of_le_half (by omega)] at h₃
  have : G.side 0 = L / G.num 0 := rfl
  omega

theorem isEdge_up (hs : 4 * G.side 0 + 8 ≤ L) (a : ZMod L) :
    G.IsEdge (a + G.up a) ∧ G.up a ≤ G.side 0 + 1 := by
  obtain ⟨n, hn, h⟩ := exists_isEdge_add hs a
  exact ⟨Nat.sInf_mem (s := {n : ℕ | G.IsEdge (a + n)}) ⟨n, h⟩, (Nat.sInf_le h).trans hn⟩

theorem isEdge_down (hs : 4 * G.side 0 + 8 ≤ L) (a : ZMod L) :
    G.IsEdge (a - G.down a) ∧ G.down a ≤ G.side 0 + 1 := by
  obtain ⟨n, hn, h⟩ := exists_isEdge_add hs (a - ((G.side 0 + 1 : ℕ) : ZMod L))
  have h' : G.IsEdge (a - ((G.side 0 + 1 - n : ℕ) : ZMod L)) := by
    rw [Nat.cast_sub hn]
    rwa [sub_add] at h
  exact ⟨Nat.sInf_mem (s := {n : ℕ | G.IsEdge (a - n)}) ⟨_, h'⟩,
    (Nat.sInf_le (s := {n : ℕ | G.IsEdge (a - n)}) h').trans (Nat.sub_le _ _)⟩

theorem faceAt_spec (hs : 4 * G.side 0 + 8 ≤ L) (n : ℕ) (c : Site L) (f : Fin 4) : G.IsEdge
    (![c.1 + (G.faceAt n c f : ZMod L), c.2 + (G.faceAt n c f : ZMod L), c.1 - (G.faceAt n c f : ZMod L),
      c.2 - (G.faceAt n c f : ZMod L)] f) ∧ n ≤ G.faceAt n c f ∧ G.faceAt n c f ≤ n + G.side 0 + 1 := by
  obtain rfl | rfl | rfl | rfl := RingGeometry.fin4 f
  · obtain ⟨h₁, h₂⟩ := isEdge_up hs (c.1 + (n : ZMod L))
    refine ⟨?_, Nat.le_add_right _ _, by simp only [faceAt, Matrix.cons_val]; omega⟩
    change G.IsEdge (c.1 + ((n + G.up (c.1 + (n : ZMod L)) : ℕ) : ZMod L))
    rwa [Nat.cast_add, ← add_assoc]
  · obtain ⟨h₁, h₂⟩ := isEdge_up hs (c.2 + (n : ZMod L))
    refine ⟨?_, Nat.le_add_right _ _, by simp only [faceAt, Matrix.cons_val]; omega⟩
    change G.IsEdge (c.2 + ((n + G.up (c.2 + (n : ZMod L)) : ℕ) : ZMod L))
    rwa [Nat.cast_add, ← add_assoc]
  · obtain ⟨h₁, h₂⟩ := isEdge_down hs (c.1 - (n : ZMod L))
    refine ⟨?_, Nat.le_add_right _ _, by simp only [faceAt, Matrix.cons_val]; omega⟩
    change G.IsEdge (c.1 - ((n + G.down (c.1 - (n : ZMod L)) : ℕ) : ZMod L))
    rwa [Nat.cast_add, ← sub_sub]
  · obtain ⟨h₁, h₂⟩ := isEdge_down hs (c.2 - (n : ZMod L))
    refine ⟨?_, Nat.le_add_right _ _, by simp only [faceAt, Matrix.cons_val]; omega⟩
    change G.IsEdge (c.2 - ((n + G.down (c.2 - (n : ZMod L)) : ℕ) : ZMod L))
    rwa [Nat.cast_add, ← sub_sub]

end Scales

/-! ### Terms of the opened Hamiltonian and mark lines -/

namespace RingData
open RingGeometry

section Defs
variable (R : RingData L)

/-- The condition on the support of an ordinary term of the opened Hamiltonian: no site lies in a selected
opening, and some site has a level less than `-1`. -/
def IsOuter (σ : R.Choice) (Z : Finset (Site L)) : Prop :=
  (∀ p ∈ Z, R.Occ σ p) ∧ ∃ p ∈ Z, R.lev σ p < -1

instance (σ : R.Choice) : DecidablePred (R.IsOuter σ) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The support of the field on the arc `a`**: the sites of the arc with level at least `-30` that do not
lie in an opening, up to the depth `4 N g` below the square of radius `r`. This set contains the band and the
room of the arc, and the sites directly behind the openings. The condition on the level keeps it away from the
cones above the openings. -/
def fld [NeZero L] (σ : R.Choice) (a : R.Arc) : Finset (Site L) :=
  {p | R.Occ σ p ∧ -30 ≤ R.lev σ p ∧ R.r ≤ R.rho p + 4 * (R.N * R.g) ∧ R.sec p = a}

/-- The height of `p` above the center of the selected opening at the mark `μ`, in the normal direction. -/
def elev (σ : R.Choice) (μ : R.Mark) (p : Site L) : ℤ := R.nrm μ.1 p - (R.r - R.dep (σ μ))

/-- The tangential distance from `p` to the line of the mark `μ`. -/
def off (μ : R.Mark) (p : Site L) : ℕ := (R.tan μ.1 p - R.pos μ.1 μ.2).natAbs

/-- `Z` has sites on both sides of the line of the mark `μ`, on the side of the center where the mark lies.
The sites on the line belong to the side with the larger tangential coordinate. -/
def Crosses (μ : R.Mark) (Z : Finset (Site L)) : Prop :=
  (∃ p ∈ Z, 0 < R.nrm μ.1 p ∧ R.tan μ.1 p < R.pos μ.1 μ.2) ∧
    ∃ q ∈ Z, 0 < R.nrm μ.1 q ∧ R.pos μ.1 μ.2 ≤ R.tan μ.1 q

instance (μ : R.Mark) : DecidablePred (R.Crosses μ) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Defs

section Outer
variable {R : RingData L} {σ : R.Choice} {p q x : Site L} {Z : Finset (Site L)} {μ ν : R.Mark}

theorem mem_fld [NeZero L] {a : R.Arc} : p ∈ R.fld σ a ↔
    R.Occ σ p ∧ -30 ≤ R.lev σ p ∧ R.r ≤ R.rho p + 4 * (R.N * R.g) ∧ R.sec p = a := mem_filter_univ p

/-- **The fields can act on the band and on the room of their arc.** -/
theorem band_union_room_subset_fld [NeZero L] (σ : R.Choice) (a : R.Arc) :
    R.band σ a ∪ R.room a ⊆ R.fld σ a := fun p hp => by
  have h₀ := R.scales
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨h₁, h₂, h₃⟩ := mem_band.mp hp
    have h₄ := rho_of_band h₁ h₂
    exact mem_fld.mpr ⟨h₁, (abs_le.mp h₂).1, by omega, h₃⟩
  · obtain ⟨h₁, h₂⟩ := le_lev_of_mem_room σ hp
    have h₃ := room_spec hp
    exact mem_fld.mpr ⟨h₁, by linarith, by omega, h₃.1⟩

/-- **The fields can act directly behind the openings.** All occupied sites with level at least `-5`, up to
the depth `3 N g + 1`, belong to the support of the field on their arc. -/
theorem mem_fld_of_le_lev [NeZero L] (hp : R.Occ σ p) (hl : -5 ≤ R.lev σ p)
    (hd : R.r ≤ R.rho p + 3 * (R.N * R.g) + 1) : p ∈ R.fld σ (R.sec p) := by
  have h₀ := R.scales
  exact mem_fld.mpr ⟨hp, by linarith, by omega, rfl⟩

/-- **Fields lie in one arc.** -/
theorem sec_of_mem_fld [NeZero L] {a : R.Arc} (h : p ∈ R.fld σ a) : R.sec p = a := (mem_fld.mp h).2.2.2

theorem rho_of_mem_fld [NeZero L] {a : R.Arc} (h : p ∈ R.fld σ a) :
    R.r ≤ R.rho p + 4 * (R.N * R.g) ∧ R.rho p ≤ R.r + 30 * R.hmax := by
  obtain ⟨h₁, h₂, h₃, -⟩ := mem_fld.mp h
  exact ⟨h₃, rho_le_of_le_lev h₁ h₂⟩

/-- The diameter of the support of a field, Fact 10 of the ring. -/
theorem fld_diamLE [NeZero L] (σ : R.Choice) (a : R.Arc) : DiamLE (R.fld σ a) (82 * R.u) := by
  intro p hp q hq
  have h₁ := supDist_le_of_sec_eq ((sec_of_mem_fld hp).trans (sec_of_mem_fld hq).symm) (rho_of_mem_fld hp)
    (rho_of_mem_fld hq)
  have h₂ := dist_le_two_mul_supDist p q
  omega

theorem disjoint_fld [NeZero L] (σ : R.Choice) {a b : R.Arc} (h : a ≠ b) : Disjoint (R.fld σ a) (R.fld σ b) :=
  disjoint_left.mpr fun _ h₁ h₂ => h ((sec_of_mem_fld h₁).symm.trans (sec_of_mem_fld h₂))

/-- The terms of the opened Hamiltonian do not reach into the interior. -/
theorem le_rho_of_outer (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z) (hp : p ∈ Z) :
    R.r ≤ R.rho p + R.N * R.g + R.r₀ := by
  obtain ⟨q, hq, hlev⟩ := h.2
  have h₁ : R.v σ q < 0 := by
    rw [v_eq_lev_mul (h.1 q hq)]
    exact mul_neg_of_neg_of_pos (by linarith) (R.H_pos σ q)
  have h₂ := R.h_le σ q
  rw [v] at h₁
  have h₃ : (R.r : ℝ) ≤ R.rho q + R.N * R.g := by linarith
  have h₃ : R.r ≤ R.rho q + R.N * R.g := by exact_mod_cast h₃
  have h₄ := R.rho_le_add q p
  have h₅ := supDist_le_dist q p
  have h₆ := hZ q hq p hp
  omega

/-- **Crossing a mark line.** Suppose that `r₀ ≤ w`. If a term of the opened Hamiltonian crosses the line of a
mark, all its sites lie on the face of the mark, within `r₀` of the line, and higher than `w` above the center
of the opening. -/
theorem elev_of_crosses (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hμ : R.Crosses μ Z) (hx : x ∈ Z) :
    R.nrm μ.1 x = R.rho x ∧ R.off μ x ≤ R.r₀ ∧ R.w < R.elev σ μ x := by
  haveI := R.neZero
  have h₀ := R.scales
  have hpos := R.pos_le μ.1 μ.2
  have hd := dep_add_le (σ μ)
  obtain ⟨⟨p, hp, hp₁, hp₂⟩, q, hq, hq₁, hq₂⟩ := hμ
  -- differences of the coordinates of two sites
  have hdiff : ∀ x ∈ Z, ∀ y ∈ Z, (R.nrm μ.1 x - R.nrm μ.1 y).natAbs ≤ R.r₀ ∧
      (R.tan μ.1 x - R.tan μ.1 y).natAbs ≤ R.r₀ := fun x hx y hy => by
    have h₁ := hr x hx
    have h₂ := hr y hy
    have h₃ := (supDist_le_dist x y).trans (hZ x hx y hy)
    rw [R.supDist_eq_face μ.1 (by omega)] at h₃
    exact max_le_iff.mp h₃
  have hoff : ∀ x ∈ Z, R.off μ x ≤ R.r₀ := fun x hx => by
    have h₁ := (hdiff x hx p hp).2
    have h₂ := (hdiff x hx q hq).2
    rw [off]
    omega
  -- all sites lie on the face of the mark
  have hface : ∀ x ∈ Z, R.nrm μ.1 x = R.rho x := fun x hx => by
    have h₁ := le_rho_of_outer hZ h hx
    have h₂ := R.rho_eq μ.1 x
    have h₃ := hoff x hx
    have h₄ := (hdiff x hx p hp).1
    rw [off] at h₃
    omega
  -- no site is at the height of the opening
  have hocc : ∀ x ∈ Z, (R.w : ℤ) < R.elev σ μ x ∨ R.elev σ μ x < -R.w := fun x hx => by
    have h₁ : R.w < R.z σ x := h.1 x hx
    have h₂ : R.z σ x ≤ _ := z_le μ
    have h₃ := R.supDist_le_face μ.1 x (R.ctr μ (σ μ))
    have h₄ := hoff x hx
    rw [nrm_ctr, tan_ctr] at h₃
    rw [off] at h₄
    rw [elev]
    omega
  refine ⟨hface x hx, hoff x hx, (hocc x hx).resolve_right fun hlow => ?_⟩
  -- a term below the opening would have positive levels
  obtain ⟨y, hy, hlev⟩ := h.2
  have h₁ : R.elev σ μ y < -R.w := (hocc y hy).resolve_left fun h₁ => by
    have := (hdiff x hx y hy).1
    rw [elev] at h₁ hlow
    omega
  have h₂ := le_rho_of_outer hZ h hy
  have h₃ := hface y hy
  have h₄ := hoff y hy
  have h₅ := R.supDist_le_face μ.1 y (R.mark μ)
  rw [nrm_mark, tan_mark] at h₅
  rw [off] at h₄
  rw [elev] at h₁
  have h₆ : R.h σ y = R.dep (σ μ) := h_eq_dep (by omega)
  have h₇ : (R.rho y : ℝ) + R.dep (σ μ) + R.w ≤ R.r := by
    exact_mod_cast (by omega : R.rho y + R.dep (σ μ) + R.w ≤ R.r)
  have h₈ : 0 ≤ R.v σ y := by
    rw [v, h₆]
    have : (0 : ℝ) ≤ R.w := Nat.cast_nonneg _
    linarith
  rw [v_eq_lev_mul (h.1 y hy)] at h₈
  have := (mul_nonneg_iff_of_pos_right (R.H_pos σ y)).mp h₈
  linarith

/-- The arc of a site near a mark line. -/
theorem sec_of_off_lt (h : R.r < R.nrm μ.1 x + 10 * R.u) (hx : R.off μ x < R.u) : R.sec x =
    if R.tan μ.1 x < R.pos μ.1 μ.2 then R.arcOf μ.1 μ.2 else R.arcOf μ.1 (μ.2 + 1) := by
  rw [off] at hx
  have hK := μ.2.isLt
  have h₁ : ∀ i : Fin R.K, R.pos μ.1 i ≤ R.tan μ.1 x ↔ (i : ℕ) < R.cnt μ.1 (R.tan μ.1 x) := pos_le_iff
  have h₂ := R.cnt_le μ.1 (R.tan μ.1 x)
  rw [sec_eq h]
  split_ifs with hlt
  · congr 1
    refine le_antisymm (not_lt.mp fun h₃ => not_le.mpr hlt ((h₁ μ.2).mpr h₃)) (not_lt.mp fun h₃ => ?_)
    have h₄ := R.gap μ.1 ⟨R.cnt μ.1 (R.tan μ.1 x), by omega⟩ μ.2 h₃
    have h₅ := mt (h₁ ⟨R.cnt μ.1 (R.tan μ.1 x), by omega⟩).mp (lt_irrefl _)
    omega
  · congr 1
    refine le_antisymm (not_lt.mp fun h₃ => ?_) ((h₁ μ.2).mp (not_lt.mp hlt))
    have h₄ := R.gap μ.1 μ.2 ⟨μ.2 + 1, by omega⟩ (Nat.lt_succ_self _)
    have h₅ := (h₁ ⟨μ.2 + 1, by omega⟩).mpr h₃
    omega

theorem sec_of_crosses (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hμ : R.Crosses μ Z) (hx : x ∈ Z) : R.sec x =
    if R.tan μ.1 x < R.pos μ.1 μ.2 then R.arcOf μ.1 μ.2 else R.arcOf μ.1 (μ.2 + 1) := by
  have h₀ := R.scales
  obtain ⟨h₁, h₂, h₃⟩ := elev_of_crosses hw hZ h hr hμ hx
  have h₄ := le_rho_of_outer hZ h hx
  exact sec_of_off_lt (by omega) (by omega)

/-- **A term lies in one arc or crosses a mark line.** -/
theorem sec_eq_or_crosses (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z) (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) :
    (∀ p ∈ Z, ∀ q ∈ Z, R.sec p = R.sec q) ∨ ∃ μ, R.Crosses μ Z := by
  haveI := R.neZero
  have h₀ := R.scales
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  refine h₁ fun p hp q hq => ?_
  have h₃ := le_rho_of_outer hZ h hp
  have h₄ := R.nrm_face p
  have h₅ := (supDist_le_dist p q).trans (hZ p hp q hq)
  have h₆ := hr p hp
  have h₇ := hr q hq
  rw [R.supDist_eq_face (R.face p) (by omega)] at h₅
  rw [sec_eq (p := p) (f := R.face p) (by omega), sec_eq (p := q) (f := R.face p) (by omega)]
  congr 1
  refine congrArg card (filter_congr fun i _ => ?_)
  by_contra h₈
  refine h₂ ⟨(R.face p, i), ?_⟩
  rcases not_iff.mp h₈ with h₉
  by_cases h₁₀ : R.pos (R.face p) i ≤ R.tan (R.face p) q
  · exact ⟨⟨p, hp, by dsimp only; omega, not_le.mp (h₉.mpr h₁₀)⟩, q, hq, by dsimp only; omega, h₁₀⟩
  · exact ⟨⟨q, hq, by dsimp only; omega, not_le.mp h₁₀⟩, p, hp, by dsimp only; omega,
      not_not.mp fun h₁₁ => h₁₀ (h₉.mp h₁₁)⟩

/-- **A term crosses at most one mark line.** -/
theorem crosses_unique (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hμ : R.Crosses μ Z) (hν : R.Crosses ν Z) : μ = ν := by
  have h₀ := R.scales
  obtain ⟨p, hp, -, -⟩ := hμ.1
  obtain ⟨h₁, h₂, -⟩ := elev_of_crosses hw hZ h hr hμ hp
  obtain ⟨h₃, h₄, -⟩ := elev_of_crosses hw hZ h hr hν hp
  have h₅ := le_rho_of_outer hZ h hp
  rw [off] at h₂ h₄
  have hf : μ.1 = ν.1 := by
    by_contra hf
    have h₆ := R.nrm_le_of_ne hf p
    have h₇ := R.pos_le ν.1 ν.2
    omega
  refine Prod.ext hf ?_
  by_contra hi
  rw [← hf] at h₄
  rcases lt_or_gt_of_ne hi with hi | hi
  · have := R.gap μ.1 _ _ hi; omega
  · have := R.gap μ.1 _ _ hi; omega

end Outer

end RingData

/-! ### Heights above an opening -/

namespace RingData
open RingGeometry

section Heights
variable {R : RingData L} {σ : R.Choice} {p q x : Site L} {Z : Finset (Site L)} {μ ν : R.Mark}

/-- **Distance from the levels above `-30`.** The points of the cone `off ≤ elev` above an opening, with
`elev ≥ w`, are at distance at least `elev / 2` from all occupied sites with level at least `-30`. This
contains `ray_separation`. -/
theorem elev_le_supDist (hw : (R.w : ℤ) ≤ R.elev σ μ x) (hx : (R.off μ x : ℤ) ≤ R.elev σ μ x)
    (hp : R.Occ σ p) (hl : -30 ≤ R.lev σ p) : R.elev σ μ x ≤ 2 * supDist x p := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, R.elev σ μ x = t := ⟨(R.elev σ μ x).toNat, by omega⟩
  rw [ht] at hw hx ⊢
  have hn : R.nrm μ.1 x = R.r - R.dep (σ μ) + t := by rw [elev] at ht; omega
  rw [off] at hx
  have h₀ := R.scales
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R.scales_real
  obtain ⟨hv₁, hv₂⟩ := neg_le_v_of_le_lev hp hl
  have hd := dep_add_le (σ μ)
  have hρ : R.r + t ≤ R.rho p + R.dep (σ μ) + supDist x p := by
    have h₁ := R.nrm_le_rho μ.1 x
    have h₂ := R.rho_le_add x p
    omega
  have hρ : (R.r : ℝ) + t ≤ R.rho p + R.dep (σ μ) + supDist x p := by exact_mod_cast hρ
  have hD : (0 : ℝ) ≤ supDist x p := Nat.cast_nonneg _
  have ht₀ : (R.w : ℝ) ≤ t := by exact_mod_cast hw
  suffices (t : ℝ) ≤ 2 * supDist x p by exact_mod_cast this
  rcases le_or_gt (10 * t) R.u with h₁ | h₁
  · -- near the mark the interpolated depth is the depth of the opening
    have h₂ := R.supDist_le_face μ.1 x (R.mark μ)
    rw [nrm_mark, tan_mark, hn] at h₂
    have h₃ : R.h σ x = R.dep (σ μ) := h_eq_dep (by omega)
    have h₄ := R.h_le_add σ x p
    rw [h₃] at h₄
    have h₅ := R.supDist_le_face μ.1 x (R.ctr μ (σ μ))
    rw [nrm_ctr, tan_ctr, hn] at h₅
    have h₆ : R.z σ x ≤ _ := z_le μ
    have h₇ := R.z_le_add σ p x
    rw [SeparatedSigns.supDist_comm p x] at h₇
    have h₈ : (R.z σ p : ℝ) ≤ t + supDist x p := by
      exact_mod_cast (by omega : R.z σ p ≤ t + supDist x p)
    have h₁₀ := R.H_le σ p
    rw [v] at hv₁
    linarith
  · -- far from the mark the interpolated depth is negligible
    have h₂ : (R.u : ℝ) ≤ 10 * t := by exact_mod_cast h₁.le
    have h₃ := R.h_nonneg σ p
    have h₄ : (R.dep (σ μ) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast hd
    rw [v] at hv₂
    linarith

/-- **Distance from the fields.** The points of the cone above an opening are at distance at least `elev / 2`
from the supports of all fields. -/
theorem elev_le_dist [NeZero L] {a : R.Arc} (hw : (R.w : ℤ) ≤ R.elev σ μ x)
    (hx : (R.off μ x : ℤ) ≤ R.elev σ μ x) (hp : p ∈ R.fld σ a) : R.elev σ μ x ≤ 2 * Site.dist x p := by
  obtain ⟨h₁, h₂, -⟩ := mem_fld.mp hp
  have h₃ := supDist_le_dist x p
  have h₄ := elev_le_supDist hw hx h₁ h₂
  omega

/-- The points of the cone above an opening lie in the exterior. -/
theorem lev_le_of_elev (hw : (R.w : ℤ) < R.elev σ μ x) (hx : (R.off μ x : ℤ) ≤ R.elev σ μ x) :
    R.Occ σ x ∧ R.lev σ x ≤ -100 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, R.elev σ μ x = t := ⟨(R.elev σ μ x).toNat, by omega⟩
  rw [ht] at hw hx
  have hn : R.nrm μ.1 x = R.r - R.dep (σ μ) + t := by rw [elev] at ht; omega
  rw [off] at hx
  have h₀ := R.scales
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R.scales_real
  have hd := dep_add_le (σ μ)
  have hρ : R.r + t ≤ R.rho x + R.dep (σ μ) := by have := R.nrm_le_rho μ.1 x; omega
  have hρ : (R.r : ℝ) + t ≤ R.rho x + R.dep (σ μ) := by exact_mod_cast hρ
  have ht₀ : (R.w : ℝ) + 1 ≤ t := by exact_mod_cast hw
  have hv : R.v σ x ≤ -(999 / 1000 * t) ∧ (R.w : ℝ) < |R.v σ x| := by
    rcases le_or_gt (10 * t) R.u with h₁ | h₁
    · have h₂ := R.supDist_le_face μ.1 x (R.mark μ)
      rw [nrm_mark, tan_mark, hn] at h₂
      have h₃ : R.h σ x = R.dep (σ μ) := h_eq_dep (by omega)
      have h₄ : R.v σ x ≤ -t := by rw [v, h₃]; linarith
      exact ⟨by linarith, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
    · have h₂ : (R.u : ℝ) ≤ 10 * t := by exact_mod_cast h₁.le
      have h₃ := R.h_nonneg σ x
      have h₄ : (R.dep (σ μ) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast hd
      have h₅ : R.v σ x ≤ -(999 / 1000 * t) := by rw [v]; linarith
      exact ⟨h₅, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
  have hp : R.Occ σ x := occ_of_lt_abs_v hv.2
  have h₁ := R.supDist_le_face μ.1 x (R.ctr μ (σ μ))
  rw [nrm_ctr, tan_ctr, hn] at h₁
  have h₂ : R.z σ x ≤ _ := z_le μ
  have h₃ : (R.z σ x : ℝ) ≤ t := by exact_mod_cast (by omega : R.z σ x ≤ t)
  have h₄ := R.H_le σ x
  refine ⟨hp, ?_⟩
  rw [lev_of_occ hp, div_le_iff₀ (R.H_pos σ x)]
  linarith [hv.1]

/-- The site at the rim of the opening at `μ`, at the height of its center, on the side of larger tangential
coordinates. -/
def rim (R : RingData L) (σ : R.Choice) (μ : R.Mark) : Site L :=
  R.site μ.1 (R.r - R.dep (σ μ)) (R.pos μ.1 μ.2 + R.w + 1)

theorem rim_spec (σ : R.Choice) (μ : R.Mark) : R.nrm μ.1 (R.rim σ μ) = R.r - R.dep (σ μ) ∧
    R.tan μ.1 (R.rim σ μ) = R.pos μ.1 μ.2 + R.w + 1 := by
  haveI := R.neZero
  have h₀ := R.scales
  have h₁ := dep_add_le (σ μ)
  have h₂ := R.pos_le μ.1 μ.2
  exact ⟨nrm_site _ (by omega), tan_site _ (by omega)⟩

/-- **The fields come close to the opening.** The site at the rim of an opening has level zero and belongs to
the support of the field on the arc after the mark. -/
theorem rim_mem_fld [NeZero L] (σ : R.Choice) (μ : R.Mark) :
    R.rim σ μ ∈ R.fld σ (R.arcOf μ.1 (μ.2 + 1)) := by
  have h₀ := R.scales
  have hd := dep_add_le (σ μ)
  have hpos := R.pos_le μ.1 μ.2
  obtain ⟨h₁, h₂⟩ := rim_spec σ μ
  have h₃ := R.supDist_le_face μ.1 (R.rim σ μ) (R.mark μ)
  rw [nrm_mark, tan_mark, h₁, h₂] at h₃
  have h₄ : R.h σ (R.rim σ μ) = R.dep (σ μ) := h_eq_dep (by omega)
  have h₅ := R.rho_eq μ.1 (R.rim σ μ)
  rw [h₁, h₂] at h₅
  have h₆ : R.rho (R.rim σ μ) + R.dep (σ μ) = R.r := by omega
  have h₇ : (R.rho (R.rim σ μ) : ℝ) + R.dep (σ μ) = R.r := by exact_mod_cast h₆
  have h₈ : R.v σ (R.rim σ μ) = 0 := by rw [v, h₄]; linarith
  have hocc : R.Occ σ (R.rim σ μ) := by
    by_contra hcon
    obtain ⟨ν, hν⟩ := not_occ_iff.mp hcon
    have hν : supDist (R.rim σ μ) (R.ctr ν (σ ν)) ≤ R.w := (mem_filter_univ (R.rim σ μ)).mp hν
    by_cases hμν : μ = ν
    · subst hμν
      have h₉ := rho_ctr μ (σ μ)
      have e := R.supDist_eq_face μ.1 (p := R.rim σ μ) (q := R.ctr μ (σ μ)) (by omega)
      rw [nrm_ctr, tan_ctr, h₁, h₂] at e
      omega
    · have e₁ := le_supDist_mark hμν
      have e₂ := SeparatedSigns.supDist_triangle (R.mark μ) (R.rim σ μ) (R.mark ν)
      have e₃ := SeparatedSigns.supDist_triangle (R.rim σ μ) (R.ctr ν (σ ν)) (R.mark ν)
      have e₄ := dep_add_le (σ ν)
      rw [supDist_ctr_mark] at e₃
      rw [SeparatedSigns.supDist_comm (R.mark μ) (R.rim σ μ)] at e₂
      omega
  refine mem_fld.mpr ⟨hocc, ?_, by omega, ?_⟩
  · rw [lev_of_occ hocc, h₈, zero_div]
    norm_num
  · rw [sec_of_off_lt (μ := μ) (by omega) (by rw [off, h₂]; omega), if_neg (by omega)]

/-- **The converse estimate.** A site with `elev ≥ 0` is at distance at most `elev + off + w + 1` from the
field of an arc next to the mark. -/
theorem dist_rim_le (h : 0 ≤ R.elev σ μ x) :
    (Site.dist x (R.rim σ μ) : ℤ) ≤ R.elev σ μ x + R.off μ x + R.w + 1 := by
  obtain ⟨h₁, h₂⟩ := rim_spec σ μ
  -- the graph distance is at most the sum of the differences of the coordinates
  have h₃ : (Site.dist x (R.rim σ μ) : ℤ) ≤ (R.nrm μ.1 x - R.nrm μ.1 (R.rim σ μ)).natAbs +
      (R.tan μ.1 x - R.tan μ.1 (R.rim σ μ)).natAbs := by
    have h₄ : cyc (x.1 - (R.rim σ μ).1) ≤ (R.X x - R.X (R.rim σ μ)).natAbs := cyc_sub_le_displ _ _ _
    have h₅ : cyc (x.2 - (R.rim σ μ).2) ≤ (R.Y x - R.Y (R.rim σ μ)).natAbs := cyc_sub_le_displ _ _ _
    rw [Site.dist]
    generalize R.rim σ μ = y at *
    obtain h | h | h | h := fin4 μ.1 <;> rw [h] <;>
      simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> omega
  rw [h₁, h₂] at h₃
  rw [elev] at h ⊢
  rw [off]
  omega

/-- **Heights of crossing terms.** All sites `x` of a term that crosses the line of `μ` satisfy
`elev ≤ 2 dist (x, y)` for every site `y` of a field, and some field comes within `elev + 2 w + 1`. -/
theorem elev_bounds_of_crosses [NeZero L] (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hμ : R.Crosses μ Z) (hx : x ∈ Z) :
    (∀ a, ∀ y ∈ R.fld σ a, R.elev σ μ x ≤ 2 * Site.dist x y) ∧
      ∃ a, ∃ y ∈ R.fld σ a, (Site.dist x y : ℤ) ≤ R.elev σ μ x + 2 * R.w + 1 := by
  obtain ⟨-, h₁, h₂⟩ := elev_of_crosses hw hZ h hr hμ hx
  refine ⟨fun a y hy => elev_le_dist h₂.le (by omega) hy, _, _, rim_mem_fld σ μ, ?_⟩
  have := dist_rim_le (σ := σ) (μ := μ) (x := x) (by omega)
  omega

end Heights

end RingData

/-! ### Walls -/

namespace RingData
open RingGeometry

section Walls
variable (R : RingData L)

/-- The largest value of `wall μ`: the smaller number of marks of the face on one side of `μ`. -/
def wallCap (μ : R.Mark) : ℕ := min (μ.2 : ℕ) (R.K - 1 - μ.2)

/-- The number of marks strictly between the mark `μ` and an arc, up to `wallCap μ`. -/
def wallOf (μ : R.Mark) : R.Arc → ℕ
  | .inl (f, i) => if f = μ.1 then min (R.wallCap μ) (if (μ.2 : ℕ) ≤ i then i - μ.2 else μ.2 - (i + 1))
    else R.wallCap μ
  | .inr _ => R.wallCap μ

/-- **The level function of the walls.** The number of mark lines strictly between the line of `μ` and `p`, up
to `wallCap μ`. It is zero on both arcs next to `μ`. -/
def wall (μ : R.Mark) (p : Site L) : ℕ := R.wallOf μ (R.sec p)

/-- The sites within `r₀` of the line of the mark `ν`, higher than `w` and at most `2 l + r₀` above the center
of its opening. -/
def lineBox [NeZero L] (σ : R.Choice) (ν : R.Mark) (l : ℕ) : Finset (Site L) :=
  {x | R.off ν x ≤ R.r₀ ∧ (R.w : ℤ) < R.elev σ ν x ∧ R.elev σ ν x ≤ 2 * l + R.r₀}

/-- The marks of the wall between the levels `j` and `j + 1`: at most one on each side of `μ`. -/
def wallMarks (μ : R.Mark) (j : ℕ) : Finset R.Mark :=
  {ν | ν.1 = μ.1 ∧ ((ν.2 : ℕ) = μ.2 + j + 1 ∨ (ν.2 : ℕ) + j + 1 = μ.2)}

/-- The sites of the wall between the levels `j` and `j + 1` near the fields. -/
def wallBox [NeZero L] (σ : R.Choice) (μ : R.Mark) (j l : ℕ) : Finset (Site L) :=
  (R.wallMarks μ j).biUnion fun ν => R.lineBox σ ν l

variable {R} {σ : R.Choice} {p q x : Site L} {Z : Finset (Site L)} {μ ν : R.Mark} {j k l : ℕ}

theorem wallOf_arcOf {m : ℕ} (hm : m ≤ R.K) : R.wallOf μ (R.arcOf μ.1 m) =
    min (R.wallCap μ) (if (μ.2 : ℕ) < m then m - μ.2 - 1 else μ.2 - m) := by
  have hμ := μ.2.isLt
  rcases Nat.eq_zero_or_pos m with rfl | h₁
  · rw [arcOf_zero, wallOf, if_neg (by omega), wallCap]
    omega
  rcases hm.lt_or_eq with h₂ | rfl
  · rw [arcOf_of_lt h₁ h₂, wallOf, if_pos rfl]
    congr 1
    dsimp only
    split_ifs <;> omega
  · rw [arcOf_K, wallOf, if_pos hμ, wallCap]
    omega

theorem wallOf_arcOf_of_ne {f : Fin 4} (hf : f ≠ μ.1) (m : ℕ) : R.wallOf μ (R.arcOf f m) = R.wallCap μ := by
  rw [arcOf]
  split_ifs
  · rw [wallOf, if_neg hf]
  · rfl
  · rfl

/-- The level of a wall is constant on the supports of the fields. -/
theorem wall_of_mem_fld [NeZero L] {a : R.Arc} (h : p ∈ R.fld σ a) : R.wall μ p = R.wallOf μ a := by
  rw [wall, sec_of_mem_fld h]

/-- The level is zero next to the line of `μ`. -/
theorem wall_eq_zero (h : R.r < R.nrm μ.1 p + 10 * R.u) (hp : R.off μ p < R.u) : R.wall μ p = 0 := by
  have hμ := μ.2.isLt
  rw [wall, sec_of_off_lt h hp]
  split_ifs with h₁
  · rw [wallOf_arcOf hμ.le, if_neg (lt_irrefl _)]
    omega
  · rw [wallOf_arcOf hμ, if_pos (Nat.lt_succ_self _)]
    omega

/-- **Terms change the level by at most one.** -/
theorem wall_le_add_one (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hp : p ∈ Z) (hq : q ∈ Z) : R.wall μ p ≤ R.wall μ q + 1 := by
  rcases sec_eq_or_crosses hZ h hr with h₁ | ⟨ν, hν⟩
  · rw [wall, wall, h₁ p hp q hq]
    exact Nat.le_succ _
  · have h₂ := sec_of_crosses hw hZ h hr hν hp
    have h₃ := sec_of_crosses hw hZ h hr hν hq
    have hi := ν.2.isLt
    rw [wall, wall, h₂, h₃]
    by_cases hf : ν.1 = μ.1
    · rw [hf]
      split_ifs <;> simp only [wallOf_arcOf hi.le, wallOf_arcOf (Nat.succ_le_of_lt hi)] <;>
        split_ifs <;> omega
    · split_ifs <;> simp only [wallOf_arcOf_of_ne hf] <;> omega

/-- **The terms of a wall.** A term that meets the levels `j` and `j + 1` crosses the line of one of at most
two marks. -/
theorem exists_mem_wallMarks (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hp : p ∈ Z) (hq : q ∈ Z) (h₁ : R.wall μ p = j)
    (h₂ : R.wall μ q = j + 1) : ∃ ν ∈ R.wallMarks μ j, R.Crosses ν Z := by
  rcases sec_eq_or_crosses hZ h hr with h₃ | ⟨ν, hν⟩
  · rw [wall, h₃ p hp q hq, ← wall, h₂] at h₁
    omega
  refine ⟨ν, (mem_filter_univ ν).mpr ?_, hν⟩
  have h₄ := sec_of_crosses hw hZ h hr hν hp
  have h₅ := sec_of_crosses hw hZ h hr hν hq
  have hi := ν.2.isLt
  rw [wall, h₄] at h₁
  rw [wall, h₅] at h₂
  by_cases hf : ν.1 = μ.1
  · refine ⟨hf, ?_⟩
    rw [hf] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp only [wallOf_arcOf hi.le, wallOf_arcOf (Nat.succ_le_of_lt hi)] at h₁ h₂ <;>
      split_ifs at h₁ h₂ <;> omega
  · split_ifs at h₁ h₂ <;> simp only [wallOf_arcOf_of_ne hf] at h₁ h₂ <;> omega

/-- Marks with `m` steps between them are at distance at most `2 u m`. -/
theorem pos_le_add (f : Fin 4) {i i' : Fin R.K} {m : ℕ} (h : (i' : ℕ) = i + m) :
    R.pos f i' ≤ R.pos f i + 2 * R.u * m := by
  induction m generalizing i' with
  | zero =>
    have : i' = i := Fin.ext h
    rw [this]
    simp
  | succ m ih =>
    have h₁ := ih (i' := ⟨i + m, by omega⟩) rfl
    have h₂ := R.gap_le f ⟨i + m, by omega⟩ i' h
    push_cast at h₁ ⊢
    linarith

/-- **Sites below a level.** If `wall μ p ≤ k` for a level `k` below the largest one, then `p` lies on the
face of `μ`, within `2 u (k + 1)` of its line. -/
theorem off_le_of_wall_le (h : R.r < R.rho p + 10 * R.u) (hk : k < R.wallCap μ) (hp : R.wall μ p ≤ k) :
    R.nrm μ.1 p = R.rho p ∧ R.off μ p ≤ 2 * R.u * (k + 1) := by
  rw [wall] at hp
  rcases hs : R.sec p with ⟨f, i⟩ | c
  · rw [hs, wallOf] at hp
    split_ifs at hp with hf hi
    · subst hf
      obtain ⟨h₁, h₂, h₃⟩ := (sec_eq_inl_iff h).mp hs
      have h₄ := pos_mono (R := R) μ.1 (i := μ.2) (j := R.lo i) hi
      have h₅ := pos_le_add (R := R) μ.1 (i := μ.2) (i' := R.hi i) (m := i + 1 - μ.2) (by
        simp only [RingData.hi]; omega)
      have h₆ : (2 * R.u * (i + 1 - μ.2 : ℕ) : ℤ) ≤ 2 * R.u * (k + 1 : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left (2 * R.u) (by omega : (i : ℕ) + 1 - μ.2 ≤ k + 1)
      refine ⟨h₁, ?_⟩
      have h₇ : ((2 * R.u * (k + 1) : ℕ) : ℤ) = 2 * R.u * (k + 1 : ℕ) := by push_cast; ring
      rw [off]
      omega
    · subst hf
      obtain ⟨h₁, h₂, h₃⟩ := (sec_eq_inl_iff h).mp hs
      have h₄ := pos_mono (R := R) μ.1 (i := R.hi i) (j := μ.2) (by
        rw [Fin.le_def]; simp only [RingData.hi]; omega)
      have h₅ := pos_le_add (R := R) μ.1 (i := R.lo i) (i' := μ.2) (m := μ.2 - i) (by
        simp only [lo]; omega)
      have h₆ : (2 * R.u * (μ.2 - i : ℕ) : ℤ) ≤ 2 * R.u * (k + 1 : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left (2 * R.u) (by omega : (μ.2 : ℕ) - i ≤ k + 1)
      refine ⟨h₁, ?_⟩
      have h₇ : ((2 * R.u * (k + 1) : ℕ) : ℤ) = 2 * R.u * (k + 1 : ℕ) := by push_cast; ring
      rw [off]
      omega
    · omega
  · rw [hs, wallOf] at hp
    omega

/-- The terms of the walls stay away from the line of `μ`. -/
theorem le_off_of_wall_ne (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hp : p ∈ Z) (hq : q ∈ Z) (h₁ : R.wall μ p = j)
    (h₂ : R.wall μ q = j + 1) (hx : x ∈ Z) : R.u ≤ R.off μ x + R.r₀ := by
  obtain ⟨ν, hν, hc⟩ := exists_mem_wallMarks hw hZ h hr hp hq h₁ h₂
  obtain ⟨hf, hi⟩ := (mem_filter_univ ν).mp hν
  obtain ⟨-, h₃, -⟩ := elev_of_crosses hw hZ h hr hc hx
  rw [off, hf] at h₃
  rw [off]
  rcases hi with hi | hi
  · have := R.gap μ.1 μ.2 ν.2 (Fin.lt_def.mpr (by omega)); omega
  · have := R.gap μ.1 ν.2 μ.2 (Fin.lt_def.mpr (by omega)); omega

variable [NeZero L]

theorem card_lineBox_le (σ : R.Choice) (ν : R.Mark) (l : ℕ) :
    #(R.lineBox σ ν l) ≤ (2 * R.r₀ + 1) * (2 * l + R.r₀) := by
  have h : #(Icc (R.pos ν.1 ν.2 - R.r₀) (R.pos ν.1 ν.2 + R.r₀) ×ˢ Ioc (0 : ℤ) (2 * l + R.r₀)) =
      (2 * R.r₀ + 1) * (2 * l + R.r₀) := by
    rw [card_product, Int.card_Icc, Int.card_Ioc]
    congr 1
    omega
  rw [← h]
  refine card_le_card_of_injOn (fun x => (R.tan ν.1 x, R.elev σ ν x)) (fun x hx => ?_) fun x _ y _ hxy => ?_
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_filter_univ x).mp hx
    rw [off] at h₁
    refine mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Ioc.mpr ?_⟩)
    · dsimp only; omega
    · dsimp only; omega
  · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ hxy
    rw [elev, elev] at h₂
    exact ext_face ν.1 (by omega) h₁

theorem card_wallBox_le (σ : R.Choice) (μ : R.Mark) (j l : ℕ) :
    #(R.wallBox σ μ j l) ≤ 2 * ((2 * R.r₀ + 1) * (2 * l + R.r₀)) := by
  refine (card_biUnion_le_card_mul _ _ _ fun ν _ => card_lineBox_le σ ν l).trans (Nat.mul_le_mul_right _ ?_)
  -- a mark of the wall is determined by its side
  have h : #({0, 1} : Finset ℕ) = 2 := rfl
  rw [← h]
  refine card_le_card_of_injOn (fun ν => if (ν.2 : ℕ) = μ.2 + j + 1 then 0 else 1) (fun ν _ => ?_)
    fun ν hν ν' hν' e => ?_
  · dsimp only
    split_ifs <;> simp
  · obtain ⟨h₁, h₂⟩ := (mem_filter_univ ν).mp hν
    obtain ⟨h₃, h₄⟩ := (mem_filter_univ ν').mp hν'
    dsimp only at e
    refine Prod.ext (h₁.trans h₃.symm) (Fin.ext ?_)
    split_ifs at e <;> omega

/-- **The sites of a wall.** A term that meets the levels `j` and `j + 1`, and has a site within `l` of the
support of some field, is contained in `wallBox σ μ j l`. This set has at most `2 (2 r₀ + 1) (2 l + r₀)`
sites. -/
theorem subset_wallBox (hw : R.r₀ ≤ R.w) (hZ : DiamLE Z R.r₀) (h : R.IsOuter σ Z)
    (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hp : p ∈ Z) (hq : q ∈ Z) (h₁ : R.wall μ p = j)
    (h₂ : R.wall μ q = j + 1) {a : R.Arc} {y : Site L} (hx : x ∈ Z) (hy : y ∈ R.fld σ a)
    (hxy : Site.dist x y ≤ l) : Z ⊆ R.wallBox σ μ j l := by
  haveI := R.neZero
  have h₀ := R.scales
  obtain ⟨ν, hν, hc⟩ := exists_mem_wallMarks hw hZ h hr hp hq h₁ h₂
  intro x' hx'
  refine mem_biUnion.mpr ⟨ν, hν, (mem_filter_univ x').mpr ?_⟩
  obtain ⟨-, h₃, h₄⟩ := elev_of_crosses hw hZ h hr hc hx'
  have h₅ := (elev_bounds_of_crosses hw hZ h hr hc hx).1 a y hy
  have h₆ := (supDist_le_dist x' x).trans (hZ x' hx' x hx)
  have h₇ := hr x hx
  have h₈ := hr x' hx'
  rw [R.supDist_eq_face ν.1 (by omega)] at h₆
  rw [elev] at h₄ h₅ ⊢
  exact ⟨h₃, h₄, by omega⟩

end Walls

end RingData

/-! ### Disks -/

/-- The prescribed positions of the six designated lines of a face: a cut line at `-W` and one at `W`, and
lines at distance `D₁` on both sides of each of them. -/
def lineTarget (W D₁ : ℕ) (j : Fin 6) : ℤ := ![-(W + D₁ : ℤ), -W, -W + D₁, W - D₁, W, W + D₁] j

/-- **One disk of the mesh.** A ring, a closed curve `c` at distance about `D / 2` outside the ring, the
boundary of the disk at distance about `D`, and six designated lines on every face, which start at marks. All
curves and lines run along boundaries of cells. -/
structure DiskData {L ρ₀ : ℕ} (G : Scales L ρ₀) extends RingData L where
  /-- The half width of the end regions of the designated lines. -/
  D₁ : ℕ
  /-- The distance between the ring and the boundary of the disk. -/
  D : ℕ
  /-- The distances of the four faces of the curve `c` from the center. -/
  cl : Fin 4 → ℕ
  /-- The distances of the four faces of the boundary of the disk from the center. -/
  dl : Fin 4 → ℕ
  /-- The marks at which the designated lines start. -/
  lab : Fin 4 → Fin 6 → Fin K
  range_eq : r₀ = ρ₀
  /-- A term cannot jump over an opening. -/
  range_le : r₀ ≤ w
  scale_cell : 100 * G.side 0 ≤ u
  scale_D₁ : 10000 * u ≤ D₁
  scale_D : 10000 * D₁ ≤ D
  scale_D_r : 10000 * D ≤ r
  cl_ge : ∀ f, 2 * r + D ≤ 2 * cl f
  cl_le : ∀ f, 2 * cl f ≤ 2 * r + D + 4 * G.side 0 + 4
  dl_ge : ∀ f, r + D ≤ dl f
  dl_le : ∀ f, dl f ≤ r + D + 2 * G.side 0 + 2
  /-- The designated lines are near the prescribed positions, with `W = r / 10`. -/
  lab_near : ∀ f j, (pos f (lab f j) - lineTarget (r / 10) D₁ j).natAbs ≤ 4 * u
  /-- The center is a corner of a cell. -/
  edge_center : G.IsEdge c.1 ∧ G.IsEdge c.2
  /-- The mark lines run along boundaries of cells. -/
  edge_pos : ∀ f k, G.IsEdge (![c.2, c.1, c.2, c.1] f + (pos f k : ZMod L))
  edge_cl : ∀ f, G.IsEdge
    (![c.1 + (cl f : ZMod L), c.2 + (cl f : ZMod L), c.1 - (cl f : ZMod L), c.2 - (cl f : ZMod L)] f)
  edge_dl : ∀ f, G.IsEdge
    (![c.1 + (dl f : ZMod L), c.2 + (dl f : ZMod L), c.1 - (dl f : ZMod L), c.2 - (dl f : ZMod L)] f)

namespace DiskData
open RingData RingGeometry

section Defs
variable {ρ₀ : ℕ} {G : Scales L ρ₀} (S : DiskData G)

/-- The box about the center with faces at the distances `e f`. -/
def rect [NeZero L] (e : Fin 4 → ℕ) : Finset (Site L) :=
  {p | (-(e 2 : ℤ) ≤ S.X p ∧ S.X p < e 0) ∧ -(e 3 : ℤ) ≤ S.Y p ∧ S.Y p < e 1}

/-- The disk. -/
def disk [NeZero L] : Finset (Site L) := S.rect S.dl

/-- The box inside the curve `c`. -/
def cbox [NeZero L] : Finset (Site L) := S.rect S.cl

/-- The sites of the disk that the opened Hamiltonian and the regions of the gates can use: those up to the
depth `5 N g` below the square of radius `r`. The supports of the fields have depth at most `4 N g`, and the
regions about them are larger by at most `N g`. -/
def used [NeZero L] : Finset (Site L) := {p ∈ S.disk | S.r ≤ S.rho p + 5 * (S.N * S.g)}

/-- The mark at which the designated line `l` starts. -/
def line (l : Fin 4 × Fin 6) : S.Mark := (l.1, S.lab l.1 l.2)

/-- The pieces between the designated lines. The piece `inl (f, j)` lies on the face `f` between the lines `j`
and `j + 1`, and `inr j` contains the corner `j`. -/
abbrev Piece := (Fin 4 × Fin 5) ⊕ Fin 4

/-- The number of designated lines among the first `m` marks of a face. -/
def lineCnt (f : Fin 4) (m : ℕ) : ℕ := #{j : Fin 6 | (S.lab f j : ℕ) < m}

/-- The piece after the first `m` marks of the face `f`. -/
def pieceOf (f : Fin 4) (m : ℕ) : Piece :=
  if h : 1 ≤ S.lineCnt f m ∧ S.lineCnt f m < 6 then .inl (f, ⟨S.lineCnt f m - 1, by omega⟩)
  else if S.lineCnt f m = 0 then .inr (cneg f) else .inr (cpos f)

/-- The piece that contains an arc. -/
def pieceOfArc : S.Arc → Piece
  | .inl (f, i) => S.pieceOf f (i + 1)
  | .inr j => .inr j

/-- The piece of a site. It is used for `rho p > r - 10 u`. -/
def piece (p : Site L) : Piece := S.pieceOfArc (S.sec p)

/-- The part of the opened disk inside the curve `c` that belongs to one piece. -/
def part [NeZero L] (κ : Piece) : Finset (Site L) :=
  {p ∈ S.cbox | S.r ≤ S.rho p + 5 * (S.N * S.g) ∧ S.piece p = κ}

end Defs

section Curves
variable {ρ₀ : ℕ} {G : Scales L ρ₀} {S : DiskData G} {σ : S.Choice} {p q x : Site L}
  {Z : Finset (Site L)} {e : Fin 4 → ℕ} {n : ℕ}

/-- All scales in one statement. -/
theorem lengths (S : DiskData G) : (1 ≤ S.w ∧ S.w ≤ S.hmax ∧
    10000 * (S.w + S.hmax + S.r₀ + S.s) ≤ S.N * S.g ∧ S.g ≤ S.N * S.g ∧ 10000 * (S.N * S.g) ≤ S.u ∧
      1000 * S.u ≤ S.r ∧ 16 * S.r ≤ L) ∧
    S.r₀ = ρ₀ ∧ S.r₀ ≤ S.w ∧ 100 * G.side 0 ≤ S.u ∧ 10000 * S.u ≤ S.D₁ ∧ 10000 * S.D₁ ≤ S.D ∧
    10000 * S.D ≤ S.r :=
  ⟨S.toRingData.scales, S.range_eq, S.range_le, S.scale_cell, S.scale_D₁, S.scale_D, S.scale_D_r⟩

variable [NeZero L]

theorem mem_rect : p ∈ S.rect e ↔
    (-(e 2 : ℤ) ≤ S.X p ∧ S.X p < e 0) ∧ -(e 3 : ℤ) ≤ S.Y p ∧ S.Y p < e 1 := mem_filter_univ p

theorem rho_le_of_mem_rect (h : ∀ f, e f ≤ n) (hp : p ∈ S.rect e) : S.rho p ≤ n := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_rect.mp hp
  have h₅ := S.toRingData.rho_eq_max (p := p)
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

theorem le_rho_of_notMem_rect (h : ∀ f, n ≤ e f) (hp : p ∉ S.rect e) : n ≤ S.rho p := by
  rw [mem_rect] at hp
  have h₅ := S.toRingData.rho_eq_max (p := p)
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

/-- A set of diameter at most `ρ₀` that meets a box and its complement lies near the boundary. -/
theorem rho_of_cross_rect {n' : ℕ} (h : ∀ f, n ≤ e f) (h' : ∀ f, e f ≤ n') (hZ : DiamLE Z ρ₀)
    (h₁ : ¬ Disjoint Z (S.rect e)) (h₂ : ¬ Z ⊆ S.rect e) (hp : p ∈ Z) :
    n ≤ S.rho p + ρ₀ ∧ S.rho p ≤ n' + ρ₀ := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨y, hy, hy'⟩ := not_subset.mp h₂
  have h₃ := rho_le_of_mem_rect h' hx'
  have h₄ := le_rho_of_notMem_rect h hy'
  have h₅ := (supDist_le_dist x p).trans (hZ x hx p hp)
  have h₆ := (supDist_le_dist y p).trans (hZ y hy p hp)
  have h₇ := S.toRingData.rho_le_add' x p
  have h₈ := S.toRingData.rho_le_add y p
  omega

theorem rho_le_of_mem_disk (hp : p ∈ S.disk) : S.rho p ≤ S.r + S.D + 2 * G.side 0 + 2 :=
  rho_le_of_mem_rect S.dl_le hp

theorem rho_le_of_mem_cbox (hp : p ∈ S.cbox) : S.rho p ≤ S.r + S.D / 2 + 2 * G.side 0 + 2 :=
  rho_le_of_mem_rect (fun f => by have := S.cl_le f; omega) hp

theorem mem_disk_of_rho_lt (hp : S.rho p < S.r + S.D) : p ∈ S.disk := by
  by_contra h
  exact absurd (le_rho_of_notMem_rect S.dl_ge h) (not_le.mpr hp)

theorem mem_cbox_of_rho_lt (hp : 2 * S.rho p < 2 * S.r + S.D) : p ∈ S.cbox := by
  by_contra h
  have := le_rho_of_notMem_rect (S := S) (n := (2 * S.r + S.D + 1) / 2)
    (fun f => by have := S.cl_ge f; omega) h
  omega

theorem cbox_subset_disk (S : DiskData G) : S.cbox ⊆ S.disk := fun p hp => by
  have h₁ := S.lengths
  have h₂ := rho_le_of_mem_cbox hp
  exact mem_disk_of_rho_lt (by omega)

/-- **Fact 1.** A set of diameter at most `ρ₀` that crosses the curve `c` lies at distance `r + D / 2`, up to
`u`, from the center. -/
theorem rho_of_cross_cbox (hZ : DiamLE Z ρ₀) (h₁ : ¬ Disjoint Z S.cbox) (h₂ : ¬ Z ⊆ S.cbox) (hp : p ∈ Z) :
    S.r + S.D / 2 ≤ S.rho p + S.u ∧ S.rho p ≤ S.r + S.D / 2 + S.u := by
  have h := S.lengths
  have h₃ := rho_of_cross_rect (S := S) (n := S.r + S.D / 2) (n' := S.r + S.D / 2 + 2 * G.side 0 + 2)
    (fun f => by have := S.cl_ge f; omega) (fun f => by have := S.cl_le f; omega) hZ h₁ h₂ hp
  omega

/-- **Fact 1.** A set of diameter at most `ρ₀` that crosses the boundary of the disk lies at distance `r + D`,
up to `u`, from the center. -/
theorem rho_of_cross_disk (hZ : DiamLE Z ρ₀) (h₁ : ¬ Disjoint Z S.disk) (h₂ : ¬ Z ⊆ S.disk) (hp : p ∈ Z) :
    S.r + S.D ≤ S.rho p + S.u ∧ S.rho p ≤ S.r + S.D + S.u := by
  have h := S.lengths
  have h₃ := rho_of_cross_rect (S := S) S.dl_ge S.dl_le hZ h₁ h₂ hp
  omega

omit [NeZero L] in
/-- Different distances from the center are a lower bound for the distance. -/
theorem le_dist_of_rho (S : DiskData G) (h : S.rho p + n ≤ S.rho q) : n ≤ Site.dist p q := by
  have h₁ := S.toRingData.rho_le_add' p q
  have h₂ := supDist_le_dist p q
  omega

/-- **Fact 1.** The supports of the fields are at distance at least `D / 4` from the terms that cross the
curve `c`. -/
theorem dist_fld_cbox {a : S.Arc} (hq : q ∈ S.fld σ a) (hZ : DiamLE Z ρ₀)
    (h₁ : ¬ Disjoint Z S.cbox) (h₂ : ¬ Z ⊆ S.cbox) (hp : p ∈ Z) : S.D ≤ 4 * Site.dist q p := by
  have h := S.lengths
  have h₃ := (rho_of_cross_cbox hZ h₁ h₂ hp).1
  have h₄ : S.rho q ≤ S.r + 30 * S.hmax := (rho_of_mem_fld hq).2
  have := S.le_dist_of_rho (p := q) (q := p) (n := S.D / 2 - S.u - 30 * S.hmax) (by omega)
  omega

/-- **Fact 1.** The terms that cross the two curves are at distance at least `D / 4` from each other. -/
theorem dist_cbox_disk {Z' : Finset (Site L)} (hZ : DiamLE Z ρ₀) (h₁ : ¬ Disjoint Z S.cbox)
    (h₂ : ¬ Z ⊆ S.cbox) (hZ' : DiamLE Z' ρ₀) (h₁' : ¬ Disjoint Z' S.disk) (h₂' : ¬ Z' ⊆ S.disk)
    (hp : p ∈ Z) (hq : q ∈ Z') : S.D ≤ 4 * Site.dist p q := by
  have h := S.lengths
  have h₃ := (rho_of_cross_cbox hZ h₁ h₂ hp).2
  have h₄ := (rho_of_cross_disk hZ' h₁' h₂' hq).1
  have := S.le_dist_of_rho (p := p) (q := q) (n := S.D / 2 - 2 * S.u) (by omega)
  omega

/-- The opened disk uses only `used`. -/
theorem outer_subset_used (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) :
    Z ⊆ S.used := fun p hp => by
  have h₁ := S.lengths
  have h₂ := le_rho_of_outer (R := S.toRingData) (hZ.mono S.range_eq.ge) h hp
  exact mem_filter.mpr ⟨hd hp, by omega⟩

/-- The supports of the fields lie inside the curve `c`, in the part that the opened disk uses. -/
theorem mem_cbox_of_mem_fld {a : S.Arc} (hp : p ∈ S.fld σ a) :
    p ∈ S.cbox ∧ S.r ≤ S.rho p + 4 * (S.N * S.g) := by
  have h₁ := S.lengths
  obtain ⟨h₂, h₃⟩ := rho_of_mem_fld hp
  change S.rho p ≤ S.r + 30 * S.hmax at h₃
  exact ⟨mem_cbox_of_rho_lt (by omega), h₂⟩

theorem fld_subset_used (S : DiskData G) (σ : S.Choice) (a : S.Arc) : S.fld σ a ⊆ S.used := fun p hp => by
  obtain ⟨h₁, h₂⟩ := mem_cbox_of_mem_fld hp
  exact mem_filter.mpr ⟨S.cbox_subset_disk h₁, by omega⟩

/-- The center of the disk is not used. -/
theorem center_notMem_used (S : DiskData G) : S.c ∈ S.disk ∧ S.c ∉ S.used := by
  have h₁ := S.lengths
  have h₂ : S.rho S.c = 0 := by rw [rho, supDist, sub_self, sub_self, cyc_zero, max_self]
  exact ⟨mem_disk_of_rho_lt (by omega), fun h => by have := (mem_filter.mp h).2; omega⟩

end Curves

end DiskData

/-! ### Pieces between the designated lines -/

/-- If the indices with a property form an initial segment, they are the first ones. -/
theorem RingGeometry.iff_lt_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (i : Fin n) : P i ↔ (i : ℕ) < #{j | P j} := by
  constructor
  · intro h
    have h₁ : Iic i ⊆ ({j | P j} : Finset (Fin n)) := fun j hj =>
      (mem_filter_univ j).mpr (hP j i (mem_Iic.mp hj) h)
    have h₂ := card_le_card h₁
    rw [Fin.card_Iic] at h₂
    exact h₂
  · intro h
    by_contra hcon
    have h₁ : ({j | P j} : Finset (Fin n)) ⊆ Iio i := fun j hj =>
      mem_Iio.mpr (lt_of_not_ge fun hij => hcon (hP i j hij ((mem_filter_univ j).mp hj)))
    have h₂ := card_le_card h₁
    rw [Fin.card_Iio] at h₂
    exact absurd h (not_lt.mpr h₂)

/-- The prescribed positions are at distance at least `D₁` from each other. -/
theorem lineTarget_add_le {W D₁ : ℕ} (h : 3 * D₁ ≤ 2 * W) {i j : Fin 6} (hij : i < j) :
    lineTarget W D₁ i + D₁ ≤ lineTarget W D₁ j := by
  have h₁ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases h₁ i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₁ j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd hij (by decide)
      | (simp only [lineTarget, Matrix.cons_val]; omega)

namespace DiskData
open RingData RingGeometry

section Pieces
variable {ρ₀ : ℕ} {G : Scales L ρ₀} {S : DiskData G} {σ : S.Choice} {p q x : Site L}
  {Z : Finset (Site L)} {f : Fin 4} {l l' : Fin 4 × Fin 6}

/-- The designated lines of a face are at distance at least `D₁ - 8 u` from each other. -/
theorem lab_add_le (S : DiskData G) (f : Fin 4) {i j : Fin 6} (hij : i < j) :
    S.pos f (S.lab f i) + S.D₁ ≤ S.pos f (S.lab f j) + 8 * S.u := by
  have h := S.lengths
  have h₁ := S.lab_near f i
  have h₂ := S.lab_near f j
  have h₃ := lineTarget_add_le (W := S.r / 10) (D₁ := S.D₁) (by omega) hij
  omega

/-- The labels are strictly increasing. -/
theorem lab_strictMono (S : DiskData G) (f : Fin 4) : StrictMono (S.lab f) := fun i j hij => by
  have h := S.lengths
  have h₁ := S.lab_add_le f hij
  by_contra h₂
  have h₃ := pos_mono (R := S.toRingData) f (not_lt.mp h₂)
  omega

/-- The designated lines stay in the middle of the faces. -/
theorem natAbs_pos_lab_le (S : DiskData G) (f : Fin 4) (j : Fin 6) :
    (S.pos f (S.lab f j)).natAbs ≤ S.r / 10 + S.D₁ + 4 * S.u := by
  have h₁ := S.lab_near f j
  have h₂ : (lineTarget (S.r / 10) S.D₁ j).natAbs ≤ S.r / 10 + S.D₁ := by
    have h := S.lengths
    have h₃ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
    rcases h₃ j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lineTarget, Matrix.cons_val] <;> omega
  omega

theorem line_injective (S : DiskData G) : Function.Injective S.line := fun l l' h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  obtain ⟨f, j⟩ := l
  obtain ⟨f', j'⟩ := l'
  dsimp only [line] at h₁ h₂
  subst h₁
  rw [(S.lab_strictMono f).injective h₂]

/-- The lines among the first `m` marks. -/
theorem lab_lt_iff {m : ℕ} (j : Fin 6) : (S.lab f j : ℕ) < m ↔ (j : ℕ) < S.lineCnt f m :=
  iff_lt_card (P := fun j => (S.lab f j : ℕ) < m)
    (fun _ _ hij h => lt_of_le_of_lt ((S.lab_strictMono f).monotone hij) h) j

theorem lineCnt_le (f : Fin 4) (m : ℕ) : S.lineCnt f m ≤ 6 :=
  (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])

theorem lineCnt_zero : S.lineCnt f 0 = 0 := by simp [lineCnt]

theorem lineCnt_K : S.lineCnt f S.K = 6 := by
  rw [lineCnt, filter_true_of_mem fun j _ => (S.lab f j).isLt, card_univ, Fintype.card_fin]

theorem pieceOfArc_arcOf {m : ℕ} (hm : m ≤ S.K) : S.pieceOfArc (S.arcOf f m) = S.pieceOf f m := by
  rcases Nat.eq_zero_or_pos m with rfl | h₁
  · rw [arcOf_zero, pieceOfArc, pieceOf, dif_neg (by rw [lineCnt_zero]; omega), if_pos lineCnt_zero]
  rcases hm.lt_or_eq with h₂ | rfl
  · rw [arcOf_of_lt h₁ h₂, pieceOfArc]
    congr 1
    dsimp only
    omega
  · rw [arcOf_K, pieceOfArc, pieceOf, dif_neg (by rw [lineCnt_K]; omega), if_neg (by rw [lineCnt_K]; omega)]

/-- The piece can be computed in every face with a large normal coordinate. -/
theorem piece_eq (h : S.r < S.nrm f p + 10 * S.u) :
    S.piece p = S.pieceOf f (S.cnt f (S.tan f p)) := by
  rw [piece, sec_eq h, pieceOfArc_arcOf (S.toRingData.cnt_le _ _)]

/-- A mark without a designated line separates two arcs of one piece. -/
theorem pieceOf_succ {m : ℕ} (h : ∀ j, (S.lab f j : ℕ) ≠ m) : S.pieceOf f (m + 1) = S.pieceOf f m := by
  have h₁ : S.lineCnt f (m + 1) = S.lineCnt f m := by
    refine congrArg card (filter_congr fun j _ => ?_)
    have := h j
    omega
  simp only [pieceOf, h₁]

/-- The designated lines before `p`. -/
theorem pos_lab_le_iff (j : Fin 6) : S.pos f (S.lab f j) ≤ S.tan f p ↔
    (j : ℕ) < S.lineCnt f (S.cnt f (S.tan f p)) := by
  rw [← lab_lt_iff]
  exact pos_le_iff _

/-- **Fact 2, the strips.** For `rho p > r - 10 u` the piece `inl (f, j)` consists of the sites of the face
`f` between the designated lines `j` and `j + 1`. -/
theorem piece_eq_inl_iff (h : S.r < S.rho p + 10 * S.u) {j : Fin 5} : S.piece p = .inl (f, j) ↔
    S.nrm f p = S.rho p ∧ S.pos f (S.lab f j.castSucc) ≤ S.tan f p ∧
      S.tan f p < S.pos f (S.lab f j.succ) := by
  have key : ∀ f, S.nrm f p = S.rho p → (S.piece p = .inl (f, j) ↔
      S.lineCnt f (S.cnt f (S.tan f p)) = j + 1) := fun f hf => by
    have h₁ := S.lineCnt_le f (S.cnt f (S.tan f p))
    have hj := j.isLt
    rw [piece_eq (f := f) (by omega), pieceOf]
    split_ifs with h₂ h₃
    · rw [Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h₄⟩
        have h₄ := congrArg Fin.val h₄
        dsimp only at h₄
        omega
      · intro h₄
        exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
    · exact ⟨fun h => h.elim, fun h => by omega⟩
    · exact ⟨fun h => h.elim, fun h => by omega⟩
  constructor
  · intro hp
    -- the face of the piece is the face of the site
    have h₁ := S.toRingData.nrm_face p
    have h₂ : S.face p = f := by
      have h₃ := S.lineCnt_le (S.face p) (S.cnt (S.face p) (S.tan (S.face p) p))
      rw [piece_eq (f := S.face p) (by omega), pieceOf] at hp
      split_ifs at hp with h₄ h₅
      exact (Prod.mk.inj (Sum.inl.inj hp)).1
    rw [h₂] at h₁
    have h₃ := (key f h₁).mp hp
    refine ⟨h₁, (pos_lab_le_iff _).mpr ?_, not_le.mp fun h₄ => ?_⟩
    · rw [h₃, Fin.val_castSucc]; omega
    · have := (pos_lab_le_iff _).mp h₄
      rw [h₃, Fin.val_succ] at this
      omega
  · rintro ⟨h₁, h₂, h₃⟩
    have h₄ := (pos_lab_le_iff _).mp h₂
    have h₅ := mt (pos_lab_le_iff (S := S) (f := f) (p := p) j.succ).mpr (not_le.mpr h₃)
    rw [Fin.val_castSucc] at h₄
    rw [Fin.val_succ] at h₅
    exact (key f h₁).mpr (by omega)

/-- **Fact 2, the corner pieces**, beyond the last designated line of a face. -/
theorem piece_eq_cpos_iff (h : S.r < S.rho p + 10 * S.u) (hf : S.nrm f p = S.rho p) :
    S.piece p = .inr (cpos f) ↔ S.pos f (S.lab f 5) ≤ S.tan f p := by
  have h₁ := S.lineCnt_le f (S.cnt f (S.tan f p))
  rw [pos_lab_le_iff, piece_eq (f := f) (by omega), pieceOf]
  have h₂ : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [h₂]
  split_ifs with h₃ h₄
  · exact ⟨fun h => h.elim, fun h => by omega⟩
  · exact ⟨fun h => absurd (Sum.inr.inj h) (cneg_ne_cpos f), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- **Fact 2, the corner pieces**, before the first designated line of a face. -/
theorem piece_eq_cneg_iff (h : S.r < S.rho p + 10 * S.u) (hf : S.nrm f p = S.rho p) :
    S.piece p = .inr (cneg f) ↔ S.tan f p < S.pos f (S.lab f 0) := by
  have h₁ := S.lineCnt_le f (S.cnt f (S.tan f p))
  rw [← not_le, pos_lab_le_iff, piece_eq (f := f) (by omega), pieceOf]
  have h₂ : ((0 : Fin 6) : ℕ) = 0 := rfl
  rw [h₂]
  split_ifs with h₃ h₄
  · exact ⟨fun h => h.elim, fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · exact ⟨fun h => absurd (Sum.inr.inj h).symm (cneg_ne_cpos f), fun h => by omega⟩

variable [NeZero L]

/-- Conditions of the facts on crossing terms, for terms in the disk. -/
theorem rho_le_two_mul (hZ : Z ⊆ S.disk) (hp : p ∈ Z) : S.rho p ≤ 2 * S.r := by
  have h := S.lengths
  have := rho_le_of_mem_disk (hZ hp)
  omega

/-- **Fact 2.** A term of the opened disk lies in one piece, or it crosses a designated line. -/
theorem piece_eq_or_crosses (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) :
    (∀ p ∈ Z, ∀ q ∈ Z, S.piece p = S.piece q) ∨ ∃ l, S.Crosses (S.line l) Z := by
  have hZ' : DiamLE Z S.r₀ := hZ.mono S.range_eq.ge
  rcases sec_eq_or_crosses hZ' h (fun x hx => rho_le_two_mul hd hx) with h₁ | ⟨μ, hμ⟩
  · exact .inl fun p hp q hq => by rw [piece, piece, h₁ p hp q hq]
  by_cases hl : ∃ l, S.line l = μ
  · obtain ⟨l, rfl⟩ := hl
    exact .inr ⟨l, hμ⟩
  left
  have hi := μ.2.isLt
  have h₂ : S.pieceOfArc (S.arcOf μ.1 (μ.2 + 1)) = S.pieceOfArc (S.arcOf μ.1 μ.2) := by
    rw [pieceOfArc_arcOf (Nat.succ_le_of_lt hi), pieceOfArc_arcOf hi.le]
    exact pieceOf_succ fun j hj => hl ⟨(μ.1, j), Prod.ext rfl (Fin.ext hj)⟩
  have h₃ : ∀ p ∈ Z, S.piece p = S.pieceOfArc (S.arcOf μ.1 μ.2) := fun p hp => by
    rw [piece, sec_of_crosses S.range_le hZ' h (fun x hx => rho_le_two_mul hd hx) hμ hp]
    split_ifs
    · rfl
    · exact h₂
  exact fun p hp q hq => (h₃ p hp).trans (h₃ q hq).symm

/-- **Fact 2.** A term crosses at most one designated line. -/
theorem line_unique (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) (hl : S.Crosses (S.line l) Z)
    (hl' : S.Crosses (S.line l') Z) : l = l' :=
  S.line_injective (crosses_unique S.range_le (hZ.mono S.range_eq.ge) h
    (fun _ hx => rho_le_two_mul hd hx) hl hl')

/-- **Fact 2.** A term of the opened disk that crosses a mark line, designated or not, has all its sites on
the face of the mark, within `ρ₀` of the line and higher than `w` above the center of the opening. -/
theorem elev_of_crosses_disk (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) {μ : S.Mark}
    (hμ : S.Crosses μ Z) (hx : x ∈ Z) :
    S.nrm μ.1 x = S.rho x ∧ S.off μ x ≤ ρ₀ ∧ (S.w : ℤ) < S.elev σ μ x := by
  have h₁ := elev_of_crosses S.range_le (hZ.mono S.range_eq.ge) h (fun _ hx => rho_le_two_mul hd hx) hμ hx
  rwa [S.range_eq] at h₁

theorem mem_part {κ : Piece} : p ∈ S.part κ ↔
    p ∈ S.cbox ∧ S.r ≤ S.rho p + 5 * (S.N * S.g) ∧ S.piece p = κ := mem_filter

/-- **Fact 2, splitting.** After the terms that cross the curve `c` and those that cross designated lines have
been deleted, every remaining term inside `c` lies in one part. -/
theorem exists_subset_part (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hc : Z ⊆ S.cbox)
    (hl : ∀ l, ¬ S.Crosses (S.line l) Z) : ∃ κ, Z ⊆ S.part κ := by
  obtain ⟨p, hp, -⟩ := h.2
  have hd := hc.trans S.cbox_subset_disk
  have h₁ := (piece_eq_or_crosses hZ h hd).resolve_right fun ⟨l, h⟩ => hl l h
  exact ⟨S.piece p, fun q hq => mem_part.mpr
    ⟨hc hq, (mem_filter.mp (outer_subset_used hZ h hd hq)).2, h₁ q hq p hp⟩⟩

/-- **Fact 2, the fields.** The support of a field lies in one part. -/
theorem fld_subset_part (S : DiskData G) (σ : S.Choice) (a : S.Arc) : S.fld σ a ⊆ S.part (S.pieceOfArc a) :=
  fun p hp => by
    obtain ⟨h₁, h₂⟩ := mem_cbox_of_mem_fld hp
    exact mem_part.mpr ⟨h₁, by omega, by rw [piece, sec_of_mem_fld hp]⟩

theorem disjoint_part {κ κ' : Piece} (h : κ ≠ κ') : Disjoint (S.part κ) (S.part κ') :=
  disjoint_left.mpr fun _ h₁ h₂ => h ((mem_part.mp h₁).2.2.symm.trans (mem_part.mp h₂).2.2)

/-- The parts cover the used sites inside the curve `c`. -/
theorem biUnion_part (S : DiskData G) : univ.biUnion S.part = S.cbox ∩ S.used := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, mem_part, exists_and_left, exists_eq', and_true, mem_inter,
    used, mem_filter]
  exact ⟨fun h => ⟨h.1, S.cbox_subset_disk h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end Pieces

end DiskData

/-! ### Cells, walls at the designated lines, and numbers of sites -/

namespace DiskData
open RingData RingGeometry

section Cells
variable {ρ₀ : ℕ} {G : Scales L ρ₀} {S : DiskData G} [NeZero L] {σ : S.Choice} {p q : Site L}
  {e : Fin 4 → ℕ}

/-- Two sites of one cell are at distance at most `side 0` in the maximum norm. -/
theorem supDist_le_of_idx_eq (h : G.idx 0 p = G.idx 0 q) : supDist p q ≤ G.side 0 := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  exact max_le (cyc_le_of_arcIdx_eq (G.num_pos 0) h₁) (cyc_le_of_arcIdx_eq (G.num_pos 0) h₂)

/-- A box with faces along cell boundaries is a union of cells. -/
theorem mem_rect_congr (he : ∀ f, G.IsEdge
    (![S.c.1 + (e f : ZMod L), S.c.2 + (e f : ZMod L), S.c.1 - (e f : ZMod L), S.c.2 - (e f : ZMod L)] f))
    (hle : ∀ f, e f ≤ 2 * S.r) (h : G.idx 0 p = G.idx 0 q) : p ∈ S.rect e ↔ q ∈ S.rect e := by
  have h₀ := S.lengths
  have h₁ := supDist_le_of_idx_eq h
  have h₂ := S.toRingData.rho_le_add p q
  have h₃ := S.toRingData.rho_le_add' p q
  by_cases h₄ : S.rho p ≤ 3 * S.r
  · obtain ⟨h₅, h₆⟩ := Prod.ext_iff.mp h
    have h₇ := S.toRingData.rho_eq_max (p := p)
    have h₈ := S.toRingData.rho_eq_max (p := q)
    have hL : 4 * G.side 0 < L := by omega
    have x₁ : 4 * (S.X p).natAbs ≤ L := by omega
    have x₂ : 4 * (S.X q).natAbs ≤ L := by omega
    have y₁ : 4 * (S.Y p).natAbs ≤ L := by omega
    have y₂ : 4 * (S.Y q).natAbs ≤ L := by omega
    have e₀ : G.IsEdge (S.c.1 + (((e 0 : ℕ) : ℤ) : ZMod L)) := by rw [Int.cast_natCast]; exact he 0
    have e₁ : G.IsEdge (S.c.2 + (((e 1 : ℕ) : ℤ) : ZMod L)) := by rw [Int.cast_natCast]; exact he 1
    have e₂ : G.IsEdge (S.c.1 + ((-((e 2 : ℕ) : ℤ) : ℤ) : ZMod L)) := by
      rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]; exact he 2
    have e₃ : G.IsEdge (S.c.2 + ((-((e 3 : ℕ) : ℤ) : ℤ) : ZMod L)) := by
      rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]; exact he 3
    have i₀ : ((e 0 : ℕ) : ℤ) ≤ S.X p ↔ ((e 0 : ℕ) : ℤ) ≤ S.X q := e₀.le_iff h₅ hL x₁ x₂
    have i₁ : ((e 1 : ℕ) : ℤ) ≤ S.Y p ↔ ((e 1 : ℕ) : ℤ) ≤ S.Y q := e₁.le_iff h₆ hL y₁ y₂
    have i₂ : -((e 2 : ℕ) : ℤ) ≤ S.X p ↔ -((e 2 : ℕ) : ℤ) ≤ S.X q := e₂.le_iff h₅ hL x₁ x₂
    have i₃ : -((e 3 : ℕ) : ℤ) ≤ S.Y p ↔ -((e 3 : ℕ) : ℤ) ≤ S.Y q := e₃.le_iff h₆ hL y₁ y₂
    rw [mem_rect, mem_rect, i₂, i₃, ← not_le, ← not_le, i₀, i₁, not_le, not_le]
  · exact iff_of_false (fun h => by have := rho_le_of_mem_rect hle h; omega)
      fun h => by have := rho_le_of_mem_rect hle h; omega

/-- **The boundary of the disk runs along cell boundaries.** -/
theorem mem_disk_congr (h : G.idx 0 p = G.idx 0 q) : p ∈ S.disk ↔ q ∈ S.disk :=
  mem_rect_congr S.edge_dl (fun f => by have := S.dl_le f; have := S.lengths; omega) h

/-- **The curve `c` runs along cell boundaries.** -/
theorem mem_cbox_congr (h : G.idx 0 p = G.idx 0 q) : p ∈ S.cbox ↔ q ∈ S.cbox :=
  mem_rect_congr S.edge_cl (fun f => by have := S.cl_le f; have := S.lengths; omega) h

/-- **The mark lines run along cell boundaries.** -/
theorem pos_le_tan_congr (h : G.idx 0 p = G.idx 0 q) (hp : S.rho p ≤ 3 * S.r) (f : Fin 4) (k : Fin S.K) :
    S.pos f k ≤ S.tan f p ↔ S.pos f k ≤ S.tan f q := by
  have h₀ := S.lengths
  have h₁ := supDist_le_of_idx_eq h
  have h₃ := S.toRingData.rho_le_add' p q
  obtain ⟨h₅, h₆⟩ := Prod.ext_iff.mp h
  have h₇ := S.toRingData.rho_eq_max (p := p)
  have h₈ := S.toRingData.rho_eq_max (p := q)
  have hL : 4 * G.side 0 < L := by omega
  have he := S.edge_pos f k
  have x₁ : 4 * (S.X p).natAbs ≤ L := by omega
  have x₂ : 4 * (S.X q).natAbs ≤ L := by omega
  have y₁ : 4 * (S.Y p).natAbs ≤ L := by omega
  have y₂ : 4 * (S.Y q).natAbs ≤ L := by omega
  obtain rfl | rfl | rfl | rfl := fin4 f
  · exact he.le_iff h₆ hL y₁ y₂
  · exact he.le_iff h₅ hL x₁ x₂
  · exact he.le_iff h₆ hL y₁ y₂
  · exact he.le_iff h₅ hL x₁ x₂

/-- **A cell near the square lies in one arc.** -/
theorem sec_eq_of_idx_eq (h : G.idx 0 p = G.idx 0 q) (h₁ : S.r ≤ S.rho p + 9 * S.u) (h₂ : S.rho p ≤ 3 * S.r) :
    S.sec p = S.sec q := by
  have h₀ := S.lengths
  have h₃ := supDist_le_of_idx_eq h
  have h₄ := S.toRingData.rho_le_add' p q
  have h₅ := S.toRingData.nrm_face p
  have h₆ := S.toRingData.supDist_eq_face (S.face p) (p := p) (q := q) (by omega)
  rw [sec_eq (p := p) (f := S.face p) (by omega), sec_eq (p := q) (f := S.face p) (by omega)]
  congr 1
  exact congrArg card (filter_congr fun k _ => pos_le_tan_congr h h₂ _ k)

/-- **A cell of the opened disk lies in one piece.** -/
theorem piece_eq_of_idx_eq (h : G.idx 0 p = G.idx 0 q) (hp : p ∈ S.used) : S.piece p = S.piece q := by
  have h₀ := S.lengths
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  have h₃ := rho_le_of_mem_disk h₁
  rw [piece, piece, sec_eq_of_idx_eq h (by omega) (by omega)]

end Cells

section Numbers
variable {ρ₀ : ℕ} {G : Scales L ρ₀} {S : DiskData G} {p : Site L}

/-- **Fact 4, number of walls.** There are at least `r / (3 u)` marks on both sides of a designated line. -/
theorem le_wallCap_line (S : DiskData G) (l : Fin 4 × Fin 6) : S.r ≤ 3 * S.u * S.wallCap (S.line l) := by
  have h₀ := S.lengths
  have hK := S.one_le_K
  obtain ⟨f, j⟩ := l
  have h₁ := S.natAbs_pos_lab_le f j
  have h₂ := pos_le_add (R := S.toRingData) f (i := S.fstMark) (i' := S.lab f j) (m := S.lab f j)
    (by simp [fstMark])
  have h₃ := pos_le_add (R := S.toRingData) f (i := S.lab f j) (i' := S.lstMark) (m := S.K - 1 - S.lab f j)
    (by have := (S.lab f j).isLt; simp only [lstMark]; omega)
  have h₄ := S.fst_le f S.fstMark rfl
  have h₅ := S.le_lst f S.lstMark (by simp only [lstMark]; omega)
  -- the designated line is far from both ends of the face
  have b₁ : 4 * (S.r : ℤ) ≤ 5 * (S.pos f (S.lab f j) - S.pos f S.fstMark) := by omega
  have b₂ : 4 * (S.r : ℤ) ≤ 5 * (S.pos f S.lstMark - S.pos f (S.lab f j)) := by omega
  have b₃ : (0 : ℤ) ≤ S.r := Int.natCast_nonneg _
  have h₆ : (S.r : ℤ) ≤ 3 * S.u * (S.lab f j : ℕ) := by linarith
  have h₇ : (S.r : ℤ) ≤ 3 * S.u * (S.K - 1 - S.lab f j : ℕ) := by linarith
  change S.r ≤ 3 * S.u * min (S.lab f j : ℕ) (S.K - 1 - S.lab f j)
  rcases min_choice (S.lab f j : ℕ) (S.K - 1 - S.lab f j) with h | h
  · rw [h]; exact_mod_cast h₆
  · rw [h]; exact_mod_cast h₇

/-- **Fact 4, position of the walls.** If at most `k` marks lie between `p` and a designated line and
`3 u (k + 1) ≤ r`, then `p` lies on the face of the line, within `2 u (k + 1)` of it. -/
theorem off_line_le (h : S.r < S.rho p + 10 * S.u) {l : Fin 4 × Fin 6} {k : ℕ} (hk : 3 * S.u * (k + 1) ≤ S.r)
    (hp : S.wall (S.line l) p ≤ k) : S.nrm l.1 p = S.rho p ∧ S.off (S.line l) p ≤ 2 * S.u * (k + 1) := by
  have h₀ := S.lengths
  refine off_le_of_wall_le h ?_ hp
  have h₁ := hk.trans (S.le_wallCap_line l)
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left h₁ (by omega))

variable [NeZero L]

/-- **Fact 5.** The number of sites of the disk. -/
theorem card_disk_le (S : DiskData G) : #S.disk ≤ 100 * S.r ^ 2 := by
  have h₀ := S.lengths
  have h : S.disk ⊆ ({p | supDist S.c p ≤ S.r + S.D + S.u} : Finset (Site L)) := fun p hp => by
    have h₁ := rho_le_of_mem_disk hp
    rw [mem_filter_univ, SeparatedSigns.supDist_comm]
    rw [rho] at h₁
    omega
  refine (card_le_card h).trans ((SeparatedSigns.card_supDist_le _ _).trans ?_)
  calc (2 * (S.r + S.D + S.u) + 1) ^ 2 ≤ (10 * S.r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 100 * S.r ^ 2 := by ring

/-- **Fact 5.** The number of sites that the opened disk uses. -/
theorem card_used_le (S : DiskData G) : #S.used ≤ 100 * S.r * S.D := by
  have h₀ := S.lengths
  have h (f : Fin 4) : #{p ∈ S.used | S.nrm f p = S.rho p} ≤ (2 * S.D) * (5 * S.r) := by
    have h₁ : #(Icc ((S.r : ℤ) - 5 * (S.N * S.g : ℕ)) (S.r + S.D + S.u) ×ˢ Icc (-(2 * S.r : ℤ)) (2 * S.r)) ≤
        (2 * S.D) * (5 * S.r) := by
      rw [card_product, Int.card_Icc, Int.card_Icc]
      exact Nat.mul_le_mul (by omega) (by omega)
    refine le_trans (card_le_card_of_injOn (fun p => (S.nrm f p, S.tan f p)) (fun p hp => ?_)
      fun p _ q _ hpq => ?_) h₁
    · obtain ⟨hp, hf⟩ := mem_filter.mp hp
      obtain ⟨h₂, h₃⟩ := mem_filter.mp hp
      have h₄ := rho_le_of_mem_disk h₂
      have h₅ := S.toRingData.rho_eq f p
      refine mem_coe.mpr (mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩)
      · dsimp only; omega
      · dsimp only; omega
    · exact ext_face f (Prod.ext_iff.mp hpq).1 (Prod.ext_iff.mp hpq).2
  have h₁ : S.used ⊆ (univ : Finset (Fin 4)).biUnion
      fun f => {p ∈ S.used | S.nrm f p = S.rho p} := fun p hp =>
    mem_biUnion.mpr ⟨S.face p, mem_univ _, mem_filter.mpr ⟨hp, S.toRingData.nrm_face p⟩⟩
  refine (card_le_card h₁).trans ((card_biUnion_le_card_mul _ _ _ fun f _ => h f).trans ?_)
  rw [card_univ, Fintype.card_fin]
  calc 4 * (2 * S.D * (5 * S.r)) = 40 * (S.r * S.D) := by ring
    _ ≤ 100 * (S.r * S.D) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * S.r * S.D := by ring

/-- **Fact 5.** Most sites of the disk are not used. -/
theorem le_card_unused (S : DiskData G) : S.r ^ 2 ≤ #(S.disk \ S.used) := by
  have h₀ := S.lengths
  have h₁ : S.r ^ 2 ≤
      #(Icc (-((S.r / 2 : ℕ) : ℤ)) (S.r / 2 : ℕ) ×ˢ Icc (-((S.r / 2 : ℕ) : ℤ)) (S.r / 2 : ℕ)) := by
    rw [card_product, Int.card_Icc, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine h₁.trans (card_le_card_of_injOn (fun x => S.site 0 x.1 x.2) (fun x hx => ?_) fun x hx y hy hxy => ?_)
  · obtain ⟨h₂, h₃⟩ := mem_product.mp (mem_coe.mp hx)
    rw [mem_Icc] at h₂ h₃
    have h₄ := S.toRingData.rho_eq 0 (S.site 0 x.1 x.2)
    rw [nrm_site _ (by omega), tan_site _ (by omega)] at h₄
    refine mem_coe.mpr (mem_sdiff.mpr ⟨mem_disk_of_rho_lt (by dsimp only; omega), fun h => ?_⟩)
    have := (mem_filter.mp h).2
    dsimp only at this
    omega
  · obtain ⟨h₂, h₃⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨h₄, h₅⟩ := mem_product.mp (mem_coe.mp hy)
    rw [mem_Icc] at h₂ h₃ h₄ h₅
    have e₁ := congrArg (S.nrm 0) hxy
    have e₂ := congrArg (S.tan 0) hxy
    dsimp only at e₁ e₂
    rw [nrm_site _ (by omega), nrm_site _ (by omega)] at e₁
    rw [tan_site _ (by omega), tan_site _ (by omega)] at e₂
    exact Prod.ext e₁ e₂

end Numbers

end DiskData

/-! ### Crossing terms and walls in the disk -/

namespace DiskData
open RingData RingGeometry

/-- The piece before a designated line. -/
def pieceBefore (l : Fin 4 × Fin 6) : Piece :=
  if h : 1 ≤ (l.2 : ℕ) then .inl (l.1, ⟨l.2 - 1, by omega⟩) else .inr (cneg l.1)

/-- The piece after a designated line. -/
def pieceAfter (l : Fin 4 × Fin 6) : Piece :=
  if h : (l.2 : ℕ) < 5 then .inl (l.1, ⟨l.2, h⟩) else .inr (cpos l.1)

section Crossing
variable {ρ₀ : ℕ} {G : Scales L ρ₀} {S : DiskData G} {σ : S.Choice} {p q x y : Site L}
  {Z S₀ : Finset (Site L)} {l : Fin 4 × Fin 6} {μ : S.Mark} {j k m : ℕ}

theorem lineCnt_lab (S : DiskData G) (f : Fin 4) (j : Fin 6) :
    S.lineCnt f (S.lab f j) = j ∧ S.lineCnt f (S.lab f j + 1) = j + 1 := by
  have h₁ := lab_lt_iff (S := S) (f := f) (m := S.lab f j) j
  have h₂ := lab_lt_iff (S := S) (f := f) (m := S.lab f j + 1) j
  have h₃ := S.lineCnt_le f (S.lab f j + 1)
  have hj := j.isLt
  constructor
  · refine le_antisymm (not_lt.mp fun h => lt_irrefl _ (h₁.mpr h)) (not_lt.mp fun h => ?_)
    have h₄ := mt (lab_lt_iff (S := S) (f := f) (m := S.lab f j) ⟨S.lineCnt f (S.lab f j), by omega⟩).mp
      (lt_irrefl _)
    exact h₄ (S.lab_strictMono f h)
  · refine le_antisymm (not_lt.mp fun h => ?_) (h₂.mp (Nat.lt_succ_self _))
    have h₄ := (lab_lt_iff (S := S) (f := f) (m := S.lab f j + 1) ⟨j + 1, by omega⟩).mpr h
    have h₅ : S.lab f j < S.lab f ⟨j + 1, by omega⟩ :=
      S.lab_strictMono f (Fin.lt_def.mpr (Nat.lt_succ_self _))
    exact absurd (Fin.lt_def.mp h₅) (by omega)

/-- The level is zero near a mark line, for sites that the opened disk uses. -/
theorem wall_eq_zero_of_off (hx : S.nrm μ.1 x = S.rho x) (h : S.r ≤ S.rho x + 5 * (S.N * S.g))
    (ho : S.off μ x < S.u) : S.wall μ x = 0 := by
  have h₀ := S.lengths
  exact wall_eq_zero (by omega) ho

variable [NeZero L]

/-- **Fact 2, the two sides of a designated line.** -/
theorem piece_of_crosses (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk)
    (hl : S.Crosses (S.line l) Z) (hx : x ∈ Z) : S.piece x =
      if S.tan l.1 x < S.pos l.1 (S.lab l.1 l.2) then pieceBefore l else pieceAfter l := by
  have hi := (S.lab l.1 l.2).isLt
  have hj := l.2.isLt
  obtain ⟨h₁, h₂⟩ := S.lineCnt_lab l.1 l.2
  have h₃ := sec_of_crosses S.range_le (hZ.mono S.range_eq.ge) h (fun _ hx => rho_le_two_mul hd hx) hl hx
  rw [piece, h₃]
  change S.pieceOfArc (if S.tan l.1 x < S.pos l.1 (S.lab l.1 l.2) then S.arcOf l.1 (S.lab l.1 l.2)
    else S.arcOf l.1 (S.lab l.1 l.2 + 1)) = _
  split_ifs
  · rw [pieceOfArc_arcOf hi.le, pieceOf, pieceBefore]
    simp only [h₁]
    split_ifs <;> first | rfl | omega
  · rw [pieceOfArc_arcOf (Nat.succ_le_of_lt hi), pieceOf, pieceAfter]
    simp only [h₂, Nat.add_sub_cancel]
    split_ifs <;> first | rfl | contradiction | omega

/-- **Fact 1.** The supports of the fields are at distance at least `D / 4` from all sites outside the curve
`c`. -/
theorem dist_fld_of_notMem_cbox {a : S.Arc} (hq : q ∈ S.fld σ a) (hp : p ∉ S.cbox) :
    S.D ≤ 4 * Site.dist q p := by
  have h := S.lengths
  have h₃ : ¬ 2 * S.rho p < 2 * S.r + S.D := fun h => hp (mem_cbox_of_rho_lt h)
  have h₄ : S.rho q ≤ S.r + 30 * S.hmax := (rho_of_mem_fld hq).2
  have := S.le_dist_of_rho (p := q) (q := p) (n := S.D / 2 - 30 * S.hmax) (by omega)
  omega

/-- **Fact 3 for terms.** Every site `x` of a term of the opened disk that crosses the line of `μ` satisfies
`elev x ≤ 2 dist (x, y)` for all sites `y` of fields, and some field comes within `elev x + 2 w + 1`. -/
theorem elev_bounds_disk (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) (hμ : S.Crosses μ Z)
    (hx : x ∈ Z) : (∀ a, ∀ y ∈ S.fld σ a, S.elev σ μ x ≤ 2 * Site.dist x y) ∧
      ∃ a, ∃ y ∈ S.fld σ a, (Site.dist x y : ℤ) ≤ S.elev σ μ x + 2 * S.w + 1 :=
  elev_bounds_of_crosses S.range_le (hZ.mono S.range_eq.ge) h (fun _ hx => rho_le_two_mul hd hx) hμ hx

/-- **Fact 4.** Terms of the opened disk change the level by at most one. -/
theorem wall_le_disk (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk) (hp : p ∈ Z) (hq : q ∈ Z) :
    S.wall μ p ≤ S.wall μ q + 1 :=
  wall_le_add_one S.range_le (hZ.mono S.range_eq.ge) h (fun _ hx => rho_le_two_mul hd hx) hp hq

/-- **Fact 4, the terms of one wall.** Let the tangential distance from `S₀` to the line of `μ` be less than
`u - n - r₀`. A term of the opened disk that lies in the `n`-neighborhood of `S₀` and of the supports of the
fields, and that meets the levels `j` and `j + 1`, is contained in `wallBox σ μ j n`. By `card_wallBox_le`
this set has at most `2 (2 r₀ + 1) (2 n + r₀)` sites. -/
theorem subset_wallBox_disk {n : ℕ} (hZ : DiamLE Z ρ₀) (h : S.IsOuter σ Z) (hd : Z ⊆ S.disk)
    (hS₀ : ∀ z ∈ S₀, S.rho z ≤ 2 * S.r ∧ S.off μ z + n + ρ₀ < S.u)
    (hn : Z ⊆ thicken S₀ n ∪ thicken (univ.biUnion fun a => S.fld σ a) n)
    (hp : p ∈ Z) (hq : q ∈ Z) (h₁ : S.wall μ p = j) (h₂ : S.wall μ q = j + 1) : Z ⊆ S.wallBox σ μ j n := by
  have h₀ := S.lengths
  have hZ' : DiamLE Z S.r₀ := hZ.mono S.range_eq.ge
  have hr : ∀ x ∈ Z, S.rho x ≤ 2 * S.r := fun _ hx => rho_le_two_mul hd hx
  have h₃ := le_off_of_wall_ne S.range_le hZ' h hr hp hq h₁ h₂ hp
  rcases mem_union.mp (hn hp) with h₄ | h₄
  · -- the term is too far from the line
    obtain ⟨z, hz, h₅⟩ := mem_thicken.mp h₄
    obtain ⟨h₆, h₇⟩ := hS₀ z hz
    have h₈ := (supDist_le_dist p z).trans h₅
    have h₉ := hr p hp
    rw [S.toRingData.supDist_eq_face μ.1 (by omega)] at h₈
    rw [off] at h₃ h₇
    omega
  · obtain ⟨z, hz, h₅⟩ := mem_thicken.mp h₄
    obtain ⟨a, -, hz⟩ := mem_biUnion.mp hz
    exact subset_wallBox S.range_le hZ' h hr hp hq h₁ h₂ hp hz h₅

end Crossing

end DiskData

/-! ### Construction of the disks -/

/-- The lengths of a disk, without the positions. -/
structure DiskLengths {L ρ₀ : ℕ} (G : Scales L ρ₀) where
  r : ℕ
  N : ℕ
  g : ℕ
  w : ℕ
  hmax : ℕ
  u : ℕ
  s : ℕ
  D₁ : ℕ
  D : ℕ
  one_le_N : 1 ≤ N
  one_le_w : 1 ≤ w
  w_le : w ≤ hmax
  range_le : ρ₀ ≤ w
  /-- As in `RingData`, the total displacement `N g` of the candidates is large, and the spacing `g` can be
  small. -/
  scale_g : 10000 * (w + hmax + ρ₀ + s) ≤ N * g
  scale_u : 10000 * (N * g) ≤ u
  scale_cell : 100 * G.side 0 ≤ u
  scale_D₁ : 10000 * u ≤ D₁
  scale_D : 10000 * D₁ ≤ D
  scale_r : 10000 * D ≤ r
  scale_L : 100 * r ≤ L

namespace DiskLengths
variable {ρ₀ : ℕ} {G : Scales L ρ₀} (ℓ : DiskLengths G)

theorem scales : 1 ≤ ℓ.w ∧ ℓ.w ≤ ℓ.hmax ∧ 10000 * (ℓ.w + ℓ.hmax + ρ₀ + ℓ.s) ≤ ℓ.N * ℓ.g ∧ ℓ.g ≤ ℓ.N * ℓ.g ∧
    10000 * (ℓ.N * ℓ.g) ≤ ℓ.u ∧ 100 * G.side 0 ≤ ℓ.u ∧ 10000 * ℓ.u ≤ ℓ.D₁ ∧ 10000 * ℓ.D₁ ≤ ℓ.D ∧
    10000 * ℓ.D ≤ ℓ.r ∧ 100 * ℓ.r ≤ L :=
  ⟨ℓ.one_le_w, ℓ.w_le, ℓ.scale_g, Nat.le_mul_of_pos_left _ ℓ.one_le_N, ℓ.scale_u, ℓ.scale_cell, ℓ.scale_D₁,
    ℓ.scale_D, ℓ.scale_r, ℓ.scale_L⟩

theorem side_le (ℓ : DiskLengths G) : 4 * G.side 0 + 8 ≤ L := by have := ℓ.scales; omega

/-- The spacing of the marks before rounding. -/
def step : ℕ := 3 * ℓ.u / 2

/-- The number of marks on a face. -/
def K : ℕ := 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step + 1

/-- The position of a mark before rounding. -/
def ideal (k : ℕ) : ℤ := -((ℓ.r - 20 * ℓ.u : ℕ) : ℤ) + (k * ℓ.step : ℕ)

/-- **The positions of the marks** on a face whose tangential coordinate has the origin `a`: the next edges
after the ideal positions. -/
def posAt (a : ZMod L) (k : Fin ℓ.K) : ℤ := ℓ.ideal k + G.up (a + (ℓ.ideal k : ZMod L))

theorem step_bounds : ℓ.u + 2 * G.side 0 + 2 ≤ ℓ.step ∧ ℓ.step + 2 * G.side 0 + 2 ≤ 2 * ℓ.u := by
  have h := ℓ.scales
  rw [step]
  omega

theorem mul_step_le {k : ℕ} (hk : k < ℓ.K) : k * ℓ.step ≤ 2 * (ℓ.r - 20 * ℓ.u) := by
  rw [K] at hk
  exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hk)).trans (Nat.div_mul_le_self _ _)

/-- The index of the mark near a prescribed position. -/
def near (t : ℤ) : ℕ := (t + (ℓ.r - 20 * ℓ.u : ℕ)).toNat / ℓ.step

theorem near_spec {t : ℤ} (h : t.natAbs ≤ ℓ.r - 20 * ℓ.u) : ℓ.near t < ℓ.K ∧
    ℓ.ideal (ℓ.near t) ≤ t ∧ t < ℓ.ideal (ℓ.near t) + ℓ.step := by
  have h₁ := ℓ.step_bounds
  have h₂ : 0 < ℓ.step := by omega
  have h₃ := Nat.div_mul_le_self (t + (ℓ.r - 20 * ℓ.u : ℕ)).toNat ℓ.step
  have h₄ := Nat.lt_div_mul_add (a := (t + (ℓ.r - 20 * ℓ.u : ℕ)).toNat) h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [K, near]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · rw [ideal, near]
    omega
  · rw [ideal, near]
    omega

theorem target_le (j : Fin 6) : (lineTarget (ℓ.r / 10) ℓ.D₁ j).natAbs ≤ ℓ.r - 20 * ℓ.u := by
  have h := ℓ.scales
  have h₃ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases h₃ j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lineTarget, Matrix.cons_val] <;> omega

/-- **The labels of the designated lines.** They depend only on the lengths. -/
def labAt (j : Fin 6) : Fin ℓ.K := ⟨ℓ.near (lineTarget (ℓ.r / 10) ℓ.D₁ j), (ℓ.near_spec (ℓ.target_le j)).1⟩

variable [NeZero L]

theorem posAt_spec (a : ZMod L) (k : Fin ℓ.K) : G.IsEdge (a + (ℓ.posAt a k : ZMod L)) ∧
    ℓ.ideal k ≤ ℓ.posAt a k ∧ ℓ.posAt a k ≤ ℓ.ideal k + G.side 0 + 1 := by
  obtain ⟨h₁, h₂⟩ := Scales.isEdge_up ℓ.side_le (a + (ℓ.ideal k : ZMod L))
  refine ⟨?_, by rw [posAt]; omega, by rw [posAt]; omega⟩
  rw [posAt, Int.cast_add, Int.cast_natCast, ← add_assoc]
  exact h₁

theorem posAt_gap (a : ZMod L) {i j : Fin ℓ.K} (h : i < j) : ℓ.posAt a i + ℓ.u ≤ ℓ.posAt a j := by
  have h₁ := ℓ.step_bounds
  have h₂ := (ℓ.posAt_spec a i).2.2
  have h₃ := (ℓ.posAt_spec a j).2.1
  have h₄ : (i : ℕ) * ℓ.step + ℓ.step ≤ j * ℓ.step := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  rw [ideal] at h₂ h₃
  omega

theorem posAt_gap_le (a : ZMod L) {i j : Fin ℓ.K} (h : (j : ℕ) = i + 1) :
    ℓ.posAt a j ≤ ℓ.posAt a i + 2 * ℓ.u := by
  have h₁ := ℓ.step_bounds
  have h₂ := (ℓ.posAt_spec a i).2.1
  have h₃ := (ℓ.posAt_spec a j).2.2
  have h₄ : (j : ℕ) * ℓ.step = i * ℓ.step + ℓ.step := by rw [h, Nat.succ_mul]
  rw [ideal] at h₂ h₃
  omega

theorem natAbs_posAt_le (a : ZMod L) (k : Fin ℓ.K) : (ℓ.posAt a k).natAbs + 10 * ℓ.u ≤ ℓ.r := by
  have h := ℓ.scales
  have h₁ := ℓ.posAt_spec a k
  have h₂ := ℓ.mul_step_le k.isLt
  rw [ideal] at h₁
  omega

/-- **Fact 6.** The disk with a prescribed center, which is a corner of a cell. The positions on the faces `0`
and `2` depend only on the second coordinate of the center, and those on the faces `1` and `3` only on the
first one. The labels do not depend on the center. -/
def disk (c : Site L) (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2) : DiskData G where
  c := c
  r := ℓ.r
  K := ℓ.K
  N := ℓ.N
  g := ℓ.g
  w := ℓ.w
  hmax := ℓ.hmax
  u := ℓ.u
  r₀ := ρ₀
  s := ℓ.s
  pos f := ℓ.posAt (![c.2, c.1, c.2, c.1] f)
  one_le_K := Nat.succ_le_succ (Nat.zero_le _)
  one_le_N := ℓ.one_le_N
  one_le_w := ℓ.one_le_w
  w_le := ℓ.w_le
  scale_g := ℓ.scale_g
  scale_u := ℓ.scale_u
  scale_r := by have := ℓ.scales; omega
  scale_L := by have := ℓ.scales; omega
  pos_le f k := ℓ.natAbs_posAt_le _ k
  gap f i j h := ℓ.posAt_gap _ h
  gap_le f i j h := ℓ.posAt_gap_le _ h
  fst_le f i h := by
    have h₁ := ℓ.scales
    have h₂ := (ℓ.posAt_spec (![c.2, c.1, c.2, c.1] f) i).2.2
    rw [ideal, h] at h₂
    omega
  le_lst f i h := by
    have h₁ := ℓ.scales
    have h₂ := (ℓ.posAt_spec (![c.2, c.1, c.2, c.1] f) i).2.1
    have h₃ := ℓ.step_bounds
    have h₄ := Nat.lt_div_mul_add (a := 2 * (ℓ.r - 20 * ℓ.u)) (b := ℓ.step) (by omega)
    have h₅ : (i : ℕ) = 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step := Nat.succ.inj h
    rw [ideal, h₅] at h₂
    omega
  D₁ := ℓ.D₁
  D := ℓ.D
  cl := G.faceAt (ℓ.r + (ℓ.D + 1) / 2) c
  dl := G.faceAt (ℓ.r + ℓ.D) c
  lab _ := ℓ.labAt
  range_eq := rfl
  range_le := ℓ.range_le
  scale_cell := ℓ.scale_cell
  scale_D₁ := ℓ.scale_D₁
  scale_D := ℓ.scale_D
  scale_D_r := ℓ.scale_r
  cl_ge f := by have := (Scales.faceAt_spec ℓ.side_le (ℓ.r + (ℓ.D + 1) / 2) c f).2; omega
  cl_le f := by have := (Scales.faceAt_spec ℓ.side_le (ℓ.r + (ℓ.D + 1) / 2) c f).2; omega
  dl_ge f := (Scales.faceAt_spec ℓ.side_le (ℓ.r + ℓ.D) c f).2.1
  dl_le f := by have := (Scales.faceAt_spec ℓ.side_le (ℓ.r + ℓ.D) c f).2; omega
  lab_near f j := by
    have h₁ := ℓ.scales
    have h₂ := ℓ.near_spec (ℓ.target_le j)
    have h₃ := (ℓ.posAt_spec (![c.2, c.1, c.2, c.1] f) (ℓ.labAt j)).2
    have h₄ := ℓ.step_bounds
    change ℓ.ideal (ℓ.near (lineTarget (ℓ.r / 10) ℓ.D₁ j)) ≤ _ ∧ _ ≤
      ℓ.ideal (ℓ.near (lineTarget (ℓ.r / 10) ℓ.D₁ j)) + _ + 1 at h₃
    omega
  edge_center := ⟨h₁, h₂⟩
  edge_pos f k := (ℓ.posAt_spec _ k).1
  edge_cl f := (Scales.faceAt_spec ℓ.side_le _ c f).1
  edge_dl f := (Scales.faceAt_spec ℓ.side_le _ c f).1

end DiskLengths

namespace DiskLengths

/-! ### The positions on the faces -/

variable {ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (ℓ : DiskLengths G) {c c' : Site L} (h₁ : G.IsEdge c.1)
  (h₂ : G.IsEdge c.2)

/-- The marks on the right face. -/
theorem disk_pos_right : (ℓ.disk c h₁ h₂).pos 0 = ℓ.posAt c.2 := rfl

/-- The marks on the top face. -/
theorem disk_pos_top : (ℓ.disk c h₁ h₂).pos 1 = ℓ.posAt c.1 := rfl

/-- The marks on the left face are at the same positions as those on the right face. -/
theorem disk_pos_left : (ℓ.disk c h₁ h₂).pos 2 = ℓ.posAt c.2 := rfl

/-- The marks on the bottom face are at the same positions as those on the top face. -/
theorem disk_pos_bottom : (ℓ.disk c h₁ h₂).pos 3 = ℓ.posAt c.1 := rfl

/-- The labels do not depend on the center or on the face. -/
theorem disk_lab (f : Fin 4) : (ℓ.disk c h₁ h₂).lab f = ℓ.labAt := rfl

end DiskLengths

end GibbsDepth
