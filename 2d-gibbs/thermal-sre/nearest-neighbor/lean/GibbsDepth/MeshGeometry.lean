import GibbsDepth.DiskGeometry
import GibbsDepth.AssemblyAux

/-!
# The geometry of the mesh

The squares of the mesh are the tiles of one level `im` of the tile hierarchy. The junctions, the edges and
the squares are labelled as in `AssemblyAux.lean`: the junction `v` is the common corner of the four squares
`around v`, and an edge `e` joins the junctions `e.1` and `tip e` and touches the squares `side1 e` and
`side2 e`. At every junction there is a disk `MeshData.dsk v` with the same lengths, see `DiskLengths.disk`.

**Columns.** `MeshData.col a` is the column of a coordinate, `start i` is the first point of a column, and
`sq p` is the square of a site. Horizontal and vertical edges are treated together with the coordinates `lon`
along the edge and `tra` across the edge. `lg e p`, `lg' e p` are the displacements along the edge from its
two ends, and `tr e p` is the displacement across the edge.

**Corridors.** `linePos e j` is the position of the designated line `j` of the edge. It is the same for the
two disks at the edge. The lines `1` and `4` are the cut lines. A site is removed if some disk contains it but
the opened disk does not use it. `corr e` is the set of the sites between the two cut lines that are not
removed, and `band e` is the set of those within `2 D₁` of a cut line.

In the order of the specification:

7. `dist_le_of_sq`: the distance of two sites in terms of their squares, in the form that the assembly uses.
   `dist_disk_disk`, `sq_mem_around`, `disk_diamLE`: the disks. `sq_of_mem_corr`, `corr_diamLE`,
   `dist_corr_corr`, `dist_corr_disk`: the corridors with their bands.
8. `square_or_corridor`: a term without removed sites lies in one square or in one corridor. No condition on
   cut lines or on boundaries of disks is needed for this. `corridor_or_square_of_not_crosses`: if the terms
   that cross cut lines are deleted, every other such term lies in one corridor, or it meets no corridor and
   lies in one square. `subset_band_of_crosses`: the terms that cross designated lines lie in the bands.
   `disk_or_corridor_or_square`: all terms. `fld_corridor_or_square`, `corridor_or_square_of_piece`: the same
   for the fields and for the pieces of the opened disks.
9. `coords_fst`, `coords_tip`, `pos_fst`, `pos_tip`: common coordinates and positions of the two faces at an
   edge. `crossesLine_iff_fst`, `crossesLine_iff_tip`: in the disks, `CrossesLine e j` agrees with
   `RingData.Crosses` for the designated line `j` of the face at the edge. `mem_corr_iff_piece_fst`,
   `mem_corr_iff_piece_tip`: the corridor consists of the three middle pieces of this face. `dist_fld_fld`:
   fields of different disks.
10. `le_card_midCorr`, `dist_midCorr_disk`: many sites of a corridor are far from all disks.

`sq_eq_of_idx_eq` and `linePos_le_congr` say that the mesh and the lines along the edges do not cut cells.
-/

noncomputable section
open Finset

namespace GibbsDepth
variable {L ρ₀ : ℕ}

/-! ### The columns of the mesh -/

/-- **The mesh.** The squares are the tiles of level `im`. The lengths of the disks are small compared with
the side `G.side im` of a square. -/
structure MeshData {L ρ₀ : ℕ} (G : Scales L ρ₀) extends DiskLengths G where
  im : ℕ
  im_lt : im + 1 ≤ G.p
  scale_m : 1000 * r ≤ G.side im

namespace MeshData
open RingGeometry Assembly

section Columns
variable {G : Scales L ρ₀} (A : MeshData G)

/-- The number of columns and of rows. -/
def n : ℕ := G.num A.im

/-- The side of a square, up to rounding. -/
def m : ℕ := G.side A.im

theorem n_pos : 1 ≤ A.n := G.num_pos A.im

instance : NeZero A.n := ⟨Nat.one_le_iff_ne_zero.mp A.n_pos⟩

/-- The column of a coordinate. -/
def col (a : ZMod L) : ZMod A.n := ((arcIdx A.n a : ℕ) : ZMod A.n)

/-- The first point of a column. -/
def start (i : ZMod A.n) : ZMod L := ((arcStart L A.n i.val : ℕ) : ZMod L)

/-- The number of points of a column, which is `m` or `m + 1`. -/
def len (i : ZMod A.n) : ℕ := arcLen L A.n i.val

/-- The square that contains a site. -/
def sq (p : Site L) : Vtx A.n := (A.col p.1, A.col p.2)

/-- The site of a junction, the common corner of the four squares around it. -/
def center (v : Vtx A.n) : Site L := (A.start v.1, A.start v.2)

theorem sizes : 10000 ≤ A.n ∧ 1000 * A.r ≤ A.m ∧ A.m * A.n ≤ L ∧ 100 * A.m ≤ L ∧ 1000 ≤ A.m := by
  have h₁ : 10000 ≤ A.n := G.hM.trans (G.le_num A.im_lt)
  have h₂ : A.m * A.n ≤ L := Nat.div_mul_le_self _ _
  have h₃ : A.m * 100 ≤ A.m * A.n := Nat.mul_le_mul_left _ (by omega)
  have h₄ := A.toDiskLengths.scales
  have h₅ : 1000 * A.r ≤ A.m := A.scale_m
  exact ⟨h₁, h₅, h₂, by omega, by omega⟩

variable {A} {a a' : ZMod L} {i k : ZMod A.n}

theorem len_bounds (i : ZMod A.n) : A.m ≤ A.len i ∧ A.len i ≤ A.m + 1 :=
  ⟨le_arcLen L A.n i.val, arcLen_le A.n_pos L i.val⟩

theorem eq_start_add (a : ZMod L) (i : ZMod A.n) :
    a = A.start i + ((a - A.start i).valMinAbs : ZMod L) := by
  rw [ZMod.coe_valMinAbs]; ring

/-- The next column starts at the end of a column. -/
theorem start_add_one (i : ZMod A.n) : A.start (i + 1) = A.start i + (A.len i : ZMod L) := by
  have h₁ := A.sizes.1
  have h₂ : arcStart L A.n i.val + arcLen L A.n i.val = arcStart L A.n (i.val + 1) :=
    arcStart_add_arcLen L A.n i.val
  have hi := ZMod.val_lt i
  rw [start, start, len, ← Nat.cast_add, h₂]
  by_cases h : i.val + 1 < A.n
  · haveI : Fact (1 < A.n) := ⟨by omega⟩
    rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]
  · have h₃ : i.val + 1 = A.n := by omega
    have h₄ : i + 1 = 0 := by
      have : ((i.val + 1 : ℕ) : ZMod A.n) = 0 := by rw [h₃, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    rw [h₃, h₄, ZMod.val_zero, arcStart_zero, arcStart_self A.n_pos, Nat.cast_zero, ZMod.natCast_self]

variable [NeZero L]

theorem col_eq_iff : A.col a = i ↔ ∃ t < A.len i, A.start i + (t : ZMod L) = a := by
  have h₁ : A.col a = i ↔ arcIdx A.n a = i.val := by
    constructor
    · rintro rfl
      rw [col, ZMod.val_natCast_of_lt (arcIdx_lt A.n_pos a)]
    · intro h
      rw [col, h, ZMod.natCast_zmod_val]
  rw [h₁]
  exact arcIdx_eq_iff_exists A.n_pos (ZMod.val_lt i)

/-- The displacement from the start of a column. -/
theorem disp_eq {t : ℤ} (h : a = A.start i + (t : ZMod L)) (ht : 2 * t.natAbs < L) :
    (a - A.start i).valMinAbs = t := by
  rw [h]; exact valMinAbs_add_sub ht

/-- The points of a column in the coordinate from its start. -/
theorem disp_of_col (h : A.col a = i) :
    0 ≤ (a - A.start i).valMinAbs ∧ (a - A.start i).valMinAbs < A.len i := by
  obtain ⟨t, ht, h₁⟩ := col_eq_iff.mp h
  have h₂ := A.sizes
  have h₃ := len_bounds i
  have h₄ : (a - A.start i).valMinAbs = t :=
    disp_eq (by rw [← h₁, Int.cast_natCast]) (by omega)
  omega

/-- The points of a column in the coordinate from its end. -/
theorem disp_of_col' (h : A.col a = i) :
    (a - A.start (i + 1)).valMinAbs = (a - A.start i).valMinAbs - A.len i := by
  have h₁ := disp_of_col h
  have h₂ := A.sizes
  have h₃ := len_bounds i
  refine disp_eq ?_ (by omega)
  rw [start_add_one, Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast]
  ring

theorem col_of_nonneg (h₁ : 0 ≤ (a - A.start i).valMinAbs) (h₂ : (a - A.start i).valMinAbs < A.m) :
    A.col a = i := by
  have h₃ := len_bounds i
  refine col_eq_iff.mpr ⟨(a - A.start i).valMinAbs.toNat, by omega, ?_⟩
  have h₄ : ((((a - A.start i).valMinAbs.toNat : ℕ) : ℤ) : ZMod L) = a - A.start i := by
    rw [Int.toNat_of_nonneg h₁, ZMod.coe_valMinAbs]
  rw [Int.cast_natCast] at h₄
  rw [h₄]; ring

theorem col_of_neg (h₁ : (a - A.start i).valMinAbs < 0) (h₂ : -(A.m : ℤ) ≤ (a - A.start i).valMinAbs) :
    A.col a = i - 1 := by
  have h₃ := len_bounds (i - 1)
  have h₄ := start_add_one (i - 1)
  rw [sub_add_cancel] at h₄
  refine col_eq_iff.mpr ⟨(A.len (i - 1) + (a - A.start i).valMinAbs).toNat, by omega, ?_⟩
  have h₅ : ((((A.len (i - 1) + (a - A.start i).valMinAbs).toNat : ℕ) : ℤ) : ZMod L) =
      A.len (i - 1) + (a - A.start i) := by
    rw [Int.toNat_of_nonneg (by omega), Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
  rw [Int.cast_natCast] at h₅
  rw [h₅, h₄]; ring

/-- A point near the start of a column lies in this column or in the one before it. -/
theorem col_of_cyc_lt (h : cyc (a - A.start i) < A.m) : A.col a = i ∨ A.col a = i - 1 := by
  rw [cyc] at h
  rcases le_or_gt 0 (a - A.start i).valMinAbs with h₁ | h₁
  · exact .inl (col_of_nonneg h₁ (by omega))
  · exact .inr (col_of_neg h₁ (by omega))

/-- The points of a column are far from the starts of the other columns. -/
theorem le_cyc_start (h : A.col a = i) (h₁ : k ≠ i) (h₂ : k ≠ i + 1) : A.m ≤ cyc (a - A.start k) := by
  by_contra hcon
  rcases col_of_cyc_lt (not_le.mp hcon) with h₃ | h₃
  · exact h₁ (h₃.symm.trans h)
  · exact h₂ (by rw [← h, h₃, sub_add_cancel])

theorem col_start (i : ZMod A.n) : A.col (A.start i) = i := by
  have h := A.sizes
  exact col_of_nonneg (by simp) (by rw [sub_self, ZMod.valMinAbs_zero]; omega)

/-- Different columns start at distance at least `m`. -/
theorem le_cyc_start_start (h : i ≠ k) : A.m ≤ cyc (A.start i - A.start k) := by
  by_cases h₁ : k = i + 1
  · -- the distance is the length of the column
    have h₂ := disp_of_col' (col_start i)
    have h₃ := len_bounds i
    rw [sub_self, ZMod.valMinAbs_zero] at h₂
    rw [h₁, cyc, h₂]
    omega
  · exact le_cyc_start (col_start i) h.symm h₁

/-- **The columns run along boundaries of cells.** -/
theorem isEdge_start (A : MeshData G) (i : ZMod A.n) : G.IsEdge (A.start i) := fun h => by
  have h₁ := A.sizes
  have h₂ : arcIdx A.n (A.start i - 1) = arcIdx A.n (A.start i) := G.arc_eq_of_le (Nat.zero_le A.im) h
  have h₃ : A.col (A.start i - 1) = A.col (A.start i) := by rw [col, col, h₂]
  have h₄ : (A.start i - 1 - A.start i).valMinAbs = -1 :=
    disp_eq (by push_cast; ring) (by omega)
  have h₅ : A.col (A.start i - 1) = i - 1 := col_of_neg (by omega) (by omega)
  haveI : Fact (1 < A.n) := ⟨by omega⟩
  rw [h₅, col_start] at h₃
  exact one_ne_zero (sub_eq_self.mp h₃)

/-- If a point is at distance at least `δ` from all starts of columns, the points at distance less than `δ`
lie in the same column. -/
theorem col_eq_of_cyc_lt {δ : ℕ} (h : ∀ k, δ ≤ cyc (a - A.start k)) (h' : cyc (a - a') < δ) :
    A.col a' = A.col a := by
  have h₁ := disp_of_col (A := A) (a := a) rfl
  have h₂ := disp_of_col' (A := A) (a := a) rfl
  have h₃ := h (A.col a)
  have h₄ := h (A.col a + 1)
  have h₅ := A.sizes
  have h₆ := len_bounds (A.col a)
  rw [SeparatedSigns.cyc_sub_comm] at h'
  rw [cyc] at h₃ h₄ h'
  refine col_eq_iff.mpr ⟨((a - A.start (A.col a)).valMinAbs + (a' - a).valMinAbs).toNat, by omega, ?_⟩
  have h₇ : ((((a - A.start (A.col a)).valMinAbs + (a' - a).valMinAbs).toNat : ℕ) : ℤ) =
      (a - A.start (A.col a)).valMinAbs + (a' - a).valMinAbs := Int.toNat_of_nonneg (by omega)
  have h₈ := congrArg (Int.cast : ℤ → ZMod L) h₇
  rw [Int.cast_natCast, Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h₈
  rw [h₈]; ring

/-- **Distances and squares.** This is the hypothesis `hsq` of the assembly. -/
theorem dist_le_of_sq (x y : Site L) :
    Site.dist x y ≤ (supDist (A.sq x) (A.sq y) + 1) * (2 * (A.m + 1)) := by
  have h (a b : ZMod L) {j : ℕ} (hj : cyc (A.col a - A.col b) ≤ j) : cyc (a - b) ≤ (j + 1) * (A.m + 1) :=
    (cyc_lt_of_arcDist_le A.n_pos hj).le
  have h₁ := h x.1 y.1 (le_max_left (cyc (A.col x.1 - A.col y.1)) (cyc (A.col x.2 - A.col y.2)))
  have h₂ := h x.2 y.2 (le_max_right (cyc (A.col x.1 - A.col y.1)) (cyc (A.col x.2 - A.col y.2)))
  change _ ≤ (supDist (A.sq x) (A.sq y) + 1) * (A.m + 1) at h₁ h₂
  rw [Site.dist]
  calc _ ≤ (supDist (A.sq x) (A.sq y) + 1) * (A.m + 1) + (supDist (A.sq x) (A.sq y) + 1) * (A.m + 1) :=
        Nat.add_le_add h₁ h₂
    _ = _ := by ring

/-- Cells are not cut by the mesh. -/
theorem sq_eq_of_idx_eq {p q : Site L} (h : G.idx 0 p = G.idx 0 q) : A.sq p = A.sq q := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  have h₃ : arcIdx A.n p.1 = arcIdx A.n q.1 := G.arc_eq_of_le (Nat.zero_le A.im) h₁
  have h₄ : arcIdx A.n p.2 = arcIdx A.n q.2 := G.arc_eq_of_le (Nat.zero_le A.im) h₂
  rw [sq, sq, col, col, col, col, h₃, h₄]

end Columns

end MeshData

/-! ### Disks and corridors -/

namespace MeshData
open RingData DiskData RingGeometry Assembly

/-- The coordinate along an edge: the first one for `b = false`, the second one for `b = true`. -/
def lon {α : Type*} (b : Bool) (p : α × α) : α := if b then p.2 else p.1

/-- The coordinate across an edge. -/
def tra {α : Type*} (b : Bool) (p : α × α) : α := if b then p.1 else p.2

/-- The face of the disk at the first end of an edge that belongs to the edge: right or top. -/
def out (b : Bool) : Fin 4 := if b then 1 else 0

/-- The face of the disk at the second end of an edge that belongs to the edge: left or bottom. -/
def inn (b : Bool) : Fin 4 := if b then 3 else 2

section Defs
variable {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

/-- The disk at a junction. -/
def dsk (v : Vtx A.n) : DiskData G :=
  A.toDiskLengths.disk (A.center v) (A.isEdge_start v.1) (A.isEdge_start v.2)

/-- The sites of the disk at `v` that the opened disk does not use. -/
def unused (v : Vtx A.n) : Finset (Site L) := (A.dsk v).disk \ (A.dsk v).used

/-- The sites that are removed when all disks are opened. -/
def removed : Finset (Site L) := univ.biUnion A.unused

/-- The displacement along an edge, from its first end. -/
def lg (e : Edg A.n) (p : Site L) : ℤ := (lon e.2 p - A.start (lon e.2 e.1)).valMinAbs

/-- The displacement along an edge, from its second end. -/
def lg' (e : Edg A.n) (p : Site L) : ℤ := (lon e.2 p - A.start (lon e.2 e.1 + 1)).valMinAbs

/-- The displacement across an edge. -/
def tr (e : Edg A.n) (p : Site L) : ℤ := (tra e.2 p - A.start (tra e.2 e.1)).valMinAbs

/-- The positions of the six designated lines along an edge. The lines `1` and `4` are the cut lines. -/
def linePos (e : Edg A.n) (j : Fin 6) : ℤ := A.posAt (A.start (tra e.2 e.1)) (A.labAt j)

/-- **The corridor of an edge**: the sites between the two cut lines that are not removed. -/
def corr (e : Edg A.n) : Finset (Site L) :=
  {p | A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.linePos e 1 ≤ A.tr e p ∧ A.tr e p < A.linePos e 4) ∧
    p ∉ A.removed}

/-- **The bands of an edge**: the sites within `2 D₁` of one of the two cut lines that are not removed. -/
def band (e : Edg A.n) : Finset (Site L) :=
  {p | A.col (lon e.2 p) = lon e.2 e.1 ∧ ((A.tr e p - A.linePos e 1).natAbs ≤ 2 * A.D₁ ∨
    (A.tr e p - A.linePos e 4).natAbs ≤ 2 * A.D₁) ∧ p ∉ A.removed}

/-- `Z` has sites on both sides of the designated line `j` of the edge `e`, in the two squares at `e`. -/
def CrossesLine (e : Edg A.n) (j : Fin 6) (Z : Finset (Site L)) : Prop :=
  (∃ p ∈ Z, (A.sq p = side1 e ∨ A.sq p = side2 e) ∧ A.tr e p < A.linePos e j) ∧
    ∃ q ∈ Z, (A.sq q = side1 e ∨ A.sq q = side2 e) ∧ A.linePos e j ≤ A.tr e q

instance (e : Edg A.n) (j : Fin 6) : DecidablePred (A.CrossesLine e j) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Defs

section Basic
variable {G : Scales L ρ₀} {A : MeshData G} {e e' : Edg A.n} {v v' : Vtx A.n} {p q : Site L}
  {Z : Finset (Site L)} {j : Fin 6}

theorem supDist_eq (b : Bool) (p q : Site L) :
    supDist p q = max (cyc (lon b p - lon b q)) (cyc (tra b p - tra b q)) := by
  cases b
  · rfl
  · exact max_comm _ _

theorem dist_eq (b : Bool) (p q : Site L) :
    Site.dist p q = cyc (lon b p - lon b q) + cyc (tra b p - tra b q) := by
  cases b
  · rfl
  · exact Nat.add_comm _ _

theorem lon_tip (e : Edg A.n) : lon e.2 (tip e) = lon e.2 e.1 + 1 := by
  obtain ⟨v, b⟩ := e
  cases b <;> simp [lon, tip]

theorem tra_tip (e : Edg A.n) : tra e.2 (tip e) = tra e.2 e.1 := by
  obtain ⟨v, b⟩ := e
  cases b <;> simp [tra, tip]

/-- The square of a site in terms of the coordinates of an edge. -/
theorem sq_eq_side1_iff : A.sq p = side1 e ↔
    A.col (lon e.2 p) = lon e.2 e.1 ∧ A.col (tra e.2 p) = tra e.2 e.1 := by
  obtain ⟨⟨i, k⟩, b⟩ := e
  cases b
  · exact Prod.ext_iff
  · exact Prod.ext_iff.trans and_comm

theorem sq_eq_side2_iff : A.sq p = side2 e ↔
    A.col (lon e.2 p) = lon e.2 e.1 ∧ A.col (tra e.2 p) = tra e.2 e.1 - 1 := by
  obtain ⟨⟨i, k⟩, b⟩ := e
  cases b
  · simp [side2, sq, Prod.ext_iff, lon, tra]
  · simp [side2, sq, Prod.ext_iff, lon, tra, and_comm]

variable [NeZero L]

/-- The distance from the center of a disk, in the coordinates of an edge direction. -/
theorem rho_dsk (b : Bool) (v : Vtx A.n) (p : Site L) : (A.dsk v).rho p =
    max (cyc (lon b p - A.start (lon b v))) (cyc (tra b p - A.start (tra b v))) :=
  supDist_eq b p (A.center v) |>.trans (by cases b <;> rfl)

/-- The distance from the center of the first disk. -/
theorem rho_fst (e : Edg A.n) (p : Site L) : (A.dsk e.1).rho p = max (A.lg e p).natAbs (A.tr e p).natAbs := by
  obtain ⟨v, b⟩ := e
  cases b
  · rfl
  · exact max_comm _ _

/-- The distance from the center of the second disk. -/
theorem rho_tip (e : Edg A.n) (p : Site L) :
    (A.dsk (tip e)).rho p = max (A.lg' e p).natAbs (A.tr e p).natAbs := by
  have h₁ := lon_tip e
  have h₂ := tra_tip e
  obtain ⟨v, b⟩ := e
  rw [lg', tr, ← h₁, ← h₂]
  cases b
  · rfl
  · exact max_comm _ _

/-! #### Fact 9: common coordinates of the two disks at an edge -/

/-- **Fact 9.** The coordinates of the face of the first disk that belongs to the edge. -/
theorem coords_fst (e : Edg A.n) (p : Site L) :
    (A.dsk e.1).nrm (out e.2) p = A.lg e p ∧ (A.dsk e.1).tan (out e.2) p = A.tr e p := by
  obtain ⟨v, b⟩ := e
  cases b <;> exact ⟨rfl, rfl⟩

/-- **Fact 9.** The coordinates of the face of the second disk that belongs to the edge. -/
theorem coords_tip (e : Edg A.n) (p : Site L) :
    (A.dsk (tip e)).nrm (inn e.2) p = -A.lg' e p ∧ (A.dsk (tip e)).tan (inn e.2) p = A.tr e p := by
  have h₁ := lon_tip e
  have h₂ := tra_tip e
  obtain ⟨v, b⟩ := e
  rw [lg', tr, ← h₁, ← h₂]
  cases b <;> exact ⟨rfl, rfl⟩

/-- **Fact 9.** All marks of the two faces at an edge have the same positions. -/
theorem pos_fst (e : Edg A.n) : (A.dsk e.1).pos (out e.2) = A.posAt (A.start (tra e.2 e.1)) := by
  obtain ⟨v, b⟩ := e
  cases b <;> rfl

theorem pos_tip (e : Edg A.n) : (A.dsk (tip e)).pos (inn e.2) = A.posAt (A.start (tra e.2 e.1)) := by
  have h₂ := tra_tip e
  obtain ⟨v, b⟩ := e
  rw [← h₂]
  cases b <;> rfl

/-- The designated lines of the two disks at an edge are the lines `linePos`. -/
theorem pos_line_fst (e : Edg A.n) (j : Fin 6) :
    (A.dsk e.1).pos (out e.2) ((A.dsk e.1).lab (out e.2) j) = A.linePos e j := by
  rw [pos_fst]; rfl

theorem pos_line_tip (e : Edg A.n) (j : Fin 6) :
    (A.dsk (tip e)).pos (inn e.2) ((A.dsk (tip e)).lab (inn e.2) j) = A.linePos e j := by
  rw [pos_tip]; rfl

/-! #### Positions of the lines, removed sites -/

theorem natAbs_linePos_le (e : Edg A.n) (j : Fin 6) : (A.linePos e j).natAbs ≤ A.r / 10 + A.D₁ + 4 * A.u := by
  rw [← pos_line_fst]
  exact (A.dsk e.1).natAbs_pos_lab_le (out e.2) j

/-- The designated lines of an edge are at distance at least `D₁ - 8 u`. -/
theorem linePos_add_le (e : Edg A.n) {i j : Fin 6} (h : i < j) :
    A.linePos e i + A.D₁ ≤ A.linePos e j + 8 * A.u := by
  rw [← pos_line_fst, ← pos_line_fst]
  exact (A.dsk e.1).lab_add_le (out e.2) h

/-- The cut lines are near `± r / 10`. -/
theorem linePos_near (e : Edg A.n) (j : Fin 6) :
    (A.linePos e j - lineTarget (A.r / 10) A.D₁ j).natAbs ≤ 4 * A.u := by
  rw [← pos_line_fst]
  exact (A.dsk e.1).lab_near (out e.2) j

theorem mem_unused : p ∈ A.unused v ↔ (A.dsk v).rho p + 5 * (A.N * A.g) < A.r := by
  rw [unused, mem_sdiff, used, mem_filter]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact not_le.mp fun h => h₂ ⟨h₁, h⟩
  · intro h
    exact ⟨mem_disk_of_rho_lt (lt_of_le_of_lt (Nat.le_add_right _ _) (h.trans_le (Nat.le_add_right _ _))),
      fun h' => absurd h (not_lt.mpr h'.2)⟩

theorem mem_removed : p ∈ A.removed ↔ ∃ v, (A.dsk v).rho p + 5 * (A.N * A.g) < A.r := by
  simp only [removed, mem_biUnion, mem_univ, true_and, mem_unused]

theorem mem_corr : p ∈ A.corr e ↔ A.col (lon e.2 p) = lon e.2 e.1 ∧
    (A.linePos e 1 ≤ A.tr e p ∧ A.tr e p < A.linePos e 4) ∧ p ∉ A.removed := mem_filter_univ p

theorem mem_band : p ∈ A.band e ↔ A.col (lon e.2 p) = lon e.2 e.1 ∧
    ((A.tr e p - A.linePos e 1).natAbs ≤ 2 * A.D₁ ∨ (A.tr e p - A.linePos e 4).natAbs ≤ 2 * A.D₁) ∧
      p ∉ A.removed := mem_filter_univ p

/-- The corridor and the bands of an edge have a small width. -/
theorem tr_le_of_mem (h : p ∈ A.corr e ∪ A.band e) : A.col (lon e.2 p) = lon e.2 e.1 ∧
    8 * (A.tr e p).natAbs ≤ A.r ∧ p ∉ A.removed := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := natAbs_linePos_le e 1
  have h₂ := natAbs_linePos_le e 4
  rcases mem_union.mp h with h | h
  · obtain ⟨h₃, h₄, h₅⟩ := mem_corr.mp h
    exact ⟨h₃, by omega, h₅⟩
  · obtain ⟨h₃, h₄, h₅⟩ := mem_band.mp h
    exact ⟨h₃, by omega, h₅⟩

/-- A site near the axis of an edge that is not removed is far from both ends. -/
theorem lg_of_notMem (h : A.col (lon e.2 p) = lon e.2 e.1) (ht : 4 * (A.tr e p).natAbs ≤ A.r)
    (hp : p ∉ A.removed) : A.r ≤ A.lg e p + 5 * (A.N * A.g : ℕ) ∧ A.r ≤ -A.lg' e p + 5 * (A.N * A.g : ℕ) := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := disp_of_col h
  have h₂ := disp_of_col' h
  have h₃ := rho_fst e p
  have h₄ := rho_tip e p
  have h₅ : ¬ (A.dsk e.1).rho p + 5 * (A.N * A.g) < A.r := fun h => hp (mem_removed.mpr ⟨_, h⟩)
  have h₆ : ¬ (A.dsk (tip e)).rho p + 5 * (A.N * A.g) < A.r := fun h => hp (mem_removed.mpr ⟨_, h⟩)
  change 0 ≤ A.lg e p ∧ A.lg e p < _ at h₁
  change A.lg' e p = A.lg e p - _ at h₂
  omega

/-- Such a site is far from the starts of all columns. -/
theorem le_cyc_lon (h : A.col (lon e.2 p) = lon e.2 e.1) (ht : 4 * (A.tr e p).natAbs ≤ A.r)
    (hp : p ∉ A.removed) (k : ZMod A.n) : A.r ≤ cyc (lon e.2 p - A.start k) + 5 * (A.N * A.g) := by
  have h₁ := lg_of_notMem h ht hp
  have h₂ := A.sizes
  by_cases h₃ : k = lon e.2 e.1
  · have : cyc (lon e.2 p - A.start k) = (A.lg e p).natAbs := by rw [h₃]; rfl
    omega
  by_cases h₄ : k = lon e.2 e.1 + 1
  · have : cyc (lon e.2 p - A.start k) = (A.lg' e p).natAbs := by rw [h₄]; rfl
    omega
  · have := le_cyc_start h h₃ h₄
    omega

end Basic

/-! ### Fact 7: squares, disks and corridors -/

section Separation
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e e' : Edg A.n} {v v' : Vtx A.n} {p q x : Site L}
  {Z : Finset (Site L)} {j : Fin 6}

/-- The sites of a disk are close to its center. -/
theorem rho_le_of_mem (h : p ∈ (A.dsk v).disk) : (A.dsk v).rho p ≤ 2 * A.r := by
  have h₀ := A.toDiskLengths.scales
  have h₁ : (A.dsk v).rho p ≤ A.r + A.D + 2 * G.side 0 + 2 := rho_le_of_mem_disk h
  omega

/-- **Fact 7.** A disk lies in the four squares around its junction. -/
theorem sq_mem_around (h : p ∈ (A.dsk v).disk) : A.sq p ∈ around v := by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem h
  rw [rho_dsk false, max_le_iff] at h₁
  have hr : 2 * A.r < A.m := by omega
  have h₂ : A.col p.1 = v.1 ∨ A.col p.1 = v.1 - 1 := col_of_cyc_lt (lt_of_le_of_lt h₁.1 hr)
  have h₃ : A.col p.2 = v.2 ∨ A.col p.2 = v.2 - 1 := col_of_cyc_lt (lt_of_le_of_lt h₁.2 hr)
  rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> simp [around, sq, Prod.ext_iff, h₂, h₃]

/-- **Fact 7.** The diameter of a disk. -/
theorem disk_diamLE (A : MeshData G) (v : Vtx A.n) : DiamLE (A.dsk v).disk A.m := fun p hp q hq => by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem hp
  have h₂ := rho_le_of_mem hq
  have h₃ := (A.dsk v).toRingData.rho_le_add p q
  have h₄ := dist_le_two_mul_supDist p q
  have h₅ := SeparatedSigns.supDist_triangle p (A.dsk v).c q
  rw [SeparatedSigns.supDist_comm (A.dsk v).c q] at h₅
  rw [rho] at h₁ h₂
  omega

/-- A lower bound for the distance from different starts of columns. -/
theorem le_cyc_of_start_ne {a a' : ZMod L} {i k : ZMod A.n} (h : i ≠ k) :
    A.m ≤ cyc (a - A.start i) + cyc (a - a') + cyc (a' - A.start k) := by
  have h₁ := le_cyc_start_start h
  have h₂ := cyc_sub_le (A.start i) a (A.start k)
  have h₃ := cyc_sub_le a a' (A.start k)
  rw [cyc_sub_comm (A.start i) a] at h₂
  omega

/-- **Fact 7.** Different disks are at distance at least `m / 2`. -/
theorem dist_disk_disk (h : v ≠ v') (hp : p ∈ (A.dsk v).disk) (hq : q ∈ (A.dsk v').disk) :
    A.m ≤ 2 * Site.dist p q := by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem hp
  have h₂ := rho_le_of_mem hq
  rw [rho_dsk false, max_le_iff] at h₁ h₂
  have h₃ := dist_eq false p q
  by_cases h₄ : lon false v = lon false v'
  · have h₅ : tra false v ≠ tra false v' := fun h₅ => h (Prod.ext h₄ h₅)
    have := le_cyc_of_start_ne (A := A) (a := tra false p) (a' := tra false q) h₅
    omega
  · have := le_cyc_of_start_ne (A := A) (a := lon false p) (a' := lon false q) h₄
    omega

/-- The sites that an opened disk uses are not removed. -/
theorem notMem_removed_of_mem_used (h : p ∈ (A.dsk v).used) : p ∉ A.removed := fun hp => by
  have h₀ := A.sizes
  obtain ⟨h₁, h₂⟩ := mem_filter.mp h
  obtain ⟨v', h₃⟩ := mem_removed.mp hp
  have h₄ : A.r ≤ (A.dsk v).rho p + 5 * (A.N * A.g) := h₂
  by_cases h₅ : v = v'
  · rw [h₅] at h₄; omega
  · have h₆ : p ∈ (A.dsk v').disk := (mem_sdiff.mp (mem_unused.mpr h₃)).1
    have h₇ := dist_disk_disk h₅ h₁ h₆
    rw [Site.dist_self] at h₇
    omega

/-- **Fact 7.** The corridor and the bands of an edge lie in the two squares at the edge. -/
theorem sq_of_mem_corr (h : p ∈ A.corr e ∪ A.band e) : A.sq p = side1 e ∨ A.sq p = side2 e := by
  have h₀ := A.sizes
  obtain ⟨h₁, h₂, -⟩ := tr_le_of_mem h
  have h₃ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  rcases col_of_cyc_lt (A := A) (a := tra e.2 p) (i := tra e.2 e.1) (by omega) with h₄ | h₄
  · exact .inl (sq_eq_side1_iff.mpr ⟨h₁, h₄⟩)
  · exact .inr (sq_eq_side2_iff.mpr ⟨h₁, h₄⟩)

/-- **Fact 7.** The diameter of a corridor with its bands. -/
theorem corr_diamLE (A : MeshData G) (e : Edg A.n) :
    DiamLE (A.corr e ∪ A.band e) (2 * A.m) := fun p hp q hq => by
  have h₀ := A.sizes
  obtain ⟨h₁, h₂, -⟩ := tr_le_of_mem hp
  obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem hq
  have h₅ := disp_of_col h₁
  have h₆ := disp_of_col h₃
  have h₇ := len_bounds (A := A) (lon e.2 e.1)
  have h₈ := cyc_sub_le_displ (lon e.2 p) (lon e.2 q) (A.start (lon e.2 e.1))
  have h₉ : cyc (tra e.2 p - tra e.2 q) ≤ (A.tr e p - A.tr e q).natAbs := cyc_sub_le_displ _ _ _
  rw [dist_eq e.2]
  omega

/-- **Fact 7.** The corridors and bands of different edges are at distance at least `r / 2`. -/
theorem dist_corr_corr (h : e ≠ e') (hp : p ∈ A.corr e ∪ A.band e) (hq : q ∈ A.corr e' ∪ A.band e') :
    A.r ≤ 2 * Site.dist p q := by
  have h₀ := A.sizes
  have h₀' := A.toDiskLengths.scales
  obtain ⟨h₁, h₂, h₃⟩ := tr_le_of_mem hp
  obtain ⟨h₄, h₅, h₆⟩ := tr_le_of_mem hq
  have h₇ := le_cyc_lon h₁ (by omega) h₃
  have h₈ := dist_eq e.2 p q
  obtain ⟨v, b⟩ := e
  obtain ⟨v', b'⟩ := e'
  dsimp only at *
  have t₁ : cyc (tra b p - A.start (tra b v)) = (A.tr (v, b) p).natAbs := rfl
  have t₂ : cyc (tra b' q - A.start (tra b' v')) = (A.tr (v', b') q).natAbs := rfl
  by_cases hb : b = b'
  · subst hb
    by_cases ht : tra b v = tra b v'
    · -- the same row, different columns
      have hl : lon b v ≠ lon b v' := fun hl => h (by
        cases b
        · rw [show v = v' from Prod.ext hl ht]
        · rw [show v = v' from Prod.ext ht hl])
      have h₉ : ¬ cyc (lon b p - lon b q) < A.r - 5 * (A.N * A.g) := fun h₉ => by
        have := col_eq_of_cyc_lt (A := A) (δ := A.r - 5 * (A.N * A.g)) (fun k => by have := h₇ k; omega) h₉
        exact hl (h₁.symm.trans (this.symm.trans h₄))
      omega
    · have := le_cyc_of_start_ne (A := A) (a := tra b p) (a' := tra b q) ht
      omega
  · -- different directions
    have hc : tra b' = (lon b : Site L → ZMod L) := by
      cases b <;> cases b' <;> first | exact absurd rfl hb | rfl
    have h₉ := h₇ (tra b' v')
    have h₁₀ := cyc_sub_le (lon b p) (lon b q) (A.start (tra b' v'))
    rw [hc] at t₂
    omega

/-- **Fact 7.** The corridor and the bands of an edge are at distance at least `m / 2` from all disks except
the two disks at its ends. -/
theorem dist_corr_disk (h₁ : v ≠ e.1) (h₂ : v ≠ tip e) (hp : p ∈ A.corr e ∪ A.band e)
    (hq : q ∈ (A.dsk v).disk) : A.m ≤ 2 * Site.dist p q := by
  have h₀ := A.sizes
  obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem hp
  have h₅ := rho_le_of_mem hq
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

/-! ### Fact 8: splitting of the terms -/

/-- The vertex with given coordinates along and across an edge direction. -/
def vtx (b : Bool) (i k : ZMod A.n) : Vtx A.n := if b then (k, i) else (i, k)

omit [NeZero L] in
theorem lon_vtx (b : Bool) (i k : ZMod A.n) : lon b (vtx (A := A) b i k) = i := by cases b <;> rfl

omit [NeZero L] in
theorem tra_vtx (b : Bool) (i k : ZMod A.n) : tra b (vtx (A := A) b i k) = k := by cases b <;> rfl

/-- All sites of a small set near the axis of an edge lie in the same column. -/
theorem col_of_near (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (hp : p ∈ Z)
    (h : A.col (lon e.2 p) = lon e.2 e.1) (ht : 4 * (A.tr e p).natAbs ≤ A.r) (hx : x ∈ Z) :
    A.col (lon e.2 x) = lon e.2 e.1 ∧ cyc (tra e.2 x - A.start (tra e.2 e.1)) ≤ (A.tr e p).natAbs + ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := le_cyc_lon h ht (disjoint_left.mp hf hp)
  have h₂ := hZ p hp x hx
  rw [dist_eq e.2] at h₂
  constructor
  · rw [← h]
    exact col_eq_of_cyc_lt (δ := A.r - 5 * (A.N * A.g)) (fun k => by have := h₁ k; omega) (by omega)
  · have h₃ := cyc_sub_le (tra e.2 x) (tra e.2 p) (A.start (tra e.2 e.1))
    have h₄ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
    rw [cyc_sub_comm] at h₂
    have h₅ := cyc_sub_comm (tra e.2 p) (tra e.2 x)
    omega

/-- **Fact 8.** A set of diameter at most `ρ₀` without removed sites lies in one square or in one corridor. -/
theorem square_or_corridor (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) :
    (∃ Q, ∀ p ∈ Z, A.sq p = Q) ∨ ∃ e, Z ⊆ A.corr e := by
  have h₀ := A.toDiskLengths.scales
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  -- two sites in different squares
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ Z, ∃ q ∈ Z, A.sq p ≠ A.sq q := by
    by_contra h
    push Not at h
    rcases Z.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact h₁ ⟨0, fun p hp => absurd hp (notMem_empty p)⟩
    · exact h₁ ⟨A.sq p, fun q hq => h q hq p hp⟩
  -- a direction in which the squares differ
  obtain ⟨b, hb⟩ : ∃ b, A.col (tra b p) ≠ A.col (tra b q) := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (h true) (h false))
  -- the start of a column between the two sites
  obtain ⟨k, hk⟩ : ∃ k, cyc (tra b p - A.start k) ≤ ρ₀ := by
    by_contra h
    push Not at h
    refine hb (col_eq_of_cyc_lt (δ := ρ₀ + 1) h ?_).symm
    have := hZ p hp q hq
    rw [dist_eq b] at this
    omega
  -- the edge from the junction next to `p`
  let e : Edg A.n := (vtx b (A.col (lon b p)) k, b)
  have e₁ : A.col (lon e.2 p) = lon e.2 e.1 := (lon_vtx b _ k).symm
  have e₂ : cyc (tra e.2 p - A.start (tra e.2 e.1)) ≤ ρ₀ := by
    change cyc (tra b p - A.start (tra b (vtx b (A.col (lon b p)) k))) ≤ ρ₀
    rwa [tra_vtx]
  have e₃ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  refine h₂ ⟨e, fun x hx => ?_⟩
  obtain ⟨h₃, h₄⟩ := col_of_near hZ hf hp e₁ (by omega) hx
  have h₅ : cyc (tra e.2 x - A.start (tra e.2 e.1)) = (A.tr e x).natAbs := rfl
  have h₆ := linePos_near e 1
  have h₇ := linePos_near e 4
  simp only [lineTarget, Matrix.cons_val] at h₆ h₇
  exact mem_corr.mpr ⟨h₃, by omega, disjoint_left.mp hf hx⟩

/-- **Fact 8, cut lines.** A set of diameter at most `ρ₀` without removed sites lies in the corridor of `e`,
or it does not meet the corridor, or it crosses one of its two cut lines. -/
theorem corr_or_disjoint_or_crosses (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (e : Edg A.n) :
    Z ⊆ A.corr e ∨ Disjoint Z (A.corr e) ∨ A.CrossesLine e 1 Z ∨ A.CrossesLine e 4 Z := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcon
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h₂
  obtain ⟨x, hx, hx'⟩ := not_subset.mp h₁
  obtain ⟨p₁, p₂, p₃⟩ := mem_corr.mp hp'
  obtain ⟨-, h₅, -⟩ := tr_le_of_mem (mem_union_left _ hp')
  obtain ⟨h₆, h₇⟩ := col_of_near hZ hf hp p₁ (by omega) hx
  have hsp := sq_of_mem_corr (mem_union_left _ hp')
  have hsx : A.sq x = side1 e ∨ A.sq x = side2 e := by
    rcases col_of_cyc_lt (A := A) (a := tra e.2 x) (i := tra e.2 e.1) (by omega) with h₈ | h₈
    · exact .inl (sq_eq_side1_iff.mpr ⟨h₆, h₈⟩)
    · exact .inr (sq_eq_side2_iff.mpr ⟨h₆, h₈⟩)
  by_cases h₈ : A.linePos e 1 ≤ A.tr e x
  · by_cases h₉ : A.tr e x < A.linePos e 4
    · exact hx' (mem_corr.mpr ⟨h₆, ⟨h₈, h₉⟩, disjoint_left.mp hf hx⟩)
    · exact h₄ ⟨⟨p, hp, hsp, p₂.2⟩, x, hx, hsx, not_lt.mp h₉⟩
  · exact h₃ ⟨⟨x, hx, hsx, not_le.mp h₈⟩, p, hp, hsp, p₂.1⟩

/-- **Fact 8, splitting.** After the terms that cross cut lines have been deleted, every other term without
removed sites lies in one corridor, or it lies in one square and meets no corridor. -/
theorem corridor_or_square_of_not_crosses (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed)
    (h : ∀ e, ¬ A.CrossesLine e 1 Z ∧ ¬ A.CrossesLine e 4 Z) :
    (∃ e, Z ⊆ A.corr e) ∨ (∀ e, Disjoint Z (A.corr e)) ∧ ∃ Q, ∀ p ∈ Z, A.sq p = Q := by
  by_cases h₁ : ∃ e, Z ⊆ A.corr e
  · exact .inl h₁
  refine .inr ⟨fun e => ?_, (square_or_corridor hZ hf).resolve_right h₁⟩
  rcases corr_or_disjoint_or_crosses hZ hf e with h₂ | h₂ | h₂ | h₂
  · exact absurd ⟨e, h₂⟩ h₁
  · exact h₂
  · exact absurd h₂ (h e).1
  · exact absurd h₂ (h e).2

/-- The squares at an edge in the coordinate across it. -/
theorem tr_of_sq (h : A.sq p = side1 e ∨ A.sq p = side2 e) :
    A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.tr e p).natAbs ≤ A.m + 1 := by
  have h₀ := A.sizes
  rcases h with h | h
  · obtain ⟨h₁, h₂⟩ := sq_eq_side1_iff.mp h
    have h₃ := disp_of_col h₂
    have h₄ := len_bounds (A := A) (tra e.2 e.1)
    refine ⟨h₁, ?_⟩
    rw [tr]
    omega
  · obtain ⟨h₁, h₂⟩ := sq_eq_side2_iff.mp h
    have h₃ := disp_of_col h₂
    have h₄ := len_bounds (A := A) (tra e.2 e.1 - 1)
    have h₅ := disp_of_col' h₂
    rw [sub_add_cancel] at h₅
    refine ⟨h₁, ?_⟩
    rw [tr]
    omega

/-- **Fact 8, position of the crossing terms.** A set of diameter at most `ρ₀` without removed sites that
crosses a designated line of an edge lies within `ρ₀` of the line, between the two ends of the edge. -/
theorem of_crossesLine (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (h : A.CrossesLine e j Z) (hx : x ∈ Z) :
    A.col (lon e.2 x) = lon e.2 e.1 ∧ (A.tr e x - A.linePos e j).natAbs ≤ ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨⟨p, hp, hps, hp'⟩, q, hq, hqs, hq'⟩ := h
  obtain ⟨p₁, p₂⟩ := tr_of_sq hps
  obtain ⟨-, q₂⟩ := tr_of_sq hqs
  have hl := natAbs_linePos_le e j
  -- differences across the edge
  have key : ∀ y ∈ Z, ∀ y' ∈ Z, 2 * (A.tr e y - A.tr e y').natAbs < L →
      (A.tr e y - A.tr e y').natAbs ≤ ρ₀ := fun y hy y' hy' h => by
    have h₁ := hZ y hy y' hy'
    rw [dist_eq e.2] at h₁
    have h₂ : cyc (tra e.2 y - tra e.2 y') = (A.tr e y - A.tr e y').natAbs := cyc_sub_eq_displ h
    omega
  have h₁ := key p hp q hq (by omega)
  obtain ⟨h₂, h₃⟩ := col_of_near hZ hf hp p₁ (by omega) hx
  have h₄ : cyc (tra e.2 x - A.start (tra e.2 e.1)) = (A.tr e x).natAbs := rfl
  have h₅ := key x hx p hp (by omega)
  have h₆ := key x hx q hq (by omega)
  exact ⟨h₂, by omega⟩

/-- The terms that cross one of the six designated lines of an edge lie in its bands. -/
theorem subset_band_of_crosses (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (h : A.CrossesLine e j Z) :
    Z ⊆ A.band e := fun x hx => by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := of_crossesLine hZ hf h hx
  have l₁ := linePos_near e 1
  have l₄ := linePos_near e 4
  have lj := linePos_near e j
  refine mem_band.mpr ⟨h₁, ?_, disjoint_left.mp hf hx⟩
  have h₃ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases h₃ j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lineTarget, Matrix.cons_val] at l₁ l₄ lj <;> omega

end Separation

/-! ### The corridors and the pieces of the disks -/

section Pieces
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {v : Vtx A.n} {p q x : Site L}
  {Z : Finset (Site L)} {j : Fin 6}

theorem sq_of_mem_disk_fst (h : p ∈ (A.dsk e.1).disk) (hp : 0 ≤ A.lg e p) :
    A.sq p = side1 e ∨ A.sq p = side2 e := by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem h
  rw [rho_fst] at h₁
  have h₂ : A.col (lon e.2 p) = lon e.2 e.1 := col_of_nonneg hp (by change A.lg e p < A.m; omega)
  have h₃ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  rcases col_of_cyc_lt (A := A) (a := tra e.2 p) (i := tra e.2 e.1) (by omega) with h₄ | h₄
  · exact .inl (sq_eq_side1_iff.mpr ⟨h₂, h₄⟩)
  · exact .inr (sq_eq_side2_iff.mpr ⟨h₂, h₄⟩)

theorem sq_of_mem_disk_tip (h : p ∈ (A.dsk (tip e)).disk) (hp : A.lg' e p < 0) :
    A.sq p = side1 e ∨ A.sq p = side2 e := by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem h
  rw [rho_tip] at h₁
  have h₂ : A.col (lon e.2 p) = lon e.2 e.1 := by
    have := col_of_neg (A := A) (a := lon e.2 p) (i := lon e.2 e.1 + 1) hp
      (by change -(A.m : ℤ) ≤ A.lg' e p; omega)
    rwa [add_sub_cancel_right] at this
  have h₃ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  rcases col_of_cyc_lt (A := A) (a := tra e.2 p) (i := tra e.2 e.1) (by omega) with h₄ | h₄
  · exact .inl (sq_eq_side1_iff.mpr ⟨h₂, h₄⟩)
  · exact .inr (sq_eq_side2_iff.mpr ⟨h₂, h₄⟩)

/-- **The lines of the mesh continue the lines of the first disk.** -/
theorem crossesLine_iff_fst (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (hd : Z ⊆ (A.dsk e.1).disk) :
    A.CrossesLine e j Z ↔ (A.dsk e.1).Crosses ((A.dsk e.1).line (out e.2, j)) Z := by
  have h₀ := A.toDiskLengths.scales
  have hl := natAbs_linePos_le e j
  have h₁ : ∀ p, (A.dsk e.1).nrm ((A.dsk e.1).line (out e.2, j)).1 p = A.lg e p := fun p => (coords_fst e p).1
  have h₂ : ∀ p, (A.dsk e.1).tan ((A.dsk e.1).line (out e.2, j)).1 p = A.tr e p := fun p => (coords_fst e p).2
  have h₃ : (A.dsk e.1).pos ((A.dsk e.1).line (out e.2, j)).1 ((A.dsk e.1).line (out e.2, j)).2 =
      A.linePos e j := pos_line_fst e j
  rw [Crosses, h₃]
  simp only [h₁, h₂]
  constructor
  · intro h
    have key : ∀ p ∈ Z, 0 < A.lg e p := fun p hp => by
      obtain ⟨h₄, h₅⟩ := of_crossesLine hZ hf h hp
      have := (lg_of_notMem h₄ (by omega) (disjoint_left.mp hf hp)).1
      omega
    obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := h
    exact ⟨⟨p, hp, key p hp, hp'⟩, q, hq, key q hq, hq'⟩
  · rintro ⟨⟨p, hp, hp₀, hp'⟩, q, hq, hq₀, hq'⟩
    exact ⟨⟨p, hp, sq_of_mem_disk_fst (hd hp) hp₀.le, hp'⟩, q, hq, sq_of_mem_disk_fst (hd hq) hq₀.le, hq'⟩

/-- **The lines of the mesh continue the lines of the second disk.** -/
theorem crossesLine_iff_tip (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed) (hd : Z ⊆ (A.dsk (tip e)).disk) :
    A.CrossesLine e j Z ↔ (A.dsk (tip e)).Crosses ((A.dsk (tip e)).line (inn e.2, j)) Z := by
  have h₀ := A.toDiskLengths.scales
  have hl := natAbs_linePos_le e j
  have h₁ : ∀ p, (A.dsk (tip e)).nrm ((A.dsk (tip e)).line (inn e.2, j)).1 p = -A.lg' e p :=
    fun p => (coords_tip e p).1
  have h₂ : ∀ p, (A.dsk (tip e)).tan ((A.dsk (tip e)).line (inn e.2, j)).1 p = A.tr e p :=
    fun p => (coords_tip e p).2
  have h₃ : (A.dsk (tip e)).pos ((A.dsk (tip e)).line (inn e.2, j)).1 ((A.dsk (tip e)).line (inn e.2, j)).2 =
      A.linePos e j := pos_line_tip e j
  rw [Crosses, h₃]
  simp only [h₁, h₂]
  constructor
  · intro h
    have key : ∀ p ∈ Z, 0 < -A.lg' e p := fun p hp => by
      obtain ⟨h₄, h₅⟩ := of_crossesLine hZ hf h hp
      have := (lg_of_notMem h₄ (by omega) (disjoint_left.mp hf hp)).2
      omega
    obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := h
    exact ⟨⟨p, hp, key p hp, hp'⟩, q, hq, key q hq, hq'⟩
  · rintro ⟨⟨p, hp, hp₀, hp'⟩, q, hq, hq₀, hq'⟩
    exact ⟨⟨p, hp, sq_of_mem_disk_tip (hd hp) (by omega), hp'⟩, q, hq,
      sq_of_mem_disk_tip (hd hq) (by omega), hq'⟩

theorem linePos_mono (e : Edg A.n) {i k : Fin 6} (h : i ≤ k) : A.linePos e i ≤ A.linePos e k := by
  have h₀ := A.toDiskLengths.scales
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := linePos_add_le e h; omega

omit [NeZero L] in
/-- A site between the cut lines lies in one of the three middle strips. -/
theorem exists_strip {t : ℤ} (h₁ : A.linePos e 1 ≤ t) (h₂ : t < A.linePos e 4) :
    ∃ i : Fin 5, (1 ≤ i ∧ i ≤ 3) ∧ A.linePos e i.castSucc ≤ t ∧ t < A.linePos e i.succ := by
  by_cases h₃ : t < A.linePos e 2
  · exact ⟨1, by decide, h₁, h₃⟩
  by_cases h₄ : t < A.linePos e 3
  · exact ⟨2, by decide, not_lt.mp h₃, h₄⟩
  · exact ⟨3, by decide, not_lt.mp h₄, h₂⟩

/-- **The corridor in the first disk** consists of the three middle pieces of the face at the edge. -/
theorem mem_corr_iff_piece_fst (hp : p ∈ (A.dsk e.1).used) : p ∈ A.corr e ↔
    ∃ i : Fin 5, (1 ≤ i ∧ i ≤ 3) ∧ (A.dsk e.1).piece p = .inl (out e.2, i) := by
  have h₀ := A.toDiskLengths.scales
  have hr := notMem_removed_of_mem_used hp
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  have h₂ : A.r ≤ (A.dsk e.1).rho p + 5 * (A.N * A.g) := h₂
  have h₃ : (A.dsk e.1).r < (A.dsk e.1).rho p + 10 * (A.dsk e.1).u := by
    change A.r < (A.dsk e.1).rho p + 10 * A.u; omega
  have h₄ := rho_fst e p
  simp only [piece_eq_inl_iff h₃, pos_line_fst, (coords_fst e p).1, (coords_fst e p).2]
  constructor
  · intro h
    obtain ⟨h₅, h₆, -⟩ := mem_corr.mp h
    obtain ⟨-, h₇, -⟩ := tr_le_of_mem (mem_union_left _ h)
    have h₈ := (lg_of_notMem h₅ (by omega) hr).1
    obtain ⟨i, hi, h₉⟩ := exists_strip h₆.1 h₆.2
    exact ⟨i, hi, by omega, h₉⟩
  · rintro ⟨i, ⟨hi₁, hi₂⟩, h₅, h₆, h₇⟩
    have h₈ := linePos_mono e (i := 1) (k := i.castSucc) (Fin.le_def.mpr (by simpa using Fin.le_def.mp hi₁))
    have h₉ := linePos_mono e (i := i.succ) (k := 4)
      (Fin.le_def.mpr (by have := Fin.le_def.mp hi₂; rw [Fin.val_succ]; exact Nat.succ_le_succ this))
    refine mem_corr.mpr ⟨?_, ⟨h₈.trans h₆, h₇.trans_le h₉⟩, hr⟩
    rcases sq_of_mem_disk_fst h₁ (by omega) with h | h
    · exact (sq_eq_side1_iff.mp h).1
    · exact (sq_eq_side2_iff.mp h).1

/-- **The corridor in the second disk** consists of the three middle pieces of the face at the edge. -/
theorem mem_corr_iff_piece_tip (hp : p ∈ (A.dsk (tip e)).used) : p ∈ A.corr e ↔
    ∃ i : Fin 5, (1 ≤ i ∧ i ≤ 3) ∧ (A.dsk (tip e)).piece p = .inl (inn e.2, i) := by
  have h₀ := A.toDiskLengths.scales
  have hr := notMem_removed_of_mem_used hp
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  have h₂ : A.r ≤ (A.dsk (tip e)).rho p + 5 * (A.N * A.g) := h₂
  have h₃ : (A.dsk (tip e)).r < (A.dsk (tip e)).rho p + 10 * (A.dsk (tip e)).u := by
    change A.r < (A.dsk (tip e)).rho p + 10 * A.u; omega
  have h₄ := rho_tip e p
  simp only [piece_eq_inl_iff h₃, pos_line_tip, (coords_tip e p).1, (coords_tip e p).2]
  constructor
  · intro h
    obtain ⟨h₅, h₆, -⟩ := mem_corr.mp h
    obtain ⟨-, h₇, -⟩ := tr_le_of_mem (mem_union_left _ h)
    have h₈ := (lg_of_notMem h₅ (by omega) hr).2
    obtain ⟨i, hi, h₉⟩ := exists_strip h₆.1 h₆.2
    exact ⟨i, hi, by omega, h₉⟩
  · rintro ⟨i, ⟨hi₁, hi₂⟩, h₅, h₆, h₇⟩
    have h₈ := linePos_mono e (i := 1) (k := i.castSucc) (Fin.le_def.mpr (by simpa using Fin.le_def.mp hi₁))
    have h₉ := linePos_mono e (i := i.succ) (k := 4)
      (Fin.le_def.mpr (by have := Fin.le_def.mp hi₂; rw [Fin.val_succ]; exact Nat.succ_le_succ this))
    refine mem_corr.mpr ⟨?_, ⟨h₈.trans h₆, h₇.trans_le h₉⟩, hr⟩
    rcases sq_of_mem_disk_tip h₁ (by omega) with h | h
    · exact (sq_eq_side1_iff.mp h).1
    · exact (sq_eq_side2_iff.mp h).1

/-- The square that contains a piece of the disk at `v`, for the pieces that do not belong to corridors. -/
def pieceSq (v : Vtx A.n) : Piece → Vtx A.n
  | .inl (f, i) => if i = 0 then ![v - (0, 1), v - (1, 0), v - (1, 1), v - (1, 1)] f
      else ![v, v, v - (1, 0), v - (0, 1)] f
  | .inr j => ![v, v - (1, 0), v - (1, 1), v - (0, 1)] j

/-- The square of a site of a disk, from the signs of the displacements. -/
theorem sq_of_signs (h : p ∈ (A.dsk v).disk) : A.sq p =
    (if 0 ≤ (A.dsk v).X p then v.1 else v.1 - 1, if 0 ≤ (A.dsk v).Y p then v.2 else v.2 - 1) := by
  have h₀ := A.sizes
  have h₁ := rho_le_of_mem h
  rw [rho_eq_max] at h₁
  have hx : (A.dsk v).X p = (p.1 - A.start v.1).valMinAbs := rfl
  have hy : (A.dsk v).Y p = (p.2 - A.start v.2).valMinAbs := rfl
  refine Prod.ext ?_ ?_
  · dsimp only [sq]
    split_ifs with h₂
    · exact col_of_nonneg (hx ▸ h₂) (by rw [← hx]; omega)
    · exact col_of_neg (hx ▸ not_le.mp h₂) (by rw [← hx]; omega)
  · dsimp only [sq]
    split_ifs with h₂
    · exact col_of_nonneg (hy ▸ h₂) (by rw [← hy]; omega)
    · exact col_of_neg (hy ▸ not_le.mp h₂) (by rw [← hy]; omega)

/-- **The other pieces lie in one square.** A piece of an opened disk that does not belong to a corridor lies
in the square `pieceSq`. -/
theorem sq_of_piece (hp : p ∈ (A.dsk v).used)
    (h : ∀ f i, (A.dsk v).piece p = .inl (f, i) → i = 0 ∨ i = 4) :
    A.sq p = pieceSq v ((A.dsk v).piece p) := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  have h₂ : A.r ≤ (A.dsk v).rho p + 5 * (A.N * A.g) := h₂
  have h₃ : (A.dsk v).r < (A.dsk v).rho p + 10 * (A.dsk v).u := by
    change A.r < (A.dsk v).rho p + 10 * A.u; omega
  -- positions of the outer lines and the cut lines
  have hl : ∀ f j, ((A.dsk v).pos f ((A.dsk v).lab f j) - lineTarget (A.r / 10) A.D₁ j).natAbs ≤ 4 * A.u :=
    (A.dsk v).lab_near
  rw [sq_of_signs h₁]
  -- the face of the site, and the sign of its tangential coordinate
  have hf := (A.dsk v).toRingData.nrm_face p
  have key : ∀ f, (A.dsk v).nrm f p = (A.dsk v).rho p → ∀ κ, (A.dsk v).piece p = κ →
      (κ = .inl (f, 4) ∨ κ = .inr (cpos f)) ∧ 0 < (A.dsk v).tan f p ∨
      (κ = .inl (f, 0) ∨ κ = .inr (cneg f)) ∧ (A.dsk v).tan f p < 0 := by
    intro f hf κ hκ
    have t₀ := hl f 0
    have t₁ := hl f 1
    have t₄ := hl f 4
    have t₅ := hl f 5
    simp only [lineTarget, Matrix.cons_val] at t₀ t₁ t₄ t₅
    by_cases c₁ : (A.dsk v).pos f ((A.dsk v).lab f 5) ≤ (A.dsk v).tan f p
    · exact .inl ⟨.inr (hκ.symm.trans ((piece_eq_cpos_iff h₃ hf).mpr c₁)), by omega⟩
    by_cases c₂ : (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 0)
    · exact .inr ⟨.inr (hκ.symm.trans ((piece_eq_cneg_iff h₃ hf).mpr c₂)), by omega⟩
    -- otherwise the piece is a strip of the face `f`
    obtain ⟨i, hi₁, hi₂⟩ : ∃ i : Fin 5, (A.dsk v).pos f ((A.dsk v).lab f i.castSucc) ≤ (A.dsk v).tan f p ∧
        (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f i.succ) := by
      by_cases d₁ : (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 1)
      · exact ⟨0, not_lt.mp c₂, d₁⟩
      by_cases d₂ : (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 2)
      · exact ⟨1, not_lt.mp d₁, d₂⟩
      by_cases d₃ : (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 3)
      · exact ⟨2, not_lt.mp d₂, d₃⟩
      by_cases d₄ : (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 4)
      · exact ⟨3, not_lt.mp d₃, d₄⟩
      · exact ⟨4, not_lt.mp d₄, not_le.mp c₁⟩
    have hs := (piece_eq_inl_iff h₃).mpr ⟨hf, hi₁, hi₂⟩
    rcases h f i hs with rfl | rfl
    · refine .inr ⟨.inl (hκ.symm.trans hs), ?_⟩
      change (A.dsk v).tan f p < (A.dsk v).pos f ((A.dsk v).lab f 1) at hi₂
      omega
    · refine .inl ⟨.inl (hκ.symm.trans hs), ?_⟩
      change (A.dsk v).pos f ((A.dsk v).lab f 4) ≤ (A.dsk v).tan f p at hi₁
      omega
  have hpos : 0 < (A.dsk v).rho p := by omega
  generalize (A.dsk v).piece p = κ at *
  have hk := key _ hf κ rfl
  generalize (A.dsk v).face p = f at *
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at hf hk <;>
    rcases hk with ⟨rfl | rfl, hk⟩ | ⟨rfl | rfl, hk⟩ <;>
    split_ifs <;> first
      | omega
      | simp [pieceSq, cpos, cneg, Prod.ext_iff]

end Pieces

/-! ### Cells and fact 10 -/

section Cells
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e : Edg A.n} {p q : Site L}

/-- **The lines along the edges run along boundaries of cells.** -/
theorem linePos_le_congr (h : G.idx 0 p = G.idx 0 q) (hp : A.sq p = side1 e ∨ A.sq p = side2 e) (j : Fin 6) :
    A.linePos e j ≤ A.tr e p ↔ A.linePos e j ≤ A.tr e q := by
  have h₀ := A.sizes
  have h₁ := A.toDiskLengths.scales
  have hq : A.sq q = side1 e ∨ A.sq q = side2 e := by rwa [← sq_eq_of_idx_eq h]
  have h₂ := (tr_of_sq hp).2
  have h₃ := (tr_of_sq hq).2
  have h₄ : arcIdx (G.num 0) (tra e.2 p) = arcIdx (G.num 0) (tra e.2 q) := by
    obtain ⟨h₅, h₆⟩ := Prod.ext_iff.mp h
    obtain ⟨v, b⟩ := e
    cases b
    · exact h₆
    · exact h₅
  exact (A.posAt_spec (A.start (tra e.2 e.1)) (A.labAt j)).1.le_iff h₄ (by omega)
    (by change 4 * (A.tr e p).natAbs ≤ L; omega) (by change 4 * (A.tr e q).natAbs ≤ L; omega)

/-- The sites of a corridor that are far from all disks. All terms near them are ordinary. -/
def midCorr (A : MeshData G) (e : Edg A.n) : Finset (Site L) :=
  {p ∈ A.corr e | ∀ v, 2 * A.r ≤ (A.dsk v).rho p}

theorem mem_midCorr : p ∈ A.midCorr e ↔ p ∈ A.corr e ∧ ∀ v, 2 * A.r ≤ (A.dsk v).rho p := mem_filter

/-- **Fact 10.** The sites of `midCorr` are at distance at least `r / 2` from all disks. -/
theorem dist_midCorr_disk (hp : p ∈ A.midCorr e) {v : Vtx A.n} (hq : q ∈ (A.dsk v).disk) :
    A.r ≤ 2 * Site.dist p q := by
  have h₀ := A.toDiskLengths.scales
  have h₁ := (mem_midCorr.mp hp).2 v
  have h₂ : (A.dsk v).rho q ≤ A.r + A.D + 2 * G.side 0 + 2 := rho_le_of_mem_disk hq
  have h₃ := (A.dsk v).toRingData.rho_le_add p q
  have h₄ := supDist_le_dist p q
  omega

/-- **Fact 10.** A corridor has at least `r m / 100` sites far from the disks. -/
theorem le_card_midCorr (A : MeshData G) (e : Edg A.n) : A.r * A.m ≤ 100 * #(A.midCorr e) := by
  have h₀ := A.sizes
  have h₁ := A.toDiskLengths.scales
  have l₁ := linePos_near e 1
  have l₄ := linePos_near e 4
  simp only [lineTarget, Matrix.cons_val] at l₁ l₄
  have hlen := len_bounds (A := A) (lon e.2 e.1)
  -- a rectangle in the upper half of the corridor
  let φ : ℕ × ℕ → Site L := fun x =>
    let a : ZMod L := A.start (lon e.2 e.1) + ((2 * A.r + x.1 : ℕ) : ZMod L)
    let b : ZMod L := A.start (tra e.2 e.1) + ((x.2 : ℕ) : ZMod L)
    if e.2 then (b, a) else (a, b)
  have hlon : ∀ x, lon e.2 (φ x) = A.start (lon e.2 e.1) + ((2 * A.r + x.1 : ℕ) : ZMod L) := fun x => by
    obtain ⟨v, b⟩ := e
    cases b <;> rfl
  have htra : ∀ x, tra e.2 (φ x) = A.start (tra e.2 e.1) + ((x.2 : ℕ) : ZMod L) := fun x => by
    obtain ⟨v, b⟩ := e
    cases b <;> rfl
  have hlg : ∀ x : ℕ × ℕ, x.1 < A.m - 4 * A.r → A.lg e (φ x) = (2 * A.r + x.1 : ℕ) := fun x hx =>
    disp_eq (by rw [hlon, Int.cast_natCast]) (by omega)
  have htr : ∀ x : ℕ × ℕ, x.2 < A.r / 11 → A.tr e (φ x) = (x.2 : ℕ) := fun x hx =>
    disp_eq (by rw [htra, Int.cast_natCast]) (by omega)
  have hcard : A.r * A.m ≤ 100 * #(range (A.m - 4 * A.r) ×ˢ range (A.r / 11)) := by
    rw [card_product, card_range, card_range]
    calc A.r * A.m ≤ (12 * (A.r / 11)) * (2 * (A.m - 4 * A.r)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 24 * ((A.m - 4 * A.r) * (A.r / 11)) := by ring
      _ ≤ 100 * ((A.m - 4 * A.r) * (A.r / 11)) := Nat.mul_le_mul_right _ (by omega)
  refine hcard.trans (Nat.mul_le_mul_left _
    (card_le_card_of_injOn φ (fun x hx => ?_) fun x hx y hy hxy => ?_))
  · obtain ⟨h₂, h₃⟩ := mem_product.mp (mem_coe.mp hx)
    rw [mem_range] at h₂ h₃
    have h₄ := hlg x h₂
    have h₅ := htr x h₃
    have hcol : A.col (lon e.2 (φ x)) = lon e.2 e.1 :=
      col_of_nonneg (by change 0 ≤ A.lg e (φ x); omega) (by change A.lg e (φ x) < A.m; omega)
    -- the longitudinal distance from all junctions
    have hrho : ∀ v, 2 * A.r ≤ (A.dsk v).rho (φ x) := fun v => by
      rw [rho_dsk e.2]
      refine le_max_of_le_left ?_
      by_cases h₆ : lon e.2 v = lon e.2 e.1
      · have : cyc (lon e.2 (φ x) - A.start (lon e.2 v)) = (A.lg e (φ x)).natAbs := by rw [h₆]; rfl
        omega
      by_cases h₇ : lon e.2 v = lon e.2 e.1 + 1
      · have h₈ : A.lg' e (φ x) = A.lg e (φ x) - A.len (lon e.2 e.1) := disp_of_col' hcol
        have : cyc (lon e.2 (φ x) - A.start (lon e.2 v)) = (A.lg' e (φ x)).natAbs := by rw [h₇]; rfl
        omega
      · have := le_cyc_start hcol h₆ h₇
        omega
    refine mem_coe.mpr (mem_midCorr.mpr ⟨mem_corr.mpr ⟨hcol, by omega, fun h => ?_⟩, hrho⟩)
    obtain ⟨v, h₆⟩ := mem_removed.mp h
    have := hrho v
    omega
  · obtain ⟨h₂, h₃⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨h₄, h₅⟩ := mem_product.mp (mem_coe.mp hy)
    rw [mem_range] at h₂ h₃ h₄ h₅
    have e₁ := congrArg (A.lg e) hxy
    have e₂ := congrArg (A.tr e) hxy
    rw [hlg x h₂, hlg y h₄] at e₁
    rw [htr x h₃, htr y h₅] at e₂
    exact Prod.ext (by omega) (by omega)

end Cells

/-! ### All terms and all fields -/

section Terms
variable {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v v' : Vtx A.n} {p q : Site L} {Z : Finset (Site L)}

theorem disjoint_removed_iff : Disjoint Z A.removed ↔ ∀ v, Disjoint Z (A.unused v) := by
  rw [removed, disjoint_biUnion_right]
  exact ⟨fun h v => h v (mem_univ v), fun h v _ => h v⟩

/-- The sites that an opened disk uses are not removed. -/
theorem disjoint_removed_of_subset_used (h : Z ⊆ (A.dsk v).used) : Disjoint Z A.removed :=
  disjoint_left.mpr fun _ hp => notMem_removed_of_mem_used (h hp)

/-- A set of diameter at most `ρ₀` that is not contained in a disk has no removed sites. -/
theorem disjoint_removed_or_subset_disk (hZ : DiamLE Z ρ₀) :
    Disjoint Z A.removed ∨ ∃ v, Z ⊆ (A.dsk v).disk := by
  have h₀ := A.toDiskLengths.scales
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h₁
  obtain ⟨v, hv⟩ := mem_removed.mp hp'
  refine h₂ ⟨v, fun q hq => mem_disk_of_rho_lt ?_⟩
  have h₃ := (A.dsk v).toRingData.rho_le_add' p q
  have h₄ := (supDist_le_dist p q).trans (hZ p hp q hq)
  change (A.dsk v).rho q < A.r + A.D
  omega

/-- **Fact 8 for all terms.** Every set of diameter at most `ρ₀` lies in a disk, in a corridor or in a
square. -/
theorem disk_or_corridor_or_square (hZ : DiamLE Z ρ₀) :
    (∃ v, Z ⊆ (A.dsk v).disk) ∨ (∃ e, Z ⊆ A.corr e) ∨ ∃ Q, ∀ p ∈ Z, A.sq p = Q := by
  rcases disjoint_removed_or_subset_disk (A := A) hZ with h | h
  · exact .inr (square_or_corridor hZ h).symm
  · exact .inl h

/-- The edge at a face of a disk. -/
def edgeAt (v : Vtx A.n) (f : Fin 4) : Edg A.n :=
  ![(v, false), (v, true), (v - (1, 0), false), (v - (0, 1), true)] f

/-- A set of used sites of a disk that lies in one of the middle pieces of a face is contained in the corridor
of the edge at this face. -/
theorem subset_corr_of_piece {f : Fin 4} {i : Fin 5} (hi : 1 ≤ i ∧ i ≤ 3) (hZ : Z ⊆ (A.dsk v).used)
    (h : ∀ p ∈ Z, (A.dsk v).piece p = .inl (f, i)) : Z ⊆ A.corr (edgeAt v f) := fun p hp => by
  have key₁ : ∀ e : Edg A.n, e.1 = v → out e.2 = f → p ∈ A.corr e := fun e he hf => by
    subst he hf
    exact (mem_corr_iff_piece_fst (hZ hp)).mpr ⟨i, hi, h p hp⟩
  have key₂ : ∀ e : Edg A.n, tip e = v → inn e.2 = f → p ∈ A.corr e := fun e he hf => by
    subst he hf
    exact (mem_corr_iff_piece_tip (hZ hp)).mpr ⟨i, hi, h p hp⟩
  obtain rfl | rfl | rfl | rfl := fin4 f
  · exact key₁ (v, false) rfl rfl
  · exact key₁ (v, true) rfl rfl
  · exact key₂ (v - (1, 0), false) (sub_add_cancel _ _) rfl
  · exact key₂ (v - (0, 1), true) (sub_add_cancel _ _) rfl

/-- **Pieces, corridors and squares.** A set of used sites in one piece of a disk is contained in one
corridor, or it meets no corridor and lies in one square. -/
theorem corridor_or_square_of_piece {κ : Piece} (hZ : Z ⊆ (A.dsk v).used)
    (h : ∀ p ∈ Z, (A.dsk v).piece p = κ) :
    (∃ e, Z ⊆ A.corr e) ∨ (∀ e, Disjoint Z (A.corr e)) ∧ ∃ Q, ∀ p ∈ Z, A.sq p = Q := by
  have h₀ := A.sizes
  by_cases hκ : ∃ f, ∃ i : Fin 5, (1 ≤ i ∧ i ≤ 3) ∧ κ = .inl (f, i)
  · obtain ⟨f, i, hi, rfl⟩ := hκ
    exact .inl ⟨_, subset_corr_of_piece hi hZ h⟩
  have hi : ∀ i : Fin 5, ¬ (1 ≤ i ∧ i ≤ 3) → i = 0 ∨ i = 4 := by decide
  refine .inr ⟨fun e => disjoint_left.mpr fun p hp hpe => ?_, pieceSq v κ, fun p hp => ?_⟩
  · by_cases h₁ : v = e.1
    · subst h₁
      obtain ⟨i, hi, h₂⟩ := (mem_corr_iff_piece_fst (hZ hp)).mp hpe
      exact hκ ⟨_, i, hi, (h p hp).symm.trans h₂⟩
    by_cases h₂ : v = tip e
    · subst h₂
      obtain ⟨i, hi, h₂⟩ := (mem_corr_iff_piece_tip (hZ hp)).mp hpe
      exact hκ ⟨_, i, hi, (h p hp).symm.trans h₂⟩
    · have := dist_corr_disk h₁ h₂ (mem_union_left _ hpe) (mem_filter.mp (hZ hp)).1
      rw [Site.dist_self] at this
      omega
  · rw [← h p hp]
    exact sq_of_piece (hZ hp) fun f i hfi => hi i fun hi => hκ ⟨f, i, hi, (h p hp).symm.trans hfi⟩

/-- **The fields.** The support of a field of a disk is contained in one corridor, or it meets no corridor and
lies in one square. -/
theorem fld_corridor_or_square (v : Vtx A.n) (σ : (A.dsk v).Choice) (a : (A.dsk v).Arc) :
    (∃ e, (A.dsk v).fld σ a ⊆ A.corr e) ∨ (∀ e, Disjoint ((A.dsk v).fld σ a) (A.corr e)) ∧
      ∃ Q, ∀ p ∈ (A.dsk v).fld σ a, A.sq p = Q :=
  corridor_or_square_of_piece ((A.dsk v).fld_subset_used σ a) fun _ hp =>
    (mem_part.mp ((A.dsk v).fld_subset_part σ a hp)).2.2

/-- **Fact 9.** The fields of different disks are at distance at least `m / 2`. -/
theorem dist_fld_fld (h : v ≠ v') {σ : (A.dsk v).Choice} {σ' : (A.dsk v').Choice} {a : (A.dsk v).Arc}
    {a' : (A.dsk v').Arc} (hp : p ∈ (A.dsk v).fld σ a) (hq : q ∈ (A.dsk v').fld σ' a') :
    A.m ≤ 2 * Site.dist p q :=
  dist_disk_disk h (mem_filter.mp ((A.dsk v).fld_subset_used σ a hp)).1
    (mem_filter.mp ((A.dsk v').fld_subset_used σ' a' hq)).1

end Terms

end MeshData

end GibbsDepth
