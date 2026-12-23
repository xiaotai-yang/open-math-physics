import GibbsDepth.LiebRobinson
import GibbsDepth.Routing
import GibbsDepth.SeparatedSigns

/-!
# Tilings of the torus

Facts about distances, tiles and their colorings that Sections 2.4, 7, 11, 16, 17 and 23 use.

* `Site.dist_*`, `cyc_*`: the graph distance and the cyclic distance of one coordinate.
* `BoxLE Z r`: `Z` is a box with sides at most `r`. By `mem_box_enlarge` the sites whose coordinates are
  within `r` of a box form a box.
* `thicken Z r`: the sites at distance at most `r` from `Z`.
* `arcIdx n x`: the cycle of length `L` is cut at the integer parts of the multiples of `L / n`, as in
  Eq. (86), and `arcIdx n x < n` is the index of the arc of `x`. Arc `k` starts at `arcStart L n k`
  and has `arcLen L n k` points, which is `⌊L / n⌋` or `⌊L / n⌋ + 1`. The partitions are nested,
  `arcIdx_mul_div`. The cyclic distance `arcDist n` of the indices controls the distance of the
  points, `mul_lt_cyc_of_lt_arcDist` and `cyc_lt_of_arcDist_le`.
* `exists_arc_number`: a number of arcs with all lengths in `[w, 2w]`.
* `tileIdx n x`, `tile L n k`: the index of the tile of `x` and the tile with index `k`, if both axes are
  cut into `n` arcs. Tiles are boxes, `tile_eq_box`.
* `card_tileIdx_thicken_le`, `card_tileIdx_le_four`: the number of tiles near a set.
* `card_tile_boundary_le`: the number of sites of a tile near its boundary.
* `exists_tile_coloring`, `disjoint_thicken_tile`: a bounded number of colors separates the tiles.
-/

noncomputable section
open Finset

namespace GibbsDepth

variable {L : ℕ}

/-! ### Distances -/

export CircAux (cyc_zero cyc_neg)
export EvoAux (cyc_add_le)
export SeparatedSigns (cyc_sub_comm cyc_sub_le cyc_sub_of_le card_cyc_le)

theorem cyc_eq_zero {a : ZMod L} : cyc a = 0 ↔ a = 0 := by
  rw [cyc, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]

theorem cyc_eq_min [NeZero L] (a : ZMod L) : cyc a = min a.val (L - a.val) :=
  ZMod.valMinAbs_natAbs_eq_min a

theorem cyc_le_val [NeZero L] (a : ZMod L) : cyc a ≤ a.val :=
  (cyc_eq_min a).trans_le (min_le_left _ _)

theorem cyc_le_half [NeZero L] (a : ZMod L) : cyc a ≤ L / 2 := ZMod.natAbs_valMinAbs_le a

theorem cyc_lt [NeZero L] (a : ZMod L) : cyc a < L :=
  (cyc_le_half a).trans_lt (Nat.div_lt_self (NeZero.pos L) one_lt_two)

/-- The residue of an integer `m` is within `|m|` of zero. -/
theorem cyc_intCast_le (m : ℤ) : cyc (m : ZMod L) ≤ m.natAbs := by
  rcases L with _ | L
  · exact le_of_eq rfl
  · exact ZMod.natAbs_min_of_le_div_two _ _ m (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem cyc_natCast_le (m : ℕ) : cyc (m : ZMod L) ≤ m := by
  simpa using cyc_intCast_le (L := L) m

namespace Site

protected theorem dist_self (x : Site L) : dist x x = 0 := EvoAux.site_dist_self x

protected theorem dist_comm (x y : Site L) : dist x y = dist y x := EvoAux.site_dist_comm x y

protected theorem dist_triangle (x y z : Site L) : dist x z ≤ dist x y + dist y z :=
  EvoAux.site_dist_triangle x y z

protected theorem dist_eq_zero {x y : Site L} : dist x y = 0 ↔ x = y := by
  rw [Site.dist, Nat.add_eq_zero_iff, cyc_eq_zero, cyc_eq_zero, sub_eq_zero, sub_eq_zero,
    Prod.ext_iff]

/-- The coordinates are no farther apart than the sites. -/
theorem cyc_fst_le (x y : Site L) : cyc (x.1 - y.1) ≤ dist x y := Nat.le_add_right _ _

theorem cyc_snd_le (x y : Site L) : cyc (x.2 - y.2) ≤ dist x y := Nat.le_add_left _ _

/-- The torus has diameter at most `L`. -/
protected theorem dist_le [NeZero L] (x y : Site L) : dist x y ≤ L := by
  have h₁ := cyc_le_half (x.1 - y.1)
  have h₂ := cyc_le_half (x.2 - y.2)
  rw [Site.dist]
  omega

/-- Translations are isometries. -/
protected theorem dist_add_right (x y z : Site L) : dist (x + z) (y + z) = dist x y := by
  simp [Site.dist]

protected theorem dist_add_left (x y z : Site L) : dist (z + x) (z + y) = dist x y := by
  simp [Site.dist]

protected theorem dist_sub_right (x y z : Site L) : dist (x - z) (y - z) = dist x y := by
  simp [Site.dist]

protected theorem dist_neg (x y : Site L) : dist (-x) (-y) = dist x y := by
  rw [Site.dist_comm x y]
  simp [Site.dist, neg_add_eq_sub]

/-- The length of a translation. -/
theorem dist_self_add (x z : Site L) : dist x (x + z) = cyc z.1 + cyc z.2 := by
  rw [Site.dist_comm]
  simp [Site.dist]

/-- A ball of radius `r` has at most `(2 r + 1)²` sites. -/
theorem card_ball_le [NeZero L] (x : Site L) (r : ℕ) : #{y | dist x y ≤ r} ≤ (2 * r + 1) ^ 2 :=
  (card_le_card fun y hy => by
    rw [mem_filter_univ] at hy ⊢
    exact (supDist_le_dist x y).trans hy).trans (SeparatedSigns.card_supDist_le x r)

end Site

/-! ### Boxes -/

section Boxes
variable {a b : ZMod L} {n₁ n₂ r : ℕ}

theorem box_mono {m₁ m₂ : ℕ} (h₁ : n₁ ≤ m₁) (h₂ : n₂ ≤ m₂) : box a b n₁ n₂ ⊆ box a b m₁ m₂ :=
  fun x hx => by
    obtain ⟨i, hi, j, hj, e⟩ := mem_box.mp hx
    exact mem_box.mpr ⟨i, hi.trans_le h₁, j, hj.trans_le h₂, e⟩

/-- Sides longer than `L` may be replaced by `L`. -/
theorem box_min [NeZero L] (a b : ZMod L) (n₁ n₂ : ℕ) :
    box a b (min n₁ L) (min n₂ L) = box a b n₁ n₂ := by
  refine subset_antisymm (box_mono (min_le_left _ _) (min_le_left _ _)) fun x hx => ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  have hL := NeZero.pos L
  exact mem_box.mpr ⟨i % L, lt_min ((Nat.mod_le i L).trans_lt hi) (Nat.mod_lt i hL), j % L,
    lt_min ((Nat.mod_le j L).trans_lt hj) (Nat.mod_lt j hL), by
      rw [ZMod.natCast_mod, ZMod.natCast_mod]⟩

/-- The points at distance at most `r` from a segment form a segment. -/
theorem TorusGeometry.exists_lt_enlarge {a z : ZMod L} {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (∃ i < m + 2 * r, a - (r : ZMod L) + (i : ZMod L) = z) ↔
      ∃ j < m, cyc (z - (a + (j : ZMod L))) ≤ r := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    -- the nearest point of the segment
    obtain ⟨j, hj⟩ : ∃ j, j = min (i - r) (m - 1) := ⟨_, rfl⟩
    have e : a - (r : ZMod L) + (i : ZMod L) - (a + (j : ZMod L)) = ((i - r - j : ℤ) : ZMod L) := by
      push_cast
      ring
    refine ⟨j, by omega, ?_⟩
    rw [e]
    exact (cyc_intCast_le _).trans (by omega)
  · rintro ⟨j, hj, h⟩
    rw [cyc] at h
    refine ⟨(j + r + (z - (a + (j : ZMod L))).valMinAbs).toNat, by omega, ?_⟩
    have e : (((j + r + (z - (a + (j : ZMod L))).valMinAbs).toNat : ℤ) : ZMod L) =
        j + r + (z - (a + (j : ZMod L))) := by
      rw [Int.toNat_of_nonneg (by omega), Int.cast_add, ZMod.coe_valMinAbs]
      push_cast
      ring
    rw [Int.cast_natCast] at e
    rw [e]
    ring

/-- The sites whose coordinates are within `r` of a box form a box. -/
theorem mem_box_enlarge (h₁ : 0 < n₁) (h₂ : 0 < n₂) {z : Site L} :
    z ∈ box (a - (r : ZMod L)) (b - (r : ZMod L)) (n₁ + 2 * r) (n₂ + 2 * r) ↔
      ∃ y ∈ box a b n₁ n₂, supDist z y ≤ r := by
  have e₁ := TorusGeometry.exists_lt_enlarge (a := a) (z := z.1) h₁ r
  have e₂ := TorusGeometry.exists_lt_enlarge (a := b) (z := z.2) h₂ r
  rw [mem_box]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    obtain ⟨i', hi', h₃⟩ := e₁.mp ⟨i, hi, congrArg Prod.fst h⟩
    obtain ⟨j', hj', h₄⟩ := e₂.mp ⟨j, hj, congrArg Prod.snd h⟩
    exact ⟨_, mem_box.mpr ⟨i', hi', j', hj', rfl⟩, max_le h₃ h₄⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨i', hi', j', hj', rfl⟩ := mem_box.mp hy
    obtain ⟨i, hi, h₃⟩ := e₁.mpr ⟨i', hi', (le_max_left _ _).trans h⟩
    obtain ⟨j, hj, h₄⟩ := e₂.mpr ⟨j', hj', (le_max_right _ _).trans h⟩
    exact ⟨i, hi, j, hj, Prod.ext h₃ h₄⟩

theorem box_diamLE (a b : ZMod L) (n₁ n₂ : ℕ) : DiamLE (box a b n₁ n₂) (n₁ + n₂ - 2) := by
  intro x hx y hy
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hx
  obtain ⟨i', hi', j', hj', rfl⟩ := mem_box.mp hy
  have h₁ : cyc (a + (i : ZMod L) - (a + (i' : ZMod L))) ≤ ((i : ℤ) - i').natAbs := by
    rw [add_sub_add_left_eq_sub]
    exact_mod_cast cyc_intCast_le (L := L) ((i : ℤ) - i')
  have h₂ : cyc (b + (j : ZMod L) - (b + (j' : ZMod L))) ≤ ((j : ℤ) - j').natAbs := by
    rw [add_sub_add_left_eq_sub]
    exact_mod_cast cyc_intCast_le (L := L) ((j : ℤ) - j')
  rw [Site.dist]
  dsimp only
  omega

/-- `Z` is a box with sides between `1` and `r` that fits in the torus. -/
def BoxLE {L : ℕ} (Z : Finset (Site L)) (r : ℕ) : Prop :=
  ∃ (a b : ZMod L) (n₁ n₂ : ℕ), (0 < n₁ ∧ n₁ ≤ r ∧ n₁ ≤ L) ∧ (0 < n₂ ∧ n₂ ≤ r ∧ n₂ ≤ L) ∧
    Z = box a b n₁ n₂

end Boxes

namespace BoxLE
variable {Z : Finset (Site L)} {r s : ℕ}

theorem mono (h : BoxLE Z r) (hrs : r ≤ s) : BoxLE Z s := by
  obtain ⟨a, b, n₁, n₂, ⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, e⟩ := h
  exact ⟨a, b, n₁, n₂, ⟨h₁, h₂.trans hrs, h₃⟩, ⟨h₄, h₅.trans hrs, h₆⟩, e⟩

theorem nonempty (h : BoxLE Z r) : Z.Nonempty := by
  obtain ⟨a, b, n₁, n₂, ⟨h₁, -⟩, ⟨h₂, -⟩, rfl⟩ := h
  exact ⟨_, mem_box.mpr ⟨0, h₁, 0, h₂, rfl⟩⟩

theorem card_le (h : BoxLE Z r) : #Z ≤ r ^ 2 := by
  obtain ⟨a, b, n₁, n₂, ⟨-, h₂, h₃⟩, ⟨-, h₅, h₆⟩, rfl⟩ := h
  rw [card_box h₃ h₆, sq]
  exact Nat.mul_le_mul h₂ h₅

theorem diamLE (h : BoxLE Z r) : DiamLE Z (2 * r) := by
  obtain ⟨a, b, n₁, n₂, ⟨-, h₂, -⟩, ⟨-, h₅, -⟩, rfl⟩ := h
  exact fun x hx y hy => (box_diamLE a b n₁ n₂ x hx y hy).trans (by omega)

/-- Sides longer than `L` are cut to `L`. -/
theorem of_box [NeZero L] (a b : ZMod L) {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (h₁' : n₁ ≤ r)
    (h₂' : n₂ ≤ r) : BoxLE (box a b n₁ n₂) r :=
  ⟨a, b, min n₁ L, min n₂ L, ⟨lt_min h₁ (NeZero.pos L), (min_le_left _ _).trans h₁', min_le_right _ _⟩,
    ⟨lt_min h₂ (NeZero.pos L), (min_le_left _ _).trans h₂', min_le_right _ _⟩, (box_min a b n₁ n₂).symm⟩

/-- The whole torus is a box. -/
theorem univ [NeZero L] : BoxLE (univ : Finset (Site L)) L :=
  ⟨0, 0, L, L, ⟨NeZero.pos L, le_rfl, le_rfl⟩, ⟨NeZero.pos L, le_rfl, le_rfl⟩, box_eq_univ.symm⟩

end BoxLE

/-! ### Sets of bounded diameter -/

section Sets
variable {Z Z' : Finset (Site L)} {r s d : ℕ}

theorem DiamLE.mono (h : DiamLE Z r) (hrs : r ≤ s) : DiamLE Z s :=
  fun x hx y hy => (h x hx y hy).trans hrs

theorem DiamLE.subset (h : DiamLE Z r) (hZ : Z' ⊆ Z) : DiamLE Z' r :=
  fun x hx y hy => h x (hZ hx) y (hZ hy)

theorem diamLE_empty (r : ℕ) : DiamLE (∅ : Finset (Site L)) r :=
  fun x hx => absurd hx (notMem_empty x)

variable [NeZero L]

/-- The whole torus has diameter at most `L`. -/
theorem diamLE_self (Z : Finset (Site L)) : DiamLE Z L := fun x _ y _ => Site.dist_le x y

/-- A set of diameter `d` lies in a box of side `2 d + 1`. -/
theorem DiamLE.exists_box (h : DiamLE Z d) : ∃ Z', BoxLE Z' (2 * d + 1) ∧ Z ⊆ Z' := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨_, .of_box 0 0 one_pos one_pos (by omega) (by omega), empty_subset _⟩
  refine ⟨box (z.1 - (d : ZMod L)) (z.2 - (d : ZMod L)) (1 + 2 * d) (1 + 2 * d),
    .of_box _ _ (by omega) (by omega) (by omega) (by omega), fun x hx => ?_⟩
  exact (mem_box_enlarge one_pos one_pos).mpr ⟨z, mem_box.mpr ⟨0, one_pos, 0, one_pos, by simp⟩,
    (supDist_le_dist x z).trans (h x hx z hz)⟩

/-- The sites at distance at most `r` from `Z`. -/
def thicken (Z : Finset (Site L)) (r : ℕ) : Finset (Site L) := {x | ∃ z ∈ Z, Site.dist x z ≤ r}

theorem mem_thicken {x : Site L} : x ∈ thicken Z r ↔ ∃ z ∈ Z, Site.dist x z ≤ r := mem_filter_univ x

theorem subset_thicken (Z : Finset (Site L)) (r : ℕ) : Z ⊆ thicken Z r := fun x hx =>
  mem_thicken.mpr ⟨x, hx, (Site.dist_self x).trans_le (Nat.zero_le r)⟩

theorem thicken_empty (r : ℕ) : thicken (∅ : Finset (Site L)) r = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨z, hz, -⟩ := mem_thicken.mp hx
    exact notMem_empty z hz

theorem thicken_mono (hZ : Z ⊆ Z') (hrs : r ≤ s) : thicken Z r ⊆ thicken Z' s := fun x hx => by
  obtain ⟨z, hz, h⟩ := mem_thicken.mp hx
  exact mem_thicken.mpr ⟨z, hZ hz, h.trans hrs⟩

theorem thicken_thicken_subset (Z : Finset (Site L)) (r s : ℕ) :
    thicken (thicken Z r) s ⊆ thicken Z (r + s) := fun x hx => by
  obtain ⟨y, hy, h₁⟩ := mem_thicken.mp hx
  obtain ⟨z, hz, h₂⟩ := mem_thicken.mp hy
  have h₃ := Site.dist_triangle x y z
  exact mem_thicken.mpr ⟨z, hz, by omega⟩

/-- A set of diameter `d` that meets `Z` lies in the `d`-neighborhood of `Z`. -/
theorem DiamLE.subset_thicken (h : DiamLE Z' d) (hZ : ¬ Disjoint Z' Z) : Z' ⊆ thicken Z d := by
  obtain ⟨z, hz', hz⟩ := not_disjoint_iff.mp hZ
  exact fun x hx => mem_thicken.mpr ⟨z, hz, h x hx z hz'⟩

theorem DiamLE.thicken (h : DiamLE Z d) (r : ℕ) : DiamLE (thicken Z r) (d + 2 * r) :=
  fun x hx y hy => by
    obtain ⟨x', hx', h₁⟩ := mem_thicken.mp hx
    obtain ⟨y', hy', h₂⟩ := mem_thicken.mp hy
    have h₃ := h x' hx' y' hy'
    have h₄ := Site.dist_triangle x x' y
    have h₅ := Site.dist_triangle x' y' y
    rw [Site.dist_comm y' y] at h₅
    omega

/-- The `r`-neighborhood of a box lies in a box with sides longer by `2 r`. -/
theorem BoxLE.exists_thicken (h : BoxLE Z s) (r : ℕ) :
    ∃ Z', BoxLE Z' (s + 2 * r) ∧ GibbsDepth.thicken Z r ⊆ Z' := by
  obtain ⟨a, b, n₁, n₂, ⟨h₁, h₂, -⟩, ⟨h₃, h₄, -⟩, rfl⟩ := h
  refine ⟨_, .of_box (a - (r : ZMod L)) (b - (r : ZMod L)) (n₁ := n₁ + 2 * r) (n₂ := n₂ + 2 * r)
    (by omega) (by omega) (by omega) (by omega), fun x hx => ?_⟩
  obtain ⟨z, hz, h⟩ := mem_thicken.mp hx
  exact (mem_box_enlarge h₁ h₃).mpr ⟨z, hz, (supDist_le_dist x z).trans h⟩

/-- Sets at distance more than `2 r` have disjoint `r`-neighborhoods. -/
theorem disjoint_thicken (h : ∀ z ∈ Z, ∀ z' ∈ Z', 2 * r < Site.dist z z') :
    Disjoint (thicken Z r) (thicken Z' r) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx
  obtain ⟨z', hz', h₂⟩ := mem_thicken.mp hx'
  have h₃ := h z hz z' hz'
  have h₄ := Site.dist_triangle z x z'
  rw [Site.dist_comm z x] at h₄
  omega

theorem card_thicken_le (Z : Finset (Site L)) (r : ℕ) : #(thicken Z r) ≤ #Z * (2 * r + 1) ^ 2 := by
  have h : thicken Z r ⊆ Z.biUnion fun z => {y | Site.dist z y ≤ r} := fun x hx => by
    obtain ⟨z, hz, h⟩ := mem_thicken.mp hx
    exact mem_biUnion.mpr ⟨z, hz, (mem_filter_univ x).mpr (by rwa [Site.dist_comm])⟩
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ fun z _ => Site.card_ball_le z r)

end Sets

/-! ### Arcs -/

/-- Cut the cycle of length `L` into `n` arcs at the integer parts of the multiples of `L / n`.
This is the index of the arc that contains `x`. -/
def arcIdx {L : ℕ} (n : ℕ) (x : ZMod L) : ℕ := ((x.val + 1) * n - 1) / L

/-- The first point of arc `k`. -/
def arcStart (L n k : ℕ) : ℕ := k * L / n

/-- The number of points of arc `k`. -/
def arcLen (L n k : ℕ) : ℕ := (k + 1) * L / n - k * L / n

/-- The cyclic distance of two arc indices. -/
def arcDist (n k k' : ℕ) : ℕ := cyc ((k : ZMod n) - (k' : ZMod n))

variable {n j k k' : ℕ}

theorem arcStart_zero (L n : ℕ) : arcStart L n 0 = 0 := by simp [arcStart]

theorem arcStart_self (hn : 1 ≤ n) (L : ℕ) : arcStart L n n = L := Nat.mul_div_cancel_left L hn

theorem arcStart_mono (L n : ℕ) (h : k ≤ k') : arcStart L n k ≤ arcStart L n k' :=
  Nat.div_le_div_right (Nat.mul_le_mul_right L h)

theorem arcStart_add_arcLen (L n k : ℕ) : arcStart L n k + arcLen L n k = arcStart L n (k + 1) :=
  Nat.add_sub_of_le (arcStart_mono L n (Nat.le_succ k))

/-- `m` consecutive arcs have at least `m ⌊L / n⌋` points. -/
theorem arcStart_add_ge (L n k m : ℕ) : arcStart L n k + m * (L / n) ≤ arcStart L n (k + m) := by
  rw [arcStart, arcStart, add_mul]
  exact (Nat.add_le_add_left (Nat.mul_div_le_mul_div_assoc m L n) _).trans
    (Nat.add_div_le_add_div _ _ _)

/-- `m` consecutive arcs have at most `m (⌊L / n⌋ + 1)` points. -/
theorem arcStart_add_le (hn : 1 ≤ n) (L k m : ℕ) :
    arcStart L n (k + m) ≤ arcStart L n k + m * (L / n + 1) := by
  have h₁ := Nat.lt_div_mul_add (a := k * L) (b := n) hn
  have h₂ := Nat.lt_div_mul_add (a := L) (b := n) hn
  have h₃ : m * L ≤ m * (L / n * n + n) := Nat.mul_le_mul_left m h₂.le
  rw [arcStart, arcStart, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn]
  nlinarith

theorem le_arcLen (L n k : ℕ) : L / n ≤ arcLen L n k := by
  have h₁ := arcStart_add_ge L n k 1
  have h₂ := arcStart_add_arcLen L n k
  omega

theorem arcLen_le (hn : 1 ≤ n) (L k : ℕ) : arcLen L n k ≤ L / n + 1 := by
  have h₁ := arcStart_add_le hn L k 1
  have h₂ := arcStart_add_arcLen L n k
  omega

theorem arcLen_le_self (hn : 1 ≤ n) (hk : k < n) : arcLen L n k ≤ L := by
  have h₁ := arcStart_add_arcLen L n k
  have h₂ : arcStart L n (k + 1) ≤ L := (arcStart_mono L n hk).trans_eq (arcStart_self hn L)
  omega

/-- The boundaries of the coarse partition are boundaries of the fine one. -/
theorem arcStart_mul_mul {M : ℕ} (hM : 1 ≤ M) (L n k : ℕ) :
    arcStart L (n * M) (k * M) = arcStart L n k := by
  rw [arcStart, arcStart, mul_right_comm, Nat.mul_div_mul_right _ _ hM]

/-- Arc indices are monotone in the residue. -/
theorem arcIdx_mono (n : ℕ) {x y : ZMod L} (h : x.val ≤ y.val) : arcIdx n x ≤ arcIdx n y :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right n (Nat.succ_le_succ h)) 1)

/-- **Nesting.** The partition into `n * M` arcs refines the partition into `n` arcs. -/
theorem arcIdx_mul_div {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (x : ZMod L) :
    arcIdx (n * M) x / M = arcIdx n x := by
  rw [arcIdx, arcIdx, Nat.div_div_eq_div_mul, mul_comm L M, ← Nat.div_div_eq_div_mul, ← mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos ((x.val + 1) * n) with h | h
  · rw [h, zero_mul, Nat.zero_sub, Nat.zero_div]
  · rw [Nat.div_eq_iff hM, Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right M h
    omega

theorem arcDist_self (n k : ℕ) : arcDist n k k = 0 := by rw [arcDist, sub_self, cyc_zero]

theorem arcDist_comm (n k k' : ℕ) : arcDist n k k' = arcDist n k' k := cyc_sub_comm _ _

theorem arcDist_triangle (n k₁ k₂ k₃ : ℕ) :
    arcDist n k₁ k₃ ≤ arcDist n k₁ k₂ + arcDist n k₂ k₃ := cyc_sub_le _ _ _

/-- The cyclic distance of two indices is the length of the shorter way around. -/
theorem arcDist_of_le (h : k' ≤ k) (hk : k < n) :
    arcDist n k k' = min (k - k') (n - (k - k')) := by
  haveI : NeZero n := ⟨by omega⟩
  have h₁ : (k : ZMod n).val = k := ZMod.val_natCast_of_lt hk
  have h₂ : (k' : ZMod n).val = k' := ZMod.val_natCast_of_lt (h.trans_lt hk)
  rw [arcDist, cyc_sub_of_le (by rwa [h₁, h₂]), h₁, h₂]

theorem arcDist_eq_zero (hk : k < n) (hk' : k' < n) : arcDist n k k' = 0 ↔ k = k' := by
  constructor
  · intro h
    rcases le_total k' k with hle | hle
    · rw [arcDist_of_le hle hk] at h; omega
    · rw [arcDist_comm, arcDist_of_le hle hk'] at h; omega
  · rintro rfl; exact arcDist_self n k

/-- Equal or cyclically adjacent arcs. -/
theorem arcDist_le_one_iff (hk : k < n) (hk' : k' < n) : arcDist n k k' ≤ 1 ↔
    k = k' ∨ k' = k + 1 ∨ k = k' + 1 ∨ (k = 0 ∧ k' + 1 = n) ∨ (k' = 0 ∧ k + 1 = n) := by
  rcases le_total k' k with hle | hle
  · rw [arcDist_of_le hle hk]; omega
  · rw [arcDist_comm, arcDist_of_le hle hk']; omega

/-- At most `2 t + 1` arcs are at cyclic distance at most `t` from a given one. -/
theorem card_arcDist_le (hn : 1 ≤ n) (k₀ t : ℕ) :
    #{k ∈ range n | arcDist n k₀ k ≤ t} ≤ 2 * t + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  refine (card_le_card_of_injOn (fun k : ℕ => (k : ZMod n)) (fun k hk => ?_) ?_).trans
    (card_cyc_le (k₀ : ZMod n) t)
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
  · intro k hk k' hk' h
    exact CircAux.natCast_inj_of_lt (mem_range.mp (mem_filter.mp hk).1)
      (mem_range.mp (mem_filter.mp hk').1) h

/-- For `m w ≤ L` there is a multiple `n` of `m` such that `n` arcs have lengths in `[w, 2w]`. -/
theorem exists_arc_number_dvd {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) (h : m * w ≤ L) :
    ∃ n, m ∣ n ∧ 1 ≤ n ∧ n ≤ L ∧ w ≤ L / n ∧ L / n + 1 ≤ 2 * w := by
  have hmw : 0 < m * w := Nat.mul_pos hm hw
  have hk : 1 ≤ L / (m * w) := Nat.div_pos h hmw
  have h₁ : L / (m * w) * (m * w) ≤ L := Nat.div_mul_le_self _ _
  have h₂ := Nat.lt_div_mul_add (a := L) hmw
  generalize L / (m * w) = k at *
  have hn : 1 ≤ m * k := Nat.mul_pos hm hk
  have h₃ : w * (m * k) = k * (m * w) := by ring
  have h₄ : m * w ≤ k * (m * w) := Nat.le_mul_of_pos_left _ hk
  refine ⟨m * k, dvd_mul_right m k, hn, (Nat.le_mul_of_pos_left _ hw).trans (h₃.trans_le h₁),
    (Nat.le_div_iff_mul_le hn).mpr (h₃.trans_le h₁), (Nat.div_lt_iff_lt_mul hn).mpr ?_⟩
  rw [mul_assoc, h₃]
  omega

/-- For `1 ≤ w ≤ L` there is a number `n` of arcs whose lengths all lie in `[w, 2w]`. -/
theorem exists_arc_number {w : ℕ} (hw : 1 ≤ w) (h : w ≤ L) :
    ∃ n, 1 ≤ n ∧ n ≤ L ∧ w ≤ L / n ∧ L / n + 1 ≤ 2 * w := by
  obtain ⟨n, -, hn⟩ := exists_arc_number_dvd (L := L) le_rfl hw (by rwa [one_mul])
  exact ⟨n, hn⟩

variable [NeZero L]

/-- Arc `k` consists of the residues `v` with `⌊k L / n⌋ ≤ v < ⌊(k + 1) L / n⌋`. -/
theorem arcIdx_eq_iff (hn : 1 ≤ n) {x : ZMod L} :
    arcIdx n x = k ↔ arcStart L n k ≤ x.val ∧ x.val < arcStart L n (k + 1) := by
  have hL : 0 < L := NeZero.pos L
  have h₁ : 1 ≤ (x.val + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
  have h₂ : k * L / n ≤ x.val ↔ k * L < (x.val + 1) * n := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn]
  have h₃ : x.val < (k + 1) * L / n ↔ (x.val + 1) * n ≤ (k + 1) * L := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hn]
  rw [arcStart, arcStart, h₂, h₃, arcIdx, Nat.div_eq_iff hL, add_mul k 1 L, one_mul]
  omega

theorem arcStart_le (hn : 1 ≤ n) (x : ZMod L) : arcStart L n (arcIdx n x) ≤ x.val :=
  ((arcIdx_eq_iff hn).mp rfl).1

theorem lt_arcStart (hn : 1 ≤ n) (x : ZMod L) : x.val < arcStart L n (arcIdx n x + 1) :=
  ((arcIdx_eq_iff hn).mp rfl).2

theorem arcIdx_lt (hn : 1 ≤ n) (x : ZMod L) : arcIdx n x < n := by
  have h₁ : 1 ≤ (x.val + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
  have h₂ : (x.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n (ZMod.val_lt x)
  rw [arcIdx, Nat.div_lt_iff_lt_mul (NeZero.pos L), mul_comm n L]
  omega

/-- Arc `k` is `{a, a + 1, …, a + len - 1}` with `a = arcStart L n k` and `len = arcLen L n k`. -/
theorem arcIdx_eq_iff_exists (hn : 1 ≤ n) (hk : k < n) {x : ZMod L} :
    arcIdx n x = k ↔ ∃ i < arcLen L n k, (arcStart L n k : ZMod L) + (i : ZMod L) = x := by
  have h₀ := arcStart_add_arcLen L n k
  rw [arcIdx_eq_iff hn]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨x.val - arcStart L n k, by omega, ?_⟩
    rw [← Nat.cast_add, Nat.add_sub_cancel' h₁, ZMod.natCast_zmod_val]
  · rintro ⟨i, hi, rfl⟩
    have h₁ : arcStart L n (k + 1) ≤ L := (arcStart_mono L n hk).trans_eq (arcStart_self hn L)
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- No arc is empty if `n ≤ L`. -/
theorem exists_arcIdx_eq (hn : 1 ≤ n) (hnL : n ≤ L) (hk : k < n) : ∃ x : ZMod L, arcIdx n x = k :=
  ⟨_, (arcIdx_eq_iff_exists hn hk).mpr
    ⟨0, (Nat.div_pos hnL hn).trans_le (le_arcLen L n k), rfl⟩⟩

/-- Points whose arcs are at cyclic distance more than `j` are farther apart than `j ⌊L / n⌋`. -/
theorem mul_lt_cyc_of_lt_arcDist (hn : 1 ≤ n) {x y : ZMod L}
    (h : j < arcDist n (arcIdx n x) (arcIdx n y)) : j * (L / n) < cyc (x - y) := by
  wlog hyx : y.val ≤ x.val generalizing x y
  · rw [cyc_sub_comm]
    exact this (by rwa [arcDist_comm]) (le_of_not_ge hyx)
  have hk := arcIdx_mono n hyx
  have hkn := arcIdx_lt hn x
  have hx₁ := arcStart_le hn x
  have hx₂ := lt_arcStart hn x
  have hy₁ := arcStart_le hn y
  have hy₂ := lt_arcStart hn y
  have hxL := ZMod.val_lt x
  rw [arcDist_of_le hk hkn, lt_min_iff] at h
  rw [cyc_sub_of_le hyx, lt_min_iff]
  generalize arcIdx n x = k at *
  generalize arcIdx n y = k' at *
  constructor
  · have h₁ := arcStart_add_ge L n (k' + 1) (k - k' - 1)
    rw [show k' + 1 + (k - k' - 1) = k by omega] at h₁
    have h₂ : j * (L / n) ≤ (k - k' - 1) * (L / n) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have h₁ := arcStart_add_ge L n (k + 1) (n - (k + 1))
    rw [show k + 1 + (n - (k + 1)) = n by omega, arcStart_self hn] at h₁
    have h₂ := arcStart_add_ge L n 0 k'
    rw [arcStart_zero, zero_add, zero_add] at h₂
    have h₃ : j * (L / n) ≤ (n - (k + 1) + k') * (L / n) := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at h₃
    omega

/-- Points at distance at most `j ⌊L / n⌋` have arcs at cyclic distance at most `j`. -/
theorem arcDist_le_of_cyc_le (hn : 1 ≤ n) {x y : ZMod L} (h : cyc (x - y) ≤ j * (L / n)) :
    arcDist n (arcIdx n x) (arcIdx n y) ≤ j :=
  not_lt.mp fun h' => absurd (mul_lt_cyc_of_lt_arcDist hn h') (not_lt.mpr h)

/-- Points whose arcs are neither equal nor cyclically adjacent are farther apart than `⌊L / n⌋`. -/
theorem lt_cyc_of_not_adjacent (hn : 1 ≤ n) {x y : ZMod L}
    (h : 2 ≤ arcDist n (arcIdx n x) (arcIdx n y)) : L / n < cyc (x - y) := by
  simpa using mul_lt_cyc_of_lt_arcDist (j := 1) hn h

/-- Points whose arcs are at cyclic distance at most `j` are closer than `(j + 1) (⌊L / n⌋ + 1)`. -/
theorem cyc_lt_of_arcDist_le (hn : 1 ≤ n) {x y : ZMod L}
    (h : arcDist n (arcIdx n x) (arcIdx n y) ≤ j) : cyc (x - y) < (j + 1) * (L / n + 1) := by
  wlog hyx : y.val ≤ x.val generalizing x y
  · rw [cyc_sub_comm]
    exact this (by rwa [arcDist_comm]) (le_of_not_ge hyx)
  have hk := arcIdx_mono n hyx
  have hkn := arcIdx_lt hn x
  have hx₁ := arcStart_le hn x
  have hx₂ := lt_arcStart hn x
  have hy₁ := arcStart_le hn y
  have hy₂ := lt_arcStart hn y
  have hxL := ZMod.val_lt x
  rw [arcDist_of_le hk hkn, min_le_iff] at h
  rw [cyc_sub_of_le hyx, min_lt_iff]
  generalize arcIdx n x = k at *
  generalize arcIdx n y = k' at *
  rcases h with h | h
  · left
    have h₁ := arcStart_add_le hn L k' (k + 1 - k')
    rw [show k' + (k + 1 - k') = k + 1 by omega] at h₁
    have h₂ : (k + 1 - k') * (L / n + 1) ≤ (j + 1) * (L / n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · right
    have h₁ := arcStart_add_le hn L k (n - k)
    rw [show k + (n - k) = n by omega, arcStart_self hn] at h₁
    have h₂ := arcStart_add_le hn L 0 (k' + 1)
    rw [arcStart_zero, zero_add, zero_add] at h₂
    have h₃ : (n - k + (k' + 1)) * (L / n + 1) ≤ (j + 1) * (L / n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul (n - k)] at h₃
    omega

/-- Two points of one arc have distance at most `⌊L / n⌋`. -/
theorem cyc_le_of_arcIdx_eq (hn : 1 ≤ n) {x y : ZMod L} (h : arcIdx n x = arcIdx n y) :
    cyc (x - y) ≤ L / n := by
  have := cyc_lt_of_arcDist_le (j := 0) hn (x := x) (y := y) (by rw [h, arcDist_self])
  omega

/-! ### Tiles -/

/-- The index of the tile that contains `x`, if both axes are cut into `n` arcs. -/
def tileIdx {L : ℕ} (n : ℕ) (x : Site L) : ℕ × ℕ := (arcIdx n x.1, arcIdx n x.2)

/-- The indices of the tiles. -/
def tileIndices (n : ℕ) : Finset (ℕ × ℕ) := range n ×ˢ range n

/-- The tile with index `k`. -/
def tile (L : ℕ) [NeZero L] (n : ℕ) (k : ℕ × ℕ) : Finset (Site L) := {x | tileIdx n x = k}

section Tiles
variable {k k' : ℕ × ℕ}

theorem mem_tile {x : Site L} : x ∈ tile L n k ↔ tileIdx n x = k := mem_filter_univ x

theorem mem_tile_self (n : ℕ) (x : Site L) : x ∈ tile L n (tileIdx n x) := mem_tile.mpr rfl

omit [NeZero L] in
theorem mem_tileIndices : k ∈ tileIndices n ↔ k.1 < n ∧ k.2 < n := by
  rw [tileIndices, mem_product, mem_range, mem_range]

omit [NeZero L] in
theorem card_tileIndices (n : ℕ) : #(tileIndices n) = n ^ 2 := by
  rw [tileIndices, card_product, card_range, sq]

theorem tileIdx_mem (hn : 1 ≤ n) (x : Site L) : tileIdx n x ∈ tileIndices n :=
  mem_tileIndices.mpr ⟨arcIdx_lt hn x.1, arcIdx_lt hn x.2⟩

/-- A tile is a box. By `le_arcLen` and `arcLen_le` its sides are `⌊L / n⌋` or `⌊L / n⌋ + 1`. -/
theorem tile_eq_box (hn : 1 ≤ n) (hk : k ∈ tileIndices n) :
    tile L n k = box (arcStart L n k.1 : ZMod L) (arcStart L n k.2 : ZMod L)
      (arcLen L n k.1) (arcLen L n k.2) := by
  obtain ⟨h₁, h₂⟩ := mem_tileIndices.mp hk
  ext x
  rw [mem_tile, tileIdx, Prod.ext_iff, arcIdx_eq_iff_exists hn h₁, arcIdx_eq_iff_exists hn h₂,
    mem_box]
  constructor
  · rintro ⟨⟨i, hi, e₁⟩, j, hj, e₂⟩
    exact ⟨i, hi, j, hj, Prod.ext e₁ e₂⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩

theorem tile_boxLE (hn : 1 ≤ n) (hnL : n ≤ L) (hk : k ∈ tileIndices n) :
    BoxLE (tile L n k) (L / n + 1) := by
  have h (i : ℕ) : 0 < arcLen L n i := (Nat.div_pos hnL hn).trans_le (le_arcLen L n i)
  obtain ⟨h₁, h₂⟩ := mem_tileIndices.mp hk
  exact ⟨_, _, _, _, ⟨h _, arcLen_le hn _ _, arcLen_le_self hn h₁⟩,
    ⟨h _, arcLen_le hn _ _, arcLen_le_self hn h₂⟩, tile_eq_box hn hk⟩

theorem tile_eq_empty (hn : 1 ≤ n) (hk : k ∉ tileIndices n) : tile L n k = ∅ :=
  eq_empty_of_forall_notMem fun x hx => hk (mem_tile.mp hx ▸ tileIdx_mem hn x)

theorem card_tile (hn : 1 ≤ n) (hk : k ∈ tileIndices n) :
    #(tile L n k) = arcLen L n k.1 * arcLen L n k.2 := by
  obtain ⟨h₁, h₂⟩ := mem_tileIndices.mp hk
  rw [tile_eq_box hn hk, card_box (arcLen_le_self hn h₁) (arcLen_le_self hn h₂)]

theorem le_card_tile (hn : 1 ≤ n) (hk : k ∈ tileIndices n) : (L / n) ^ 2 ≤ #(tile L n k) := by
  rw [card_tile hn hk, sq]
  exact Nat.mul_le_mul (le_arcLen _ _ _) (le_arcLen _ _ _)

theorem card_tile_le (hn : 1 ≤ n) (k : ℕ × ℕ) : #(tile L n k) ≤ (L / n + 1) ^ 2 := by
  by_cases hk : k ∈ tileIndices n
  · rw [card_tile hn hk, sq]
    exact Nat.mul_le_mul (arcLen_le hn _ _) (arcLen_le hn _ _)
  · rw [tile_eq_empty hn hk, card_empty]
    exact Nat.zero_le _

theorem tile_nonempty (hn : 1 ≤ n) (hnL : n ≤ L) (hk : k ∈ tileIndices n) : (tile L n k).Nonempty :=
  card_pos.mp ((Nat.pow_pos (Nat.div_pos hnL hn)).trans_le (le_card_tile hn hk))

theorem disjoint_tile (h : k ≠ k') : Disjoint (tile L n k) (tile L n k') :=
  disjoint_left.mpr fun _ hx hx' => h ((mem_tile.mp hx).symm.trans (mem_tile.mp hx'))

theorem pairwiseDisjoint_tile (S : Set (ℕ × ℕ)) : S.PairwiseDisjoint (tile L n) :=
  fun _ _ _ _ h => disjoint_tile h

/-- The tiles cover the torus. -/
theorem biUnion_tile (hn : 1 ≤ n) : (tileIndices n).biUnion (tile L n) = univ :=
  eq_univ_of_forall fun x => mem_biUnion.mpr ⟨_, tileIdx_mem hn x, mem_tile_self n x⟩

/-- A sum over the sites is a sum over the tiles. -/
theorem sum_tile {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n) (f : Site L → M) :
    ∑ k ∈ tileIndices n, ∑ x ∈ tile L n k, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun x _ => tileIdx_mem hn x) f

/-- A tile has diameter at most `2 ⌊L / n⌋`. -/
theorem tile_diamLE (hn : 1 ≤ n) (k : ℕ × ℕ) : DiamLE (tile L n k) (2 * (L / n)) :=
  fun x hx y hy => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp ((mem_tile.mp hx).trans (mem_tile.mp hy).symm)
    have := cyc_le_of_arcIdx_eq hn h₁
    have := cyc_le_of_arcIdx_eq hn h₂
    rw [Site.dist]
    omega

omit [NeZero L] in
/-- **Nesting of tiles.** -/
theorem tileIdx_mul_div {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (x : Site L) :
    ((tileIdx (n * M) x).1 / M, (tileIdx (n * M) x).2 / M) = tileIdx n x :=
  Prod.ext (arcIdx_mul_div hM n x.1) (arcIdx_mul_div hM n x.2)

theorem tile_subset_tile {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (k : ℕ × ℕ) :
    tile L (n * M) k ⊆ tile L n (k.1 / M, k.2 / M) := fun x hx => by
  rw [mem_tile] at hx ⊢
  rw [← tileIdx_mul_div hM, hx]

end Tiles

/-! ### Boundary strips -/

namespace TorusGeometry

theorem card_arc_le (hn : 1 ≤ n) (k : ℕ) : #({x | arcIdx n x = k} : Finset (ZMod L)) ≤ L / n + 1 := by
  refine (card_le_card_of_injOn ZMod.val (t := Ico (arcStart L n k) (arcStart L n (k + 1)))
    (fun x hx => ?_) (ZMod.val_injective L).injOn).trans ?_
  · exact mem_Ico.mpr ((arcIdx_eq_iff hn).mp ((mem_filter_univ x).mp hx))
  · rw [Nat.card_Ico]
    exact arcLen_le hn L k

/-- At most `2 r` points of an arc are within distance `r` of another arc. -/
theorem card_arc_boundary_le (hn : 1 ≤ n) (k r : ℕ) :
    #({x | arcIdx n x = k ∧ ∃ y, arcIdx n y ≠ k ∧ cyc (x - y) ≤ r} : Finset (ZMod L)) ≤ 2 * r := by
  set a := arcStart L n k with ha
  set b := arcStart L n (k + 1) with hb
  refine (card_le_card_of_injOn ZMod.val (t := Ico a (a + r) ∪ Ico (b - r) b)
    (fun x hx => ?_) (ZMod.val_injective L).injOn).trans ?_
  · obtain ⟨hx, y, hy, hxy⟩ := (mem_filter_univ x).mp hx
    have h₁ := (arcIdx_eq_iff hn).mp hx
    simp only [coe_union, coe_Ico, Set.mem_union, Set.mem_Ico]
    by_contra hcon
    refine hy ((arcIdx_eq_iff hn).mpr ?_)
    rw [cyc_sub_comm, cyc] at hxy
    have h₂ : (((x.val : ℤ) + (y - x).valMinAbs).toNat : ZMod L) = y := by
      have : (((((x.val : ℤ) + (y - x).valMinAbs).toNat : ℕ) : ℤ) : ZMod L) = y := by
        rw [Int.toNat_of_nonneg (by omega), Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast,
          ZMod.natCast_zmod_val, add_sub_cancel]
      rwa [Int.cast_natCast] at this
    have h₃ : b ≤ L := by
      have hk : k < n := hx ▸ arcIdx_lt hn x
      exact (arcStart_mono L n hk).trans_eq (arcStart_self hn L)
    rw [← h₂, ZMod.val_natCast_of_lt (by omega)]
    omega
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    omega

end TorusGeometry

/-- The sites of a tile within distance `r` of its complement form a strip of at most
`4 r (⌊L / n⌋ + 1)` sites. -/
theorem card_tile_boundary_le (hn : 1 ≤ n) (k : ℕ × ℕ) (r : ℕ) :
    #{x ∈ tile L n k | ∃ y ∉ tile L n k, Site.dist x y ≤ r} ≤ 4 * r * (L / n + 1) := by
  let arc (i : ℕ) : Finset (ZMod L) := {x | arcIdx n x = i}
  let bd (i : ℕ) : Finset (ZMod L) := {x | arcIdx n x = i ∧ ∃ y, arcIdx n y ≠ i ∧ cyc (x - y) ≤ r}
  have h : ({x ∈ tile L n k | ∃ y ∉ tile L n k, Site.dist x y ≤ r} : Finset (Site L)) ⊆
      bd k.1 ×ˢ arc k.2 ∪ arc k.1 ×ˢ bd k.2 := fun x hx => by
    obtain ⟨hx, y, hy, hxy⟩ := mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (mem_tile.mp hx)
    rw [mem_union, mem_product, mem_product]
    by_cases h₃ : arcIdx n y.1 = k.1
    · refine .inr ⟨(mem_filter_univ _).mpr h₁, (mem_filter_univ _).mpr ⟨h₂, y.2, fun h₄ => ?_,
        (Site.cyc_snd_le x y).trans hxy⟩⟩
      exact hy (mem_tile.mpr (Prod.ext h₃ h₄))
    · exact .inl ⟨(mem_filter_univ _).mpr ⟨h₁, y.1, h₃, (Site.cyc_fst_le x y).trans hxy⟩,
        (mem_filter_univ _).mpr h₂⟩
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product]
  calc _ ≤ 2 * r * (L / n + 1) + (L / n + 1) * (2 * r) :=
        Nat.add_le_add
          (Nat.mul_le_mul (TorusGeometry.card_arc_boundary_le hn _ r) (TorusGeometry.card_arc_le hn _))
          (Nat.mul_le_mul (TorusGeometry.card_arc_le hn _) (TorusGeometry.card_arc_boundary_le hn _ r))
    _ = 4 * r * (L / n + 1) := by ring

/-! ### The number of tiles near a set -/

namespace TorusGeometry

/-- The arc index on the integer line, before reduction modulo `n`. -/
def arcLine (L n : ℕ) (v : ℤ) : ℤ := ((v + 1) * n - 1) / L

theorem arcIdx_intCast (hn : 1 ≤ n) (v : ℤ) : (arcIdx n (v : ZMod L) : ℤ) = arcLine L n v % n := by
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h₁ : (((v : ZMod L).val : ℕ) : ℤ) = v % L := ZMod.val_intCast v
  have h₂ : 1 ≤ ((v : ZMod L).val + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn
  have h₃ : (arcIdx n (v : ZMod L) : ℤ) = ((v % L + 1) * n - 1) / L := by
    rw [arcIdx, Int.natCast_ediv, Nat.cast_sub h₂]
    push_cast
    rw [h₁]
  have h₄ : arcLine L n v = arcIdx n (v : ZMod L) + n * (v / L) := by
    rw [h₃, arcLine, ← Int.add_mul_ediv_left _ _ hL]
    congr 1
    conv_lhs => rw [← Int.emod_add_mul_ediv v L]
    ring
  rw [h₄, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)]
  exact_mod_cast arcIdx_lt hn _

/-- The arcs that meet a ball of radius `r` are among `⌊2 r n / L⌋ + 2` consecutive ones. -/
theorem card_arcIdx_ball_le (hn : 1 ≤ n) (x : ZMod L) (r : ℕ) :
    #(({y | cyc (x - y) ≤ r} : Finset (ZMod L)).image (arcIdx n)) ≤ 2 * r * n / L + 2 := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  set a := arcLine L n (x.val - r) with ha
  have h : (({y | cyc (x - y) ≤ r} : Finset (ZMod L)).image (arcIdx n)) ⊆
      (range (2 * r * n / L + 2)).image fun i : ℕ => ((a + i) % n).toNat := fun k hk => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
    have hy := (mem_filter_univ y).mp hy
    rw [cyc_sub_comm, cyc] at hy
    have hm : (((x.val : ℤ) + (y - x).valMinAbs : ℤ) : ZMod L) = y := by
      rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    generalize (y - x).valMinAbs = m at *
    have h₁ : a ≤ arcLine L n (x.val + m) := by
      refine Int.ediv_le_ediv hL (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ ?_) 1)
      · omega
      · exact Int.natCast_nonneg n
    have h₂ : arcLine L n (x.val + m) < a + (2 * r * n / L : ℕ) + 2 := by
      rw [arcLine, Int.ediv_lt_iff_lt_mul hL]
      have h₃ := Int.lt_ediv_add_one_mul_self (((x.val - r : ℤ) + 1) * n - 1) hL
      have h₄ := Int.lt_ediv_add_one_mul_self ((2 * r * n : ℕ) : ℤ) hL
      have h₅ : (m - r) * (n : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg n)
      rw [ha, arcLine, Int.natCast_ediv]
      push_cast at h₃ h₄ ⊢
      linarith
    refine mem_image.mpr ⟨(arcLine L n (x.val + m) - a).toNat, mem_range.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, ← arcIdx_intCast hn, hm, Int.toNat_natCast]
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_range]

end TorusGeometry

/-- A ball of radius `r` meets at most `(⌊2 r n / L⌋ + 2)²` tiles. -/
theorem card_tileIdx_ball_le (hn : 1 ≤ n) (x : Site L) (r : ℕ) :
    #(({y | Site.dist x y ≤ r} : Finset (Site L)).image (tileIdx n)) ≤ (2 * r * n / L + 2) ^ 2 := by
  have h : (({y | Site.dist x y ≤ r} : Finset (Site L)).image (tileIdx n)) ⊆
      (({y | cyc (x.1 - y) ≤ r} : Finset (ZMod L)).image (arcIdx n)) ×ˢ
        (({y | cyc (x.2 - y) ≤ r} : Finset (ZMod L)).image (arcIdx n)) := fun k hk => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
    have hy := (mem_filter_univ y).mp hy
    exact mem_product.mpr
      ⟨mem_image.mpr ⟨y.1, (mem_filter_univ _).mpr ((Site.cyc_fst_le x y).trans hy), rfl⟩,
        mem_image.mpr ⟨y.2, (mem_filter_univ _).mpr ((Site.cyc_snd_le x y).trans hy), rfl⟩⟩
  refine (card_le_card h).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (TorusGeometry.card_arcIdx_ball_le hn _ _)
    (TorusGeometry.card_arcIdx_ball_le hn _ _)

/-- A set of diameter less than half of the side `⌊L / n⌋` meets at most four tiles. -/
theorem card_tileIdx_le_four (hn : 1 ≤ n) {Z : Finset (Site L)} {d : ℕ} (hZ : DiamLE Z d)
    (hd : 2 * d < L / n) : #(Z.image (tileIdx n)) ≤ 4 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have h : Z ⊆ ({y | Site.dist z₀ y ≤ d} : Finset (Site L)) := fun x hx =>
    (mem_filter_univ x).mpr (hZ z₀ hz₀ x hx)
  have h₁ : 2 * d * n < L := by
    have := (Nat.le_div_iff_mul_le hn).mp (Nat.succ_le_of_lt hd)
    rw [Nat.succ_eq_add_one, add_mul] at this
    omega
  refine (card_le_card (image_subset_image h)).trans ((card_tileIdx_ball_le hn z₀ d).trans_eq ?_)
  rw [Nat.div_eq_of_lt h₁]
  rfl

/-- **Tiles near a set.** The `r`-neighborhood of a set of diameter at most `d` meets at most
`9 (1 + ⌊(r + d) / w⌋)²` tiles, for every `w` with `1 ≤ w ≤ L / n`. -/
theorem card_tileIdx_thicken_le (hn : 1 ≤ n) {w : ℕ} (hw : 1 ≤ w) (hwn : w ≤ L / n)
    {Z : Finset (Site L)} {d : ℕ} (hZ : DiamLE Z d) (r : ℕ) :
    #((thicken Z r).image (tileIdx n)) ≤ 9 * (1 + (r + d) / w) ^ 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · rw [thicken_empty, image_empty, card_empty]
    exact Nat.zero_le _
  have h : thicken Z r ⊆ ({y | Site.dist z₀ y ≤ r + d} : Finset (Site L)) := fun x hx => by
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx
    have h₂ := hZ z hz z₀ hz₀
    have h₃ := Site.dist_triangle x z z₀
    rw [mem_filter_univ, Site.dist_comm]
    omega
  have h₁ : 2 * (r + d) * n / L < 2 * ((r + d) / w) + 2 := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos L)]
    have h₂ := Nat.lt_div_mul_add (a := r + d) hw
    have h₃ : w * n ≤ L := (Nat.le_div_iff_mul_le hn).mp hwn
    calc 2 * (r + d) * n < 2 * ((r + d) / w * w + w) * n :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₂ two_pos) hn
      _ = (2 * ((r + d) / w) + 2) * (w * n) := by ring
      _ ≤ (2 * ((r + d) / w) + 2) * L := Nat.mul_le_mul_left _ h₃
  refine (card_le_card (image_subset_image h)).trans ((card_tileIdx_ball_le hn z₀ (r + d)).trans ?_)
  calc (2 * (r + d) * n / L + 2) ^ 2 ≤ (3 * (1 + (r + d) / w)) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
    _ = 9 * (1 + (r + d) / w) ^ 2 := by ring

/-- The same bound for the set of tiles that contain a site at distance at most `r` from `Z`. -/
theorem card_tiles_meeting_le (hn : 1 ≤ n) {w : ℕ} (hw : 1 ≤ w) (hwn : w ≤ L / n)
    {Z : Finset (Site L)} {d : ℕ} (hZ : DiamLE Z d) (r : ℕ) :
    #{k ∈ tileIndices n | ∃ x ∈ tile L n k, ∃ z ∈ Z, Site.dist x z ≤ r} ≤
      9 * (1 + (r + d) / w) ^ 2 := by
  refine (card_le_card fun k hk => ?_).trans (card_tileIdx_thicken_le hn hw hwn hZ r)
  obtain ⟨-, x, hx, h⟩ := mem_filter.mp hk
  exact mem_image.mpr ⟨x, mem_thicken.mpr h, mem_tile.mp hx⟩

/-! ### Colorings -/

/-- A coloring of `n` arcs around a cycle. Blocks of `j + 1` arcs use the first `j + 1` colors. The
remaining arcs, at most `j` of them, have colors of their own. -/
def arcColor (j n k : ℕ) : ℕ :=
  if k < n / (j + 1) * (j + 1) then k % (j + 1) else j + 1 + k % (j + 1)

omit [NeZero L] in
theorem arcColor_lt (j n k : ℕ) : arcColor j n k < 2 * (j + 1) := by
  have : k % (j + 1) < j + 1 := Nat.mod_lt k (Nat.succ_pos j)
  rw [arcColor]
  split_ifs <;> omega

omit [NeZero L] in
/-- Different arcs of one color are at cyclic distance more than `j`. -/
theorem lt_arcDist_of_arcColor (hk : k < n) (hk' : k' < n) (hne : k ≠ k')
    (h : arcColor j n k = arcColor j n k') : j < arcDist n k k' := by
  wlog hle : k' ≤ k generalizing k k'
  · rw [arcDist_comm]
    exact this hk' hk hne.symm h.symm (le_of_not_ge hle)
  have hm : k % (j + 1) < j + 1 := Nat.mod_lt k (Nat.succ_pos j)
  have hm' : k' % (j + 1) < j + 1 := Nat.mod_lt k' (Nat.succ_pos j)
  have hq := Nat.div_add_mod k (j + 1)
  have hq' := Nat.div_add_mod k' (j + 1)
  have hN : n < n / (j + 1) * (j + 1) + (j + 1) := Nat.lt_div_mul_add (Nat.succ_pos j)
  have hN' := Nat.div_mul_le_self n (j + 1)
  rw [arcDist_of_le hle hk, lt_min_iff]
  unfold arcColor at h
  rw [mul_comm (n / (j + 1))] at h hN hN'
  generalize n / (j + 1) = N at *
  generalize k / (j + 1) = a at *
  generalize k' / (j + 1) = a' at *
  generalize k % (j + 1) = c at *
  generalize k' % (j + 1) = c' at *
  -- equal remainders force at least one full block between the two arcs
  have key : c = c' → (j + 1) * a' + (j + 1) ≤ (j + 1) * a := fun hc => by
    have h₁ : a' < a := by
      by_contra hlt
      have := Nat.mul_le_mul_left (j + 1) (not_lt.mp hlt)
      omega
    exact Nat.mul_le_mul_left (j + 1) h₁
  split_ifs at h with h₁ h₂ h₂
  · have h₃ : a < N := by
      by_contra hlt
      have := Nat.mul_le_mul_left (j + 1) (not_lt.mp hlt)
      omega
    have h₄ : (j + 1) * a + (j + 1) ≤ (j + 1) * N := Nat.mul_le_mul_left (j + 1) h₃
    have h₅ := key h
    omega
  · omega
  · omega
  · have h₃ := key (by omega)
    omega

/-- The color of a tile is the pair of the colors of its two arcs. -/
def tileColor (j n : ℕ) (k : ℕ × ℕ) : Fin (2 * (j + 1)) × Fin (2 * (j + 1)) :=
  (⟨arcColor j n k.1, arcColor_lt j n k.1⟩, ⟨arcColor j n k.2, arcColor_lt j n k.2⟩)

/-- Different tiles of one color are farther apart than `j ⌊L / n⌋`. -/
theorem lt_dist_of_tileColor (hn : 1 ≤ n) {x y : Site L} (hne : tileIdx n x ≠ tileIdx n y)
    (h : tileColor j n (tileIdx n x) = tileColor j n (tileIdx n y)) :
    j * (L / n) < Site.dist x y := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  by_cases h₃ : arcIdx n x.1 = arcIdx n y.1
  · have h₄ : arcIdx n x.2 ≠ arcIdx n y.2 := fun h₄ => hne (Prod.ext h₃ h₄)
    exact (mul_lt_cyc_of_lt_arcDist hn (lt_arcDist_of_arcColor (arcIdx_lt hn _) (arcIdx_lt hn _) h₄
      (Fin.ext_iff.mp h₂))).trans_le (Site.cyc_snd_le x y)
  · exact (mul_lt_cyc_of_lt_arcDist hn (lt_arcDist_of_arcColor (arcIdx_lt hn _) (arcIdx_lt hn _) h₃
      (Fin.ext_iff.mp h₁))).trans_le (Site.cyc_fst_le x y)

/-- **Coloring of the tiles.** The number of colors is `4 (j + 1)²`, and different tiles of one color are
farther apart than `j ⌊L / n⌋`. The coloring is `tileColor j n`. -/
theorem exists_tile_coloring (j : ℕ) : ∃ K : ℕ, ∀ (L n : ℕ) [NeZero L], 1 ≤ n → n ≤ L →
    ∃ color : ℕ × ℕ → Fin K, ∀ x y : Site L, tileIdx n x ≠ tileIdx n y →
      color (tileIdx n x) = color (tileIdx n y) → j * (L / n) < Site.dist x y :=
  ⟨2 * (j + 1) * (2 * (j + 1)), fun _ n _ hn _ =>
    ⟨fun k => finProdFinEquiv (tileColor j n k), fun _ _ hne h =>
      lt_dist_of_tileColor hn hne (finProdFinEquiv.injective h)⟩⟩

/-- Different tiles of one color stay disjoint after enlargement by `r`, if `2 r ≤ j ⌊L / n⌋`. -/
theorem disjoint_thicken_tile (hn : 1 ≤ n) {k k' : ℕ × ℕ} (hne : k ≠ k')
    (h : tileColor j n k = tileColor j n k') {r : ℕ} (hr : 2 * r ≤ j * (L / n)) :
    Disjoint (thicken (tile L n k) r) (thicken (tile L n k') r) :=
  disjoint_thicken fun z hz z' hz' => by
    rw [mem_tile] at hz hz'
    subst hz hz'
    exact hr.trans_lt (lt_dist_of_tileColor hn hne h)

end GibbsDepth
