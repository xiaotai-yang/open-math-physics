import GibbsDepth.TorusGeometry

/-!
# The geometry of a ring with openings (Section 14.3)

A ring is a narrow band about the square of radius `r` about a site of the torus. On each of the four faces of
the square there are marks. At every mark one of `N` candidates is selected, and the square of radius `w`
about its center is an opening of the ring. The candidates of a mark are displaced along the normal, and the
innermost one has index `0`. Everything is expressed by explicit functions on the torus, without charts.

* `RingData`: the parameters. The scales are ordered as `r₀, s, w ≤ hmax ≪ N g ≪ u ≪ r`. Consecutive marks
  have gaps between `u` and `2 u`. The first and the last mark of a face are between `10 u` and `40 u` away
  from the corners.
* `Separated`: the condition `r₀, s, w, hmax ≪ g`. Then the neighborhoods of different candidates at one mark
  are disjoint, and the failed candidates lie deep inside. This is needed only for trials with single
  openings.
* `rho`, `z`, `h`, `v`, `H`, `lev`: the distance from the center in the maximum norm, the distance from the
  centers of the openings, the interpolated depth of the openings, the inward coordinate `v = r - rho - h`,
  the half height `H = min (hmax, (w + z) / 400)` of Eq. (348), and the level `lev = v / H`. The sites in the
  selected openings have level `-1000`. All other sites are occupied, `Occ`.
* `sec`: the arc of a site. There are `K - 1` arcs inside every face and four corner arcs. By
  `sec_eq_inl_iff`, `sec_eq_cpos_iff` and `sec_eq_cneg_iff` they are given by the position of the tangential
  coordinate among the marks. A site on a mark line belongs to the arc with the larger tangential coordinate.
* `band σ a`: the occupied sites of the arc `a` with `|lev| ≤ 30`.
* `room a`: a box of sites in the interior for copies of the band in the arc `a`.

Distances are measured by `supDist` (maximum norm) and `Site.dist` (graph distance). The first one is smaller,
so a lower bound for it is the stronger statement. Such versions have the suffix `_sup`.

1. Lipschitz bounds: `abs_rho_sub_le`, `abs_z_sub_le`, `abs_h_sub_le`, `abs_H_sub_le`, `abs_v_sub_le`,
   `abs_lev_sub_mul_le`, `lev_lipschitz`.
2. The band: `abs_v_le_of_band`, `rho_of_band`, `z_le_tan_sub`, `z_le_of_band`.
3. Separation of the arcs: `arc_separation`.
4. Gaps between levels: `level_gap`, `lev_sub_gap`.
5. Numbers of sites: `card_z_le`, `card_band_z_le`, `card_band_le`, `card_lev_gt_le`.
6. Failed candidates: `le_lev_of_failed`, `disjoint_thicken_Sq`, both for `Separated` candidates. For
   candidates at different marks this condition is not needed, `disjoint_thicken_Sq_of_ne`.
7. Exterior and interior: `lev_le_of_exterior`, `le_lev_of_interior`.
8. Mark lines: `mark_line`, `strip_separation`, `corner_separation_pos`, `corner_separation_neg`,
   `ray_separation`, `lev_le_of_ray`.
9. Rooms for copies: `room_spec`, `le_lev_of_mem_room`, `disjoint_room`, `le_tan_sub_of_mem_room`,
   `exists_copies`, `room_separation`, `room_level_separation`, `ray_room_separation`.
10. Diameters: `diamLE_band_union_room`.

Consequences for chains of sets of bounded diameter: `exit_dist`, `exit_dist_far`, `chain_length`,
`chain_length_far`, `chain_exit`, `chain_exit_far`.
-/

noncomputable section
open Finset

namespace GibbsDepth

variable {L : ℕ}

/-! ### Data -/

/-- The parameters of a ring on the torus of side `L`. -/
structure RingData (L : ℕ) where
  /-- The center of the square. -/
  c : Site L
  /-- The radius of the square, which is half of its side. -/
  r : ℕ
  /-- The number of marks on a face. -/
  K : ℕ
  /-- The number of candidates at a mark. -/
  N : ℕ
  /-- The spacing of the candidates at a mark. -/
  g : ℕ
  /-- The radius of an opening. -/
  w : ℕ
  /-- The largest value of the half height `H`. -/
  hmax : ℕ
  /-- The smallest gap between two marks. -/
  u : ℕ
  /-- The range of the interaction. -/
  r₀ : ℕ
  /-- The cell size. -/
  s : ℕ
  /-- The tangential coordinates of the marks of a face. -/
  pos : Fin 4 → Fin K → ℤ
  one_le_K : 1 ≤ K
  one_le_N : 1 ≤ N
  one_le_w : 1 ≤ w
  w_le : w ≤ hmax
  /-- The total displacement `N g` of the candidates is large compared with the widths of the openings and of
  the band. The spacing `g` itself can be small, see `RingData.Separated`. -/
  scale_g : 10000 * (w + hmax + r₀ + s) ≤ N * g
  /-- The total displacement `N g` of the candidates is small compared with the gaps. -/
  scale_u : 10000 * (N * g) ≤ u
  scale_r : 1000 * u ≤ r
  /-- Distances near the square are not affected by the periodic boundary conditions. -/
  scale_L : 16 * r ≤ L
  /-- The marks are at distance at least `10 u` from the corners. -/
  pos_le : ∀ f i, (pos f i).natAbs + 10 * u ≤ r
  /-- The marks of a face are ordered, with gaps at least `u`. -/
  gap : ∀ f i j, i < j → pos f i + u ≤ pos f j
  /-- The gaps between consecutive marks are at most `2 u`. -/
  gap_le : ∀ f (i j : Fin K), (j : ℕ) = i + 1 → pos f j ≤ pos f i + 2 * u
  /-- The first mark of a face is within `40 u` of the corner. -/
  fst_le : ∀ f (i : Fin K), (i : ℕ) = 0 → pos f i + r ≤ 40 * u
  /-- The last mark of a face is within `40 u` of the corner. -/
  le_lst : ∀ f (i : Fin K), (i : ℕ) + 1 = K → r ≤ pos f i + 40 * u

namespace RingData
variable (R : RingData L)

/-- **Separated candidates.** The spacing `g` of the candidates at a mark is large compared with the widths of
the openings and of the band. So the neighborhoods of different candidates are disjoint, and a candidate that
lies below the selected one lies below the band. -/
abbrev Separated : Prop := 10000 * (R.w + R.hmax + R.r₀ + R.s) ≤ R.g

/-! ### Coordinates -/

/-- The horizontal displacement from the center. -/
def X (p : Site L) : ℤ := (p.1 - R.c.1).valMinAbs

/-- The vertical displacement from the center. -/
def Y (p : Site L) : ℤ := (p.2 - R.c.2).valMinAbs

/-- The distance from the center in the maximum norm. -/
def rho (p : Site L) : ℕ := supDist p R.c

/-- The outward normal coordinate of the faces `0, 1, 2, 3`, which are right, top, left and bottom. The face
`f` of a square about the center consists of the sites with `nrm f p = rho p`. -/
def nrm (f : Fin 4) (p : Site L) : ℤ := ![R.X p, R.Y p, -R.X p, -R.Y p] f

/-- The tangential coordinate of the faces right, top, left and bottom. -/
def tan (f : Fin 4) (p : Site L) : ℤ := ![R.Y p, R.X p, R.Y p, R.X p] f

/-- The site with normal coordinate `a` and tangential coordinate `b` for the face `f`. -/
def site (f : Fin 4) (a b : ℤ) : Site L :=
  ![(R.c.1 + a, R.c.2 + b), (R.c.1 + b, R.c.2 + a), (R.c.1 - a, R.c.2 + b), (R.c.1 + b, R.c.2 - a)] f

/-! ### Marks and candidates -/

/-- A mark is a face and an index. -/
abbrev Mark := Fin 4 × Fin R.K

/-- A choice of one candidate at every mark. -/
abbrev Choice := R.Mark → Fin R.N

/-- The depth of the candidate `k` below the square of radius `r`. The candidate `0` is the innermost one. -/
def dep (k : Fin R.N) : ℕ := (R.N - 1 - k) * R.g

/-- The position of a mark on the square of radius `r`. -/
def mark (μ : R.Mark) : Site L := R.site μ.1 R.r (R.pos μ.1 μ.2)

/-- The center of the candidate `k` at the mark `μ`. -/
def ctr (μ : R.Mark) (k : Fin R.N) : Site L := R.site μ.1 (R.r - R.dep k) (R.pos μ.1 μ.2)

/-- The square of radius `w` about the center of a candidate. -/
def Sq [NeZero L] (μ : R.Mark) (k : Fin R.N) : Finset (Site L) := {p | supDist p (R.ctr μ k) ≤ R.w}

/-! ### Levels -/

section Level
variable (σ : R.Choice)

/-- The distance to the nearest center of a selected opening. -/
def z (p : Site L) : ℕ := ⨅ μ, supDist p (R.ctr μ (σ μ))

/-- The interpolated depth of the selected openings. It is equal to `dep (σ μ)` within `u / 8` of the mark
`μ`, it is Lipschitz with constant `1/100`, and its values lie in `[0, N g]`. -/
def h (p : Site L) : ℝ :=
  min (R.N * R.g : ℝ) (⨅ μ, ((R.dep (σ μ) : ℝ) + max 0 ((supDist p (R.mark μ) : ℝ) - R.u / 8) / 100))

/-- The inward coordinate, relative to the square through the selected openings. -/
def v (p : Site L) : ℝ := R.r - R.rho p - R.h σ p

/-- The half height of the band, Eq. (348). -/
def H (p : Site L) : ℝ := min (R.hmax : ℝ) ((R.w + R.z σ p) / 400)

/-- A site is occupied if it is not in a selected opening, see `not_occ_iff`. -/
def Occ (p : Site L) : Prop := R.w < R.z σ p

instance : DecidablePred (R.Occ σ) := fun p => inferInstanceAs (Decidable (R.w < R.z σ p))

/-- The level `v / H` of an occupied site. The sites in the selected openings have level `-1000`. -/
def lev (p : Site L) : ℝ := if R.w < R.z σ p then R.v σ p / R.H σ p else -1000

end Level

/-! ### Arcs -/

/-- The arcs between consecutive marks. The arc `inl (f, i)` lies on the face `f` between the marks `i` and
`i + 1`. The arc `inr j` contains the corner `j`: right top, top left, left bottom, bottom right. -/
abbrev Arc := (Fin 4 × Fin (R.K - 1)) ⊕ Fin 4

/-- The corner at the end of the face `f` with positive tangential coordinate. -/
def cpos (f : Fin 4) : Fin 4 := ![0, 0, 1, 3] f

/-- The corner at the end of the face `f` with negative tangential coordinate. -/
def cneg (f : Fin 4) : Fin 4 := ![3, 1, 2, 2] f

/-- The number of marks of the face `f` with tangential coordinate at most `t`. -/
def cnt (f : Fin 4) (t : ℤ) : ℕ := #{i | R.pos f i ≤ t}

/-- The arc after the first `m` marks of the face `f`. -/
def arcOf (f : Fin 4) (m : ℕ) : R.Arc :=
  if h : 1 ≤ m ∧ m < R.K then .inl (f, ⟨m - 1, by omega⟩) else if m = 0 then .inr (cneg f) else .inr (cpos f)

/-- A face that contains `p`. -/
def face (p : Site L) : Fin 4 :=
  if R.nrm 0 p = R.rho p then 0 else if R.nrm 1 p = R.rho p then 1 else if R.nrm 2 p = R.rho p then 2 else 3

/-- The arc of a site. Corner points lie on two faces. By `sec_eq` this has no influence for
`rho p > r - 10 u`. -/
def sec (p : Site L) : R.Arc := R.arcOf (R.face p) (R.cnt (R.face p) (R.tan (R.face p) p))

/-- The first mark of a face. -/
def fstMark : Fin R.K := ⟨0, R.one_le_K⟩

/-- The last mark of a face. -/
def lstMark : Fin R.K := ⟨R.K - 1, Nat.sub_lt R.one_le_K one_pos⟩

/-- The mark at the beginning of the arc `inl (f, i)`. -/
def lo (i : Fin (R.K - 1)) : Fin R.K := ⟨i, by omega⟩

/-- The mark at the end of the arc `inl (f, i)`. -/
def hi (i : Fin (R.K - 1)) : Fin R.K := ⟨i + 1, by omega⟩

/-- The two marks at the ends of an arc. -/
def ends : R.Arc → R.Mark × R.Mark
  | .inl (f, i) => ((f, R.lo i), (f, R.hi i))
  | .inr j => (![(0, R.lstMark), (1, R.fstMark), (2, R.fstMark), (3, R.lstMark)] j,
      ![(1, R.lstMark), (2, R.lstMark), (3, R.fstMark), (0, R.fstMark)] j)

/-- The occupied sites of the arc `a` with `|lev| ≤ 30`. -/
def band [NeZero L] (σ : R.Choice) (a : R.Arc) : Finset (Site L) :=
  {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30 ∧ R.sec p = a}

/-! ### Rooms for copies -/

/-- The face that carries the room of an arc. -/
def roomFace : R.Arc → Fin 4
  | .inl (f, _) => f
  | .inr j => ![0, 2, 2, 0] j

/-- The first tangential coordinate of the room of an arc. -/
def roomLo : R.Arc → ℤ
  | .inl (f, i) => R.pos f (R.lo i) + (R.pos f (R.hi i) - R.pos f (R.lo i) + 3) / 4
  | .inr j => ![(R.r - 8 * R.u : ℤ), R.r - 8 * R.u, -(R.r - 4 * R.u), -(R.r - 4 * R.u)] j

/-- The number of tangential coordinates in the room of an arc. -/
def roomLen : R.Arc → ℕ
  | .inl (f, i) => ((R.pos f (R.hi i) - R.pos f (R.lo i)) / 2).toNat
  | .inr _ => 4 * R.u

/-- The room of an arc is a box with depth in `[2 N g, 3 N g)` below the square of radius `r`. For an arc
inside a face its tangential coordinates are in the middle half of the arc. For a corner arc they are between
the corner and the nearest mark of one of the two faces. -/
def room [NeZero L] (a : R.Arc) : Finset (Site L) :=
  {p | 2 * (R.N * R.g : ℕ) ≤ R.r - R.nrm (R.roomFace a) p ∧
    R.r - R.nrm (R.roomFace a) p < 3 * (R.N * R.g : ℕ) ∧
    R.roomLo a ≤ R.tan (R.roomFace a) p ∧ R.tan (R.roomFace a) p < R.roomLo a + R.roomLen a}

end RingData

/-! ### Technical lemmas -/

namespace RingGeometry

theorem fin4 (f : Fin 4) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  fin_cases f <;> simp

/-- The difference of two displacements represents the difference of the points. -/
theorem cyc_sub_le_displ (x y c : ZMod L) : cyc (x - y) ≤ ((x - c).valMinAbs - (y - c).valMinAbs).natAbs := by
  have h : (((x - c).valMinAbs - (y - c).valMinAbs : ℤ) : ZMod L) = x - y := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_sub_sub_cancel_right]
  rw [← h]
  exact cyc_intCast_le _

theorem cyc_sub_eq_displ [NeZero L] {x y c : ZMod L}
    (h : 2 * ((x - c).valMinAbs - (y - c).valMinAbs).natAbs < L) :
    cyc (x - y) = ((x - c).valMinAbs - (y - c).valMinAbs).natAbs := by
  have h₁ : (((x - c).valMinAbs - (y - c).valMinAbs : ℤ) : ZMod L) = x - y := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_sub_sub_cancel_right]
  rw [cyc, (ZMod.valMinAbs_spec (x - y) ((x - c).valMinAbs - (y - c).valMinAbs)).mpr ⟨h₁.symm, ?_⟩]
  rw [Set.mem_Ioc]
  omega

theorem valMinAbs_add_sub [NeZero L] {x : ZMod L} {a : ℤ} (h : 2 * a.natAbs < L) :
    (x + (a : ZMod L) - x).valMinAbs = a := by
  rw [add_sub_cancel_left, ZMod.valMinAbs_spec]
  exact ⟨rfl, by rw [Set.mem_Ioc]; omega⟩

theorem valMinAbs_sub_sub [NeZero L] {x : ZMod L} {a : ℤ} (h : 2 * a.natAbs < L) :
    (x - (a : ZMod L) - x).valMinAbs = -a := by
  rw [sub_sub_cancel_left, ZMod.valMinAbs_spec]
  exact ⟨by push_cast; rfl, by rw [Set.mem_Ioc]; omega⟩

/-- If `x` separates `t` and `t'`, it is no farther from `t` than `t'`. -/
theorem natAbs_sub_le_of_cross {t t' x : ℤ} (h : ¬(x ≤ t ↔ x ≤ t')) :
    (t - x).natAbs ≤ (t - t').natAbs := by
  omega

/-- A finite set has an injection into every finite set that is not smaller. -/
theorem exists_injOn_of_card_le {S T : Finset (Site L)} (h : #S ≤ #T) :
    ∃ φ : Site L → Site L, Set.InjOn φ S ∧ ∀ p ∈ S, φ p ∈ T := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := T)
    (by rwa [Fintype.card_coe, Fintype.card_coe])
  refine ⟨fun p => if hp : p ∈ S then e ⟨p, hp⟩ else p, fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · have hp := mem_coe.mp hp
    have hq := mem_coe.mp hq
    dsimp only at hpq
    rw [dif_pos hp, dif_pos hq] at hpq
    exact congrArg Subtype.val (e.injective (Subtype.ext hpq))
  · dsimp only
    rw [dif_pos hp]
    exact (e ⟨p, hp⟩).2

end RingGeometry

namespace RingData
open RingGeometry

/-! ### Coordinates on the torus -/

section Coordinates
variable {R : RingData L} {p q : Site L} {f : Fin 4} {a b : ℤ}

theorem nrm_zero : R.nrm 0 p = R.X p := rfl
theorem nrm_one : R.nrm 1 p = R.Y p := rfl
theorem nrm_two : R.nrm 2 p = -R.X p := rfl
theorem nrm_three : R.nrm 3 p = -R.Y p := rfl
theorem tan_zero : R.tan 0 p = R.Y p := rfl
theorem tan_one : R.tan 1 p = R.X p := rfl
theorem tan_two : R.tan 2 p = R.Y p := rfl
theorem tan_three : R.tan 3 p = R.X p := rfl

theorem rho_eq_max : R.rho p = max (R.X p).natAbs (R.Y p).natAbs := rfl

/-- The coordinates of one face determine the distance from the center. -/
theorem rho_eq (f : Fin 4) (p : Site L) : R.rho p = max (R.nrm f p).natAbs (R.tan f p).natAbs := by
  rw [rho_eq_max]
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> omega

theorem nrm_le_rho (f : Fin 4) (p : Site L) : R.nrm f p ≤ R.rho p := by
  have := R.rho_eq f p
  omega

theorem ext_XY (h₁ : R.X p = R.X q) (h₂ : R.Y p = R.Y q) : p = q := by
  rw [X, X, ZMod.valMinAbs_inj, sub_left_inj] at h₁
  rw [Y, Y, ZMod.valMinAbs_inj, sub_left_inj] at h₂
  exact Prod.ext h₁ h₂

/-- The two coordinates of a face determine the site. -/
theorem ext_face (f : Fin 4) (h₁ : R.nrm f p = R.nrm f q) (h₂ : R.tan f p = R.tan f q) : p = q := by
  obtain rfl | rfl | rfl | rfl := fin4 f
  · exact ext_XY h₁ h₂
  · exact ext_XY h₂ h₁
  · exact ext_XY (neg_inj.mp h₁) h₂
  · exact ext_XY h₂ (neg_inj.mp h₁)

theorem supDist_le_max (p q : Site L) :
    supDist p q ≤ max (R.X p - R.X q).natAbs (R.Y p - R.Y q).natAbs :=
  max_le_max (cyc_sub_le_displ _ _ _) (cyc_sub_le_displ _ _ _)

/-- The displacements from the center are an isometry near the ring. -/
theorem supDist_eq_max [NeZero L] (h : 2 * (R.rho p + R.rho q) < L) :
    supDist p q = max (R.X p - R.X q).natAbs (R.Y p - R.Y q).natAbs := by
  rw [rho_eq_max, rho_eq_max] at h
  rw [supDist, cyc_sub_eq_displ (c := R.c.1), cyc_sub_eq_displ (c := R.c.2)]
  · rfl
  · change 2 * (R.Y p - R.Y q).natAbs < L; omega
  · change 2 * (R.X p - R.X q).natAbs < L; omega

theorem supDist_le_face (f : Fin 4) (p q : Site L) :
    supDist p q ≤ max (R.nrm f p - R.nrm f q).natAbs (R.tan f p - R.tan f q).natAbs := by
  have h := R.supDist_le_max p q
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> omega

/-- The coordinates of a face are an isometry near the ring. -/
theorem supDist_eq_face [NeZero L] (f : Fin 4) (h : 2 * (R.rho p + R.rho q) < L) :
    supDist p q = max (R.nrm f p - R.nrm f q).natAbs (R.tan f p - R.tan f q).natAbs := by
  have h := supDist_eq_max h
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> omega

theorem rho_le_add (p q : Site L) : R.rho p ≤ R.rho q + supDist p q := by
  have := SeparatedSigns.supDist_triangle p q R.c
  rw [rho, rho]
  omega

theorem rho_le_add' (p q : Site L) : R.rho q ≤ R.rho p + supDist p q := by
  rw [SeparatedSigns.supDist_comm]
  exact R.rho_le_add q p

theorem nrm_site [NeZero L] (f : Fin 4) (ha : 2 * a.natAbs < L) : R.nrm f (R.site f a b) = a := by
  obtain rfl | rfl | rfl | rfl := fin4 f
  · exact valMinAbs_add_sub ha
  · exact valMinAbs_add_sub ha
  · exact neg_eq_iff_eq_neg.mpr (valMinAbs_sub_sub ha)
  · exact neg_eq_iff_eq_neg.mpr (valMinAbs_sub_sub ha)

theorem tan_site [NeZero L] (f : Fin 4) (hb : 2 * b.natAbs < L) : R.tan f (R.site f a b) = b := by
  obtain rfl | rfl | rfl | rfl := fin4 f
  all_goals exact valMinAbs_add_sub hb

/-- The normal coordinates of different faces. -/
theorem nrm_le_of_ne {f f' : Fin 4} (h : f ≠ f') (p : Site L) :
    R.nrm f p ≤ max ((R.tan f' p).natAbs : ℤ) (-R.nrm f' p) := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
    first
      | exact absurd rfl h
      | (simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three]; omega)

end Coordinates

/-! ### Scales, marks and candidates -/

section Scales
variable {R : RingData L}

theorem scales (R : RingData L) : 1 ≤ R.w ∧ R.w ≤ R.hmax ∧ 10000 * (R.w + R.hmax + R.r₀ + R.s) ≤ R.N * R.g ∧
    R.g ≤ R.N * R.g ∧ 10000 * (R.N * R.g) ≤ R.u ∧ 1000 * R.u ≤ R.r ∧ 16 * R.r ≤ L :=
  ⟨R.one_le_w, R.w_le, R.scale_g, Nat.le_mul_of_pos_left _ R.one_le_N, R.scale_u, R.scale_r, R.scale_L⟩

theorem scales_real (R : RingData L) : (1 : ℝ) ≤ R.w ∧ (R.w : ℝ) ≤ R.hmax ∧
    10000 * ((R.w : ℝ) + R.hmax + R.r₀ + R.s) ≤ R.N * R.g ∧ (R.g : ℝ) ≤ R.N * R.g ∧
    10000 * ((R.N : ℝ) * R.g) ≤ R.u ∧ 1000 * (R.u : ℝ) ≤ R.r ∧ (0 : ℝ) ≤ R.r₀ ∧ (0 : ℝ) ≤ R.s := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := R.scales
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃, by exact_mod_cast h₄,
    by exact_mod_cast h₅, by exact_mod_cast h₆, Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- The spacing of the candidates is positive, since `N g` is large. -/
theorem one_le_g (R : RingData L) : 1 ≤ R.g := by
  have h := R.scales
  rcases Nat.eq_zero_or_pos R.g with h₀ | h₀
  · rw [h₀, Nat.mul_zero] at h
    omega
  · exact h₀

theorem neZero (R : RingData L) : NeZero L := ⟨by have := R.scales; omega⟩

theorem nonempty_mark (R : RingData L) : Nonempty R.Mark := ⟨(0, ⟨0, R.one_le_K⟩)⟩

/-- The first and the last mark of a face are near different corners. -/
theorem two_le_K (R : RingData L) : 2 ≤ R.K := by
  have h₀ := R.scales
  have h₁ := R.one_le_K
  by_contra h
  have h₂ := R.fst_le 0 R.fstMark rfl
  have h₃ := R.le_lst 0 R.fstMark (by simp only [fstMark]; omega)
  omega

/-- There are as many arcs as marks. -/
theorem card_arc (R : RingData L) : Fintype.card R.Arc = 4 * R.K := by
  have h₁ := R.one_le_K
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem dep_add_le (k : Fin R.N) : R.dep k + R.g ≤ R.N * R.g := by
  have h : R.N - 1 - k + 1 ≤ R.N := by omega
  calc R.dep k + R.g = (R.N - 1 - k + 1) * R.g := by rw [dep]; ring
    _ ≤ R.N * R.g := Nat.mul_le_mul_right _ h

/-- Candidates with a smaller index lie deeper, by at least the spacing. -/
theorem dep_add_le_of_lt {k k' : Fin R.N} (h : k < k') : R.dep k' + R.g ≤ R.dep k := by
  have h : R.N - 1 - k' + 1 ≤ R.N - 1 - k := by omega
  calc R.dep k' + R.g = (R.N - 1 - k' + 1) * R.g := by rw [dep]; ring
    _ ≤ (R.N - 1 - k) * R.g := Nat.mul_le_mul_right _ h

variable (μ μ' : R.Mark) (k : Fin R.N)

theorem nrm_ctr : R.nrm μ.1 (R.ctr μ k) = R.r - R.dep k := by
  haveI := R.neZero
  have h₁ := R.scales
  have h₂ := dep_add_le k
  exact nrm_site _ (by omega)

theorem tan_ctr : R.tan μ.1 (R.ctr μ k) = R.pos μ.1 μ.2 := by
  haveI := R.neZero
  have h₁ := R.scales
  have h₂ := R.pos_le μ.1 μ.2
  exact tan_site _ (by omega)

theorem nrm_mark : R.nrm μ.1 (R.mark μ) = R.r := by
  haveI := R.neZero
  have h₁ := R.scales
  exact nrm_site _ (by omega)

theorem tan_mark : R.tan μ.1 (R.mark μ) = R.pos μ.1 μ.2 := by
  haveI := R.neZero
  have h₁ := R.scales
  have h₂ := R.pos_le μ.1 μ.2
  exact tan_site _ (by omega)

theorem rho_ctr : R.rho (R.ctr μ k) + R.dep k = R.r := by
  have h₁ := R.scales
  have h₂ := dep_add_le k
  have h₃ := R.pos_le μ.1 μ.2
  rw [R.rho_eq μ.1, nrm_ctr, tan_ctr]
  omega

theorem rho_mark : R.rho (R.mark μ) = R.r := by
  have h₃ := R.pos_le μ.1 μ.2
  rw [R.rho_eq μ.1, nrm_mark, tan_mark]
  omega

variable {μ μ'} in
/-- Different marks are at distance at least `u`. -/
theorem le_supDist_mark (h : μ ≠ μ') : R.u ≤ supDist (R.mark μ) (R.mark μ') := by
  haveI := R.neZero
  have h₁ := R.scales
  have h₂ := rho_mark μ
  have h₃ := rho_mark μ'
  rw [R.supDist_eq_face μ.1 (by omega)]
  by_cases hf : μ.1 = μ'.1
  · have h₄ : R.tan μ.1 (R.mark μ') = R.pos μ.1 (μ'.2) := by rw [hf]; exact tan_mark μ'
    rw [tan_mark, h₄]
    have hi : μ.2 ≠ μ'.2 := fun hi => h (Prod.ext hf hi)
    rcases lt_or_gt_of_ne hi with hi | hi
    · have := R.gap μ.1 _ _ hi; omega
    · have := R.gap μ.1 _ _ hi; omega
  · have h₄ := R.nrm_le_of_ne hf (R.mark μ')
    have h₅ := nrm_mark μ
    have h₆ := R.pos_le μ'.1 μ'.2
    rw [nrm_mark, tan_mark] at h₄
    omega

theorem supDist_ctr_mark : supDist (R.ctr μ k) (R.mark μ) = R.dep k := by
  haveI := R.neZero
  have h₁ := R.scales
  have h₂ := rho_mark μ
  have h₃ := rho_ctr μ k
  rw [R.supDist_eq_face μ.1 (by omega), nrm_ctr, nrm_mark, tan_ctr, tan_mark]
  omega

end Scales

/-! ### Fact 1: Lipschitz bounds -/

section Lipschitz
variable {R : RingData L} {σ : R.Choice} {p q : Site L}

theorem z_le (μ : R.Mark) : R.z σ p ≤ supDist p (R.ctr μ (σ μ)) := ciInf_le' _ μ

theorem exists_z (σ : R.Choice) (p : Site L) : ∃ μ, R.z σ p = supDist p (R.ctr μ (σ μ)) := by
  haveI := R.nonempty_mark
  obtain ⟨μ, h⟩ := exists_eq_ciInf_of_finite (f := fun μ => supDist p (R.ctr μ (σ μ)))
  exact ⟨μ, h.symm⟩

/-- The sites that are not occupied are those of the selected openings. -/
theorem not_occ_iff [NeZero L] : ¬ R.Occ σ p ↔ ∃ μ, p ∈ R.Sq μ (σ μ) := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := R.exists_z σ p
    exact ⟨μ, (mem_filter_univ p).mpr (hμ ▸ not_lt.mp h)⟩
  · rintro ⟨μ, hμ⟩
    exact not_lt.mpr ((z_le μ).trans ((mem_filter_univ p).mp hμ))

theorem z_le_add (σ : R.Choice) (p q : Site L) : R.z σ p ≤ R.z σ q + supDist p q := by
  obtain ⟨μ, h⟩ := R.exists_z σ q
  have h₁ := SeparatedSigns.supDist_triangle p q (R.ctr μ (σ μ))
  have h₂ : R.z σ p ≤ _ := z_le μ
  omega

theorem h_nonneg (σ : R.Choice) (p : Site L) : 0 ≤ R.h σ p := by
  haveI := R.nonempty_mark
  exact le_min (by positivity) (le_ciInf fun μ => by positivity)

theorem h_le (σ : R.Choice) (p : Site L) : R.h σ p ≤ R.N * R.g := min_le_left _ _

theorem h_le_mark (μ : R.Mark) : R.h σ p ≤
    R.dep (σ μ) + max 0 ((supDist p (R.mark μ) : ℝ) - R.u / 8) / 100 :=
  (min_le_right _ _).trans (ciInf_le (Set.finite_range _).bddBelow μ)

theorem h_le_add (σ : R.Choice) (p q : Site L) : R.h σ p ≤ R.h σ q + supDist p q / 100 := by
  haveI := R.nonempty_mark
  have h₀ : (0 : ℝ) ≤ supDist p q := Nat.cast_nonneg _
  rw [← sub_le_iff_le_add]
  refine le_min ?_ (le_ciInf fun μ => ?_)
  · linarith [R.h_le σ p]
  · have h₁ : R.h σ p ≤ _ := h_le_mark μ
    have h₂ : (supDist p (R.mark μ) : ℝ) ≤ supDist p q + supDist q (R.mark μ) := by
      exact_mod_cast SeparatedSigns.supDist_triangle p q (R.mark μ)
    have h₃ : max 0 ((supDist p (R.mark μ) : ℝ) - R.u / 8) ≤
        max 0 ((supDist q (R.mark μ) : ℝ) - R.u / 8) + supDist p q :=
      max_le (add_nonneg (le_max_left _ _) h₀)
        (by linarith [le_max_right 0 ((supDist q (R.mark μ) : ℝ) - R.u / 8)])
    linarith

/-- The interpolated depth is constant near a mark. -/
theorem h_eq_dep {μ : R.Mark} (h : 8 * supDist p (R.mark μ) ≤ R.u) : R.h σ p = R.dep (σ μ) := by
  haveI := R.nonempty_mark
  obtain ⟨-, -, -, h₄, h₅, h₆, -⟩ := R.scales_real
  have hd : (R.dep (σ μ) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast dep_add_le (σ μ)
  have hg : (0 : ℝ) ≤ R.g := Nat.cast_nonneg _
  have h₁ : 8 * (supDist p (R.mark μ) : ℝ) ≤ R.u := by exact_mod_cast h
  refine le_antisymm ((h_le_mark μ).trans_eq ?_) (le_min (by linarith) (le_ciInf fun μ' => ?_))
  · rw [max_eq_left (by linarith), zero_div, add_zero]
  · by_cases hμ : μ' = μ
    · rw [hμ]
      exact le_add_of_nonneg_right (by positivity)
    · have h₂ : (R.u : ℝ) ≤ supDist p (R.mark μ) + supDist p (R.mark μ') := by
        have h₃ := R.le_supDist_mark (Ne.symm hμ)
        have h₇ := SeparatedSigns.supDist_triangle (R.mark μ) p (R.mark μ')
        rw [SeparatedSigns.supDist_comm (R.mark μ) p] at h₇
        exact_mod_cast h₃.trans h₇
      have h₃ := le_max_right 0 ((supDist p (R.mark μ') : ℝ) - R.u / 8)
      have h₇ : (0 : ℝ) ≤ R.dep (σ μ') := Nat.cast_nonneg _
      linarith

theorem H_pos (σ : R.Choice) (p : Site L) : 0 < R.H σ p := by
  obtain ⟨h₁, h₂, -⟩ := R.scales_real
  have : (0 : ℝ) ≤ R.z σ p := Nat.cast_nonneg _
  exact lt_min (by linarith) (by linarith)

theorem H_le_hmax (σ : R.Choice) (p : Site L) : R.H σ p ≤ R.hmax := min_le_left _ _

theorem H_le (σ : R.Choice) (p : Site L) : R.H σ p ≤ (R.w + R.z σ p) / 400 := min_le_right _ _

/-- Away from the openings the half height is maximal. -/
theorem H_eq_hmax (h : 400 * R.hmax ≤ R.w + R.z σ p) : R.H σ p = R.hmax := by
  refine min_eq_left ?_
  have : 400 * (R.hmax : ℝ) ≤ R.w + R.z σ p := by exact_mod_cast h
  linarith

/-- The half height is at least `w / 200` at the occupied sites. -/
theorem w_le_H (hp : R.Occ σ p) : (R.w : ℝ) ≤ 200 * R.H σ p := by
  obtain ⟨h₁, h₂, -⟩ := R.scales_real
  have h₃ : (R.w : ℝ) ≤ R.z σ p := by exact_mod_cast hp.le
  suffices (R.w : ℝ) / 200 ≤ R.H σ p by linarith
  exact le_min (by linarith) (by linarith)

theorem H_le_add (σ : R.Choice) (p q : Site L) : R.H σ p ≤ R.H σ q + supDist p q / 400 := by
  have h₀ : (0 : ℝ) ≤ supDist p q := Nat.cast_nonneg _
  have h₁ : (R.z σ p : ℝ) ≤ R.z σ q + supDist p q := by exact_mod_cast R.z_le_add σ p q
  rw [← sub_le_iff_le_add]
  refine le_min ?_ ?_
  · linarith [R.H_le_hmax σ p]
  · linarith [R.H_le σ p]

/-- `rho` is Lipschitz with constant `1`. -/
theorem abs_rho_sub_le (R : RingData L) (p q : Site L) : |(R.rho p : ℝ) - R.rho q| ≤ supDist p q := by
  have h₁ : (R.rho p : ℝ) ≤ R.rho q + supDist p q := by exact_mod_cast R.rho_le_add p q
  have h₂ : (R.rho q : ℝ) ≤ R.rho p + supDist p q := by exact_mod_cast R.rho_le_add' p q
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `z` is Lipschitz with constant `1`. -/
theorem abs_z_sub_le (σ : R.Choice) (p q : Site L) : |(R.z σ p : ℝ) - R.z σ q| ≤ supDist p q := by
  have h₁ : (R.z σ p : ℝ) ≤ R.z σ q + supDist p q := by exact_mod_cast R.z_le_add σ p q
  have h₂ : (R.z σ q : ℝ) ≤ R.z σ p + supDist q p := by exact_mod_cast R.z_le_add σ q p
  rw [SeparatedSigns.supDist_comm q p] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `h` is Lipschitz with constant `1/100`. -/
theorem abs_h_sub_le (σ : R.Choice) (p q : Site L) : |R.h σ p - R.h σ q| ≤ supDist p q / 100 := by
  have h₁ := R.h_le_add σ p q
  have h₂ := R.h_le_add σ q p
  rw [SeparatedSigns.supDist_comm q p] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `H` is Lipschitz with constant `1/400`. -/
theorem abs_H_sub_le (σ : R.Choice) (p q : Site L) : |R.H σ p - R.H σ q| ≤ supDist p q / 400 := by
  have h₁ := R.H_le_add σ p q
  have h₂ := R.H_le_add σ q p
  rw [SeparatedSigns.supDist_comm q p] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `v` is Lipschitz with constant `101/100`. -/
theorem abs_v_sub_le (σ : R.Choice) (p q : Site L) :
    |R.v σ p - R.v σ q| ≤ 101 / 100 * supDist p q := by
  have h₁ := abs_le.mp (R.abs_rho_sub_le p q)
  have h₂ := abs_le.mp (R.abs_h_sub_le σ p q)
  rw [v, v, abs_le]
  constructor <;> linarith

theorem lev_of_occ (hp : R.Occ σ p) : R.lev σ p = R.v σ p / R.H σ p := if_pos hp

theorem lev_of_not_occ (hp : ¬ R.Occ σ p) : R.lev σ p = -1000 := if_neg hp

theorem v_eq_lev_mul (hp : R.Occ σ p) : R.v σ p = R.lev σ p * R.H σ p := by
  rw [lev_of_occ hp, div_mul_cancel₀ _ (R.H_pos σ p).ne']

theorem abs_v_eq (hp : R.Occ σ p) : |R.v σ p| = |R.lev σ p| * R.H σ p := by
  rw [v_eq_lev_mul hp, abs_mul, abs_of_pos (R.H_pos σ p)]

/-- **Fact 1 for the levels.** -/
theorem abs_lev_sub_mul_le (hp : R.Occ σ p) (hq : R.Occ σ q) :
    |R.lev σ p - R.lev σ q| * R.H σ p ≤ (101 / 100 + |R.lev σ q| / 400) * supDist p q := by
  have h₁ := R.abs_v_sub_le σ p q
  have h₂ := R.abs_H_sub_le σ p q
  have h₃ : (R.lev σ p - R.lev σ q) * R.H σ p =
      (R.v σ p - R.v σ q) - R.lev σ q * (R.H σ p - R.H σ q) := by
    rw [v_eq_lev_mul hp, v_eq_lev_mul hq]
    ring
  calc |R.lev σ p - R.lev σ q| * R.H σ p = |(R.lev σ p - R.lev σ q) * R.H σ p| := by
        rw [abs_mul, abs_of_pos (R.H_pos σ p)]
    _ ≤ |R.v σ p - R.v σ q| + |R.lev σ q| * |R.H σ p - R.H σ q| := by
        rw [h₃, ← abs_mul]; exact abs_sub _ _
    _ ≤ 101 / 100 * supDist p q + |R.lev σ q| * (supDist p q / 400) := by gcongr
    _ = _ := by ring

/-- **Fact 1 for the levels**, with an absolute constant and the graph distance. -/
theorem lev_lipschitz (hp : R.Occ σ p) (hq : R.Occ σ q) (hl : |R.lev σ q| ≤ 100) :
    |R.lev σ p - R.lev σ q| * R.H σ p ≤ 2 * Site.dist p q := by
  have h₁ : (supDist p q : ℝ) ≤ Site.dist p q := by exact_mod_cast supDist_le_dist p q
  have h₂ : (0 : ℝ) ≤ supDist p q := Nat.cast_nonneg _
  refine (abs_lev_sub_mul_le hp hq).trans ((mul_le_mul_of_nonneg_right ?_ h₂).trans
    (mul_le_mul_of_nonneg_left h₁ zero_le_two))
  linarith

end Lipschitz

/-! ### Fact 4: gaps between levels -/

section Levels
variable {R : RingData L} {σ : R.Choice} {p q : Site L}

/-- **Level gap.** For `|β| ≤ 100` the function `v - β H` is Lipschitz with a constant less than `2`. So the
sets `{lev ≤ α}` and `{lev ≥ β}` are at distance at least `(β - α) H / 2`. -/
theorem level_gap_sup (hp : R.Occ σ p) (hq : R.Occ σ q) {α β : ℝ} (hα : |α| ≤ 100) (hβ : |β| ≤ 100)
    (h₁ : R.lev σ p ≤ α) (h₂ : β ≤ R.lev σ q) :
    (β - α) * R.H σ p ≤ 2 * supDist p q ∧ (β - α) * R.H σ q ≤ 2 * supDist p q := by
  have h₀ : (0 : ℝ) ≤ supDist p q := Nat.cast_nonneg _
  have hv := abs_le.mp (R.abs_v_sub_le σ p q)
  have hH := R.abs_H_sub_le σ p q
  have hp₀ := R.H_pos σ p
  have hq₀ := R.H_pos σ q
  have h₃ : R.v σ p ≤ α * R.H σ p := by
    rw [v_eq_lev_mul hp]
    exact mul_le_mul_of_nonneg_right h₁ hp₀.le
  have h₄ : β * R.H σ q ≤ R.v σ q := by
    rw [v_eq_lev_mul hq]
    exact mul_le_mul_of_nonneg_right h₂ hq₀.le
  have key (γ : ℝ) (hγ : |γ| ≤ 100) : |γ * (R.H σ p - R.H σ q)| ≤ supDist p q / 4 := by
    rw [abs_mul]
    calc |γ| * |R.H σ p - R.H σ q| ≤ 100 * (supDist p q / 400) :=
          mul_le_mul hγ hH (abs_nonneg _) (by norm_num)
      _ = supDist p q / 4 := by ring
  have h₅ := abs_le.mp (key α hα)
  have h₆ := abs_le.mp (key β hβ)
  constructor <;> nlinarith

/-- **Fact 4.** If `|lev p| ≤ 30` and the levels of `p` and `q` differ by at least `d ≤ 1`, the distance is at
least `d H / 2`. -/
theorem lev_sub_gap_sup (hp : R.Occ σ p) (hq : R.Occ σ q) (hl : |R.lev σ p| ≤ 30) {d : ℝ} (hd : d ≤ 1)
    (h : d ≤ |R.lev σ p - R.lev σ q|) : d * R.H σ p ≤ 2 * supDist p q := by
  rcases le_or_gt d 0 with hd₀ | hd₀
  · exact (mul_nonpos_of_nonpos_of_nonneg hd₀ (R.H_pos σ p).le).trans (by positivity)
  have hl' := abs_le.mp hl
  rcases le_abs'.mp h with h | h
  · have := (level_gap_sup hp hq (α := R.lev σ p) (β := R.lev σ p + d) (hl.trans (by norm_num))
      (abs_le.mpr ⟨by linarith, by linarith⟩) le_rfl (by linarith)).1
    rwa [add_sub_cancel_left] at this
  · have := (level_gap_sup hq hp (α := R.lev σ p - d) (β := R.lev σ p)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (hl.trans (by norm_num)) (by linarith) le_rfl).2
    rwa [sub_sub_cancel, SeparatedSigns.supDist_comm] at this

/-! ### Sites far from the band -/

/-- In a selected opening `|v| ≤ w`. -/
theorem abs_v_le_of_not_occ (hp : ¬ R.Occ σ p) : |R.v σ p| ≤ R.w := by
  obtain ⟨μ, hμ⟩ := R.exists_z σ p
  have h₀ := R.scales
  have h₁ : supDist p (R.ctr μ (σ μ)) ≤ R.w := hμ ▸ not_lt.mp hp
  have h₂ := dep_add_le (σ μ)
  have h₃ := SeparatedSigns.supDist_triangle p (R.ctr μ (σ μ)) (R.mark μ)
  rw [supDist_ctr_mark] at h₃
  have h₄ : R.h σ p = R.dep (σ μ) := h_eq_dep (by omega)
  have h₅ := R.rho_le_add p (R.ctr μ (σ μ))
  have h₆ := R.rho_le_add' p (R.ctr μ (σ μ))
  have h₇ := rho_ctr μ (σ μ)
  have h₈ : (R.rho p : ℝ) + R.dep (σ μ) ≤ R.r + R.w := by
    exact_mod_cast (by omega : R.rho p + R.dep (σ μ) ≤ R.r + R.w)
  have h₉ : (R.r : ℝ) ≤ R.rho p + R.dep (σ μ) + R.w := by
    exact_mod_cast (by omega : R.r ≤ R.rho p + R.dep (σ μ) + R.w)
  rw [v, h₄, abs_le]
  constructor <;> linarith

theorem occ_of_lt_abs_v (h : (R.w : ℝ) < |R.v σ p|) : R.Occ σ p := by
  by_contra hp
  exact absurd (abs_v_le_of_not_occ hp) (not_le.mpr h)

/-- Sites with `v` well above the band. -/
theorem le_lev_of_le_v {m : ℝ} (hm : 1 < m) (h : m * R.hmax ≤ R.v σ p) :
    R.Occ σ p ∧ m ≤ R.lev σ p := by
  obtain ⟨h₁, h₂, -⟩ := R.scales_real
  have hp : R.Occ σ p := occ_of_lt_abs_v (lt_of_lt_of_le (by nlinarith) (le_abs_self _))
  refine ⟨hp, ?_⟩
  rw [lev_of_occ hp, le_div_iff₀ (R.H_pos σ p)]
  exact (mul_le_mul_of_nonneg_left (R.H_le_hmax σ p) (by linarith)).trans h

/-- Sites with `v` well below the band. -/
theorem lev_le_of_v_le {m : ℝ} (hm : 1 < m) (h : R.v σ p ≤ -(m * R.hmax)) :
    R.Occ σ p ∧ R.lev σ p ≤ -m := by
  obtain ⟨h₁, h₂, -⟩ := R.scales_real
  have hp : R.Occ σ p := occ_of_lt_abs_v (lt_of_lt_of_le (by nlinarith) (neg_le_abs _))
  refine ⟨hp, ?_⟩
  rw [lev_of_occ hp, div_le_iff₀ (R.H_pos σ p)]
  have := mul_le_mul_of_nonneg_left (R.H_le_hmax σ p) (by linarith : (0 : ℝ) ≤ m)
  linarith

/-- Sites below all candidates and below the band are deep inside. -/
theorem le_lev_of_depth {m : ℝ} (hm : 1 < m) (h : R.rho p + R.N * R.g + m * R.hmax ≤ R.r) :
    R.Occ σ p ∧ m ≤ R.lev σ p :=
  le_lev_of_le_v hm (by rw [v]; linarith [R.h_le σ p])

/-- Sites outside the square and the band lie in the exterior. -/
theorem lev_le_of_depth {m : ℝ} (hm : 1 < m) (h : R.r + m * R.hmax ≤ R.rho p) :
    R.Occ σ p ∧ R.lev σ p ≤ -m :=
  lev_le_of_v_le hm (by rw [v]; linarith [R.h_nonneg σ p])

/-- **Fact 7, exterior.** -/
theorem lev_le_of_exterior (h : 5 * R.r ≤ 4 * R.rho p) : R.Occ σ p ∧ R.lev σ p ≤ -40 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := R.scales_real
  have h : 5 * (R.r : ℝ) ≤ 4 * R.rho p := by exact_mod_cast h
  exact lev_le_of_depth (by norm_num) (by linarith)

/-- **Fact 7, interior.** -/
theorem le_lev_of_interior (h : 2 * R.rho p ≤ R.r) : R.Occ σ p ∧ 40 ≤ R.lev σ p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := R.scales_real
  have h : 2 * (R.rho p : ℝ) ≤ R.r := by exact_mod_cast h
  exact le_lev_of_depth (by norm_num) (by linarith)

/-! ### Fact 6: the failed candidates -/

/-- **Fact 6.** The neighborhood of a failed candidate lies deep inside, if the candidates are separated. -/
theorem le_lev_of_failed_sup (hg : R.Separated) {μ : R.Mark} {k : Fin R.N} (hk : k < σ μ)
    (h : supDist p (R.ctr μ k) ≤ 2 * (R.w + R.s + R.r₀)) : R.Occ σ p ∧ 40 ≤ R.lev σ p := by
  have h₀ := R.scales
  have h₁ := dep_add_le k
  have h₂ := dep_add_le_of_lt hk
  have h₃ := SeparatedSigns.supDist_triangle p (R.ctr μ k) (R.mark μ)
  rw [supDist_ctr_mark] at h₃
  have h₄ : R.h σ p = R.dep (σ μ) := h_eq_dep (by omega)
  have h₅ := R.rho_le_add p (R.ctr μ k)
  have h₆ := rho_ctr μ k
  have h₇ : (R.rho p : ℝ) + R.dep (σ μ) + 40 * R.hmax ≤ R.r := by
    exact_mod_cast (by omega : R.rho p + R.dep (σ μ) + 40 * R.hmax ≤ R.r)
  exact le_lev_of_le_v (by norm_num) (by rw [v, h₄]; linarith)

/-- Candidates at different marks are at distance at least `u / 2`. -/
theorem le_supDist_ctr_of_ne {μ μ' : R.Mark} (h : μ ≠ μ') (k k' : Fin R.N) :
    R.u ≤ 2 * supDist (R.ctr μ k) (R.ctr μ' k') := by
  have h₀ := R.scales
  have h₁ := dep_add_le k
  have h₂ := dep_add_le k'
  have h₃ := R.le_supDist_mark h
  have h₄ := SeparatedSigns.supDist_triangle (R.mark μ) (R.ctr μ k) (R.mark μ')
  have h₅ := SeparatedSigns.supDist_triangle (R.ctr μ k) (R.ctr μ' k') (R.mark μ')
  rw [SeparatedSigns.supDist_comm (R.mark μ) (R.ctr μ k), supDist_ctr_mark] at h₄
  rw [supDist_ctr_mark] at h₅
  omega

/-- Different candidates are at distance at least `g`. -/
theorem le_supDist_ctr {μ μ' : R.Mark} {k k' : Fin R.N} (h : (μ, k) ≠ (μ', k')) :
    R.g ≤ supDist (R.ctr μ k) (R.ctr μ' k') := by
  have h₀ := R.scales
  by_cases hμ : μ = μ'
  · subst hμ
    have hk : k ≠ k' := fun hk => h (by rw [hk])
    have h₁ := dep_add_le k
    have h₂ := dep_add_le k'
    have h₃ := rho_ctr μ k
    have h₄ := rho_ctr μ k'
    have h₅ := R.rho_le_add (R.ctr μ k) (R.ctr μ k')
    have h₆ := R.rho_le_add' (R.ctr μ k) (R.ctr μ k')
    rcases lt_or_gt_of_ne hk with hk | hk
    · have := dep_add_le_of_lt hk; omega
    · have := dep_add_le_of_lt hk; omega
  · have h₁ := le_supDist_ctr_of_ne hμ k k'
    omega

/-- **Fact 6.** The `(w + s + r₀)`-neighborhood of a failed candidate lies deep inside, if the candidates are
separated. -/
theorem le_lev_of_failed [NeZero L] (hg : R.Separated) {μ : R.Mark} {k : Fin R.N} (hk : k < σ μ)
    (h : p ∈ thicken (R.Sq μ k) (R.w + R.s + R.r₀)) : R.Occ σ p ∧ 40 ≤ R.lev σ p := by
  obtain ⟨q, hq, h₁⟩ := mem_thicken.mp h
  have h₂ : supDist q (R.ctr μ k) ≤ R.w := (mem_filter_univ q).mp hq
  have h₃ := SeparatedSigns.supDist_triangle p q (R.ctr μ k)
  have h₄ := supDist_le_dist p q
  exact le_lev_of_failed_sup hg hk (by omega)

/-- **Fact 6.** The neighborhoods of different candidates, failed or not, are disjoint, if the candidates are
separated. -/
theorem disjoint_thicken_Sq [NeZero L] (hg : R.Separated) {μ μ' : R.Mark} {k k' : Fin R.N}
    (h : (μ, k) ≠ (μ', k')) :
    Disjoint (thicken (R.Sq μ k) (R.w + R.s + R.r₀)) (thicken (R.Sq μ' k') (R.w + R.s + R.r₀)) := by
  refine disjoint_thicken fun x hx y hy => ?_
  have h₀ := R.scales
  have h₁ : supDist x (R.ctr μ k) ≤ R.w := (mem_filter_univ x).mp hx
  have h₂ : supDist y (R.ctr μ' k') ≤ R.w := (mem_filter_univ y).mp hy
  have h₃ := le_supDist_ctr h
  have h₄ := SeparatedSigns.supDist_triangle (R.ctr μ k) x (R.ctr μ' k')
  have h₅ := SeparatedSigns.supDist_triangle x y (R.ctr μ' k')
  have h₆ := supDist_le_dist x y
  rw [SeparatedSigns.supDist_comm (R.ctr μ k) x] at h₄
  omega

/-- **Fact 6.** The neighborhoods of candidates at different marks are disjoint, for every spacing. -/
theorem disjoint_thicken_Sq_of_ne [NeZero L] {μ μ' : R.Mark} (h : μ ≠ μ') (k k' : Fin R.N) :
    Disjoint (thicken (R.Sq μ k) (R.w + R.s + R.r₀)) (thicken (R.Sq μ' k') (R.w + R.s + R.r₀)) := by
  refine disjoint_thicken fun x hx y hy => ?_
  have h₀ := R.scales
  have h₁ : supDist x (R.ctr μ k) ≤ R.w := (mem_filter_univ x).mp hx
  have h₂ : supDist y (R.ctr μ' k') ≤ R.w := (mem_filter_univ y).mp hy
  have h₃ := le_supDist_ctr_of_ne h k k'
  have h₄ := SeparatedSigns.supDist_triangle (R.ctr μ k) x (R.ctr μ' k')
  have h₅ := SeparatedSigns.supDist_triangle x y (R.ctr μ' k')
  have h₆ := supDist_le_dist x y
  rw [SeparatedSigns.supDist_comm (R.ctr μ k) x] at h₄
  omega

end Levels

/-! ### The arc of a site -/

section Arcs
variable {R : RingData L} {σ : R.Choice} {p q : Site L} {f : Fin 4} {t : ℤ}

theorem pos_mono (f : Fin 4) {i j : Fin R.K} (h : i ≤ j) : R.pos f i ≤ R.pos f j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have := R.gap f i j h; omega

/-- The marks up to `t` are the first `cnt f t` marks. -/
theorem pos_le_iff (i : Fin R.K) : R.pos f i ≤ t ↔ (i : ℕ) < R.cnt f t := by
  constructor
  · intro h
    have h₁ : Iic i ⊆ ({j | R.pos f j ≤ t} : Finset (Fin R.K)) := fun j hj =>
      (mem_filter_univ j).mpr ((pos_mono f (mem_Iic.mp hj)).trans h)
    have h₂ := card_le_card h₁
    rw [Fin.card_Iic] at h₂
    exact h₂
  · intro h
    by_contra hcon
    have h₁ : ({j | R.pos f j ≤ t} : Finset (Fin R.K)) ⊆ Iio i := fun j hj =>
      mem_Iio.mpr (lt_of_not_ge fun hij => hcon ((pos_mono f hij).trans ((mem_filter_univ j).mp hj)))
    have h₂ := card_le_card h₁
    rw [Fin.card_Iio] at h₂
    exact absurd h (not_lt.mpr h₂)

theorem cnt_le (f : Fin 4) (t : ℤ) : R.cnt f t ≤ R.K :=
  (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])

theorem cnt_eq_K (h : R.pos f R.lstMark ≤ t) : R.cnt f t = R.K := by
  have h₁ := (pos_le_iff R.lstMark).mp h
  have h₂ := R.cnt_le f t
  have h₃ := R.one_le_K
  simp only [lstMark] at h₁
  omega

theorem cnt_eq_zero (h : t < R.pos f R.fstMark) : R.cnt f t = 0 := by
  by_contra h₁
  exact absurd ((pos_le_iff R.fstMark).mpr (Nat.pos_of_ne_zero h₁)) (not_le.mpr h)

theorem arcOf_zero (f : Fin 4) : R.arcOf f 0 = .inr (cneg f) := by simp [arcOf]

theorem arcOf_K (f : Fin 4) : R.arcOf f R.K = .inr (cpos f) := by
  have := R.one_le_K
  rw [arcOf, dif_neg (by omega), if_neg (by omega)]

theorem arcOf_of_lt {m : ℕ} (h₁ : 1 ≤ m) (h₂ : m < R.K) : R.arcOf f m = .inl (f, ⟨m - 1, by omega⟩) :=
  dif_pos ⟨h₁, h₂⟩

theorem arcOf_cnt_of_gt (h : R.r < t + 10 * R.u) : R.arcOf f (R.cnt f t) = .inr (cpos f) := by
  rw [cnt_eq_K (by have := R.pos_le f R.lstMark; omega), arcOf_K]

theorem arcOf_cnt_of_lt (h : t + R.r < 10 * R.u) : R.arcOf f (R.cnt f t) = .inr (cneg f) := by
  rw [cnt_eq_zero (by have := R.pos_le f R.fstMark; omega), arcOf_zero]

theorem cneg_ne_cpos (f : Fin 4) : cneg f ≠ cpos f := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;> decide

theorem arcOf_eq_cpos_iff {m : ℕ} (hm : m ≤ R.K) : R.arcOf f m = .inr (cpos f) ↔ m = R.K := by
  have h₀ := R.one_le_K
  constructor
  · intro h
    by_contra hne
    rcases Nat.eq_zero_or_pos m with rfl | h₁
    · rw [arcOf_zero, Sum.inr.injEq] at h
      exact cneg_ne_cpos f h
    · rw [arcOf_of_lt h₁ (by omega)] at h
      exact absurd h Sum.inl_ne_inr
  · rintro rfl; exact arcOf_K f

theorem arcOf_eq_cneg_iff {m : ℕ} (hm : m ≤ R.K) : R.arcOf f m = .inr (cneg f) ↔ m = 0 := by
  constructor
  · intro h
    by_contra hne
    rcases hm.lt_or_eq with h₁ | rfl
    · rw [arcOf_of_lt (Nat.pos_of_ne_zero hne) h₁] at h
      exact absurd h Sum.inl_ne_inr
    · rw [arcOf_K, Sum.inr.injEq] at h
      exact cneg_ne_cpos f h.symm
  · rintro rfl; exact arcOf_zero f

/-- The last mark before a tangential coordinate is an end of the arc. -/
theorem end_before {m : ℕ} (h₁ : 1 ≤ m) (h₂ : m ≤ R.K) :
    (f, (⟨m - 1, by omega⟩ : Fin R.K)) = (R.ends (R.arcOf f m)).1 ∨
      (f, (⟨m - 1, by omega⟩ : Fin R.K)) = (R.ends (R.arcOf f m)).2 := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · left; rw [arcOf_of_lt h₁ h₂]; rfl
  · rw [arcOf_K]
    obtain rfl | rfl | rfl | rfl := fin4 f
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]

/-- The first mark after a tangential coordinate is an end of the arc. -/
theorem end_after {m : ℕ} (h : m < R.K) :
    (f, (⟨m, h⟩ : Fin R.K)) = (R.ends (R.arcOf f m)).1 ∨
      (f, (⟨m, h⟩ : Fin R.K)) = (R.ends (R.arcOf f m)).2 := by
  rcases Nat.eq_zero_or_pos m with rfl | h₁
  · rw [arcOf_zero]
    obtain rfl | rfl | rfl | rfl := fin4 f
    exacts [.inr rfl, .inl rfl, .inl rfl, .inr rfl]
  · right
    rw [arcOf_of_lt h₁ h]
    exact Prod.ext rfl (Fin.ext (by simp only [ends, hi]; omega))

theorem nrm_face (p : Site L) : R.nrm (R.face p) p = R.rho p := by
  have h := R.rho_eq_max (p := p)
  unfold face
  split_ifs with h₁ h₂ h₃
  · exact h₁
  · exact h₂
  · exact h₃
  · simp only [nrm_zero, nrm_one, nrm_two, nrm_three] at *
    omega

/-- The arc can be computed with the coordinates of every face for which the normal coordinate is larger than
`r - 10 u`. In particular it does not depend on the choice of the face of a corner point. -/
theorem sec_eq (h : R.r < R.nrm f p + 10 * R.u) : R.sec p = R.arcOf f (R.cnt f (R.tan f p)) := by
  have h₀ := R.scales
  have h₁ := R.nrm_face p
  have h₂ := R.nrm_le_rho f p
  unfold sec
  generalize R.face p = f' at *
  obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at * <;>
    first
      | rfl
      | (exfalso; omega)
      | (rw [arcOf_cnt_of_gt (by omega), arcOf_cnt_of_gt (by omega)]; rfl)
      | (rw [arcOf_cnt_of_gt (by omega), arcOf_cnt_of_lt (by omega)]; rfl)
      | (rw [arcOf_cnt_of_lt (by omega), arcOf_cnt_of_gt (by omega)]; rfl)
      | (rw [arcOf_cnt_of_lt (by omega), arcOf_cnt_of_lt (by omega)]; rfl)

/-- **The arcs inside a face.** For `rho p > r - 10 u` the site `p` belongs to `inl (f, i)` if and only if it
lies on the face `f` with tangential coordinate between the marks `i` and `i + 1`. -/
theorem sec_eq_inl_iff (h : R.r < R.rho p + 10 * R.u) {i : Fin (R.K - 1)} : R.sec p = .inl (f, i) ↔
    R.nrm f p = R.rho p ∧ R.pos f (R.lo i) ≤ R.tan f p ∧ R.tan f p < R.pos f (R.hi i) := by
  have hiK := i.isLt
  constructor
  · intro hs
    have h₁ := R.nrm_face p
    have h₂ := R.cnt_le (R.face p) (R.tan (R.face p) p)
    unfold sec at hs
    generalize R.face p = f' at *
    rcases Nat.eq_zero_or_pos (R.cnt f' (R.tan f' p)) with h₃ | h₃
    · rw [h₃, arcOf_zero] at hs
      exact absurd hs Sum.inr_ne_inl
    rcases h₂.lt_or_eq with h₂ | h₂
    · rw [arcOf_of_lt h₃ h₂, Sum.inl.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      have hs := congrArg Fin.val hs
      dsimp only at hs
      refine ⟨h₁, (pos_le_iff _).mpr ?_, not_le.mp fun h₄ => ?_⟩
      · simp only [lo]; omega
      · have := (pos_le_iff _).mp h₄
        simp only [hi] at this
        omega
    · rw [h₂, arcOf_K] at hs
      exact absurd hs Sum.inr_ne_inl
  · rintro ⟨h₁, h₂, h₃⟩
    rw [sec_eq (f := f) (by omega)]
    have h₄ := (pos_le_iff _).mp h₂
    have h₅ : ¬ (R.hi i : ℕ) < R.cnt f (R.tan f p) := fun h => not_le.mpr h₃ ((pos_le_iff _).mpr h)
    simp only [lo, hi] at h₄ h₅
    have h₆ : R.cnt f (R.tan f p) = i + 1 := by omega
    rw [arcOf_of_lt (by omega) (by omega), Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩

/-- **The corner arcs**, beyond the last mark of a face. -/
theorem sec_eq_cpos_iff (h : R.r < R.rho p + 10 * R.u) (hf : R.nrm f p = R.rho p) :
    R.sec p = .inr (cpos f) ↔ R.pos f R.lstMark ≤ R.tan f p := by
  rw [sec_eq (f := f) (by omega), arcOf_eq_cpos_iff (R.cnt_le _ _)]
  refine ⟨fun h₁ => (pos_le_iff _).mpr ?_, cnt_eq_K⟩
  have := R.one_le_K
  simp only [lstMark]
  omega

/-- **The corner arcs**, before the first mark of a face. -/
theorem sec_eq_cneg_iff (h : R.r < R.rho p + 10 * R.u) (hf : R.nrm f p = R.rho p) :
    R.sec p = .inr (cneg f) ↔ R.tan f p < R.pos f R.fstMark := by
  rw [sec_eq (f := f) (by omega), arcOf_eq_cneg_iff (R.cnt_le _ _)]
  refine ⟨fun h₁ => not_le.mp fun h₂ => ?_, cnt_eq_zero⟩
  have := (pos_le_iff _).mp h₂
  simp only [fstMark] at this
  omega

/-- A site of a corner arc lies beyond the last mark line of the face where the corner is the positive end.
This holds also for the sites of the arc on the other face. -/
theorem pos_le_tan_of_corner (h : R.r < R.rho p + 10 * R.u) (hs : R.sec p = .inr (cpos f)) :
    R.pos f R.lstMark ≤ R.tan f p := by
  have h₀ := R.scales
  have h₁ := R.nrm_face p
  have h₂ := R.pos_le f R.lstMark
  by_cases hf : R.nrm f p = R.rho p
  · exact (sec_eq_cpos_iff h hf).mp hs
  have h₃ := R.cnt_le (R.face p) (R.tan (R.face p) p)
  unfold sec at hs
  generalize R.face p = f' at *
  rcases Nat.eq_zero_or_pos (R.cnt f' (R.tan f' p)) with h₄ | h₄
  · rw [h₄, arcOf_zero, Sum.inr.injEq] at hs
    obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
      simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at * <;>
      first
        | exact absurd hs (by decide)
        | omega
  rcases h₃.lt_or_eq with h₃ | h₃
  · rw [arcOf_of_lt h₄ h₃] at hs
    exact absurd hs Sum.inl_ne_inr
  · rw [h₃, arcOf_K, Sum.inr.injEq] at hs
    obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
      simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at * <;>
      first
        | exact absurd hs (by decide)
        | omega

/-- A site of a corner arc lies before the first mark line of the face where the corner is the negative
end. -/
theorem tan_lt_pos_of_corner (h : R.r < R.rho p + 10 * R.u) (hs : R.sec p = .inr (cneg f)) :
    R.tan f p < R.pos f R.fstMark := by
  have h₀ := R.scales
  have h₁ := R.nrm_face p
  have h₂ := R.pos_le f R.fstMark
  by_cases hf : R.nrm f p = R.rho p
  · exact (sec_eq_cneg_iff h hf).mp hs
  have h₃ := R.cnt_le (R.face p) (R.tan (R.face p) p)
  unfold sec at hs
  generalize R.face p = f' at *
  rcases Nat.eq_zero_or_pos (R.cnt f' (R.tan f' p)) with h₄ | h₄
  · rw [h₄, arcOf_zero, Sum.inr.injEq] at hs
    obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
      simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at * <;>
      first
        | exact absurd hs (by decide)
        | omega
  rcases h₃.lt_or_eq with h₃ | h₃
  · rw [arcOf_of_lt h₄ h₃] at hs
    exact absurd hs Sum.inl_ne_inr
  · rw [h₃, arcOf_K, Sum.inr.injEq] at hs
    obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 f' <;>
      simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at * <;>
      first
        | exact absurd hs (by decide)
        | omega

/-- The sites of the corner arcs are within `40 u` of the corner in both coordinates. -/
theorem corner_coords (h : R.r < R.rho p + 10 * R.u) {j : Fin 4} (hs : R.sec p = .inr j) :
    (j = 0 → R.r ≤ R.X p + 40 * R.u ∧ R.r ≤ R.Y p + 40 * R.u) ∧
    (j = 1 → R.X p + R.r ≤ 40 * R.u ∧ R.r ≤ R.Y p + 40 * R.u) ∧
    (j = 2 → R.X p + R.r ≤ 40 * R.u ∧ R.Y p + R.r ≤ 40 * R.u) ∧
    (j = 3 → R.r ≤ R.X p + 40 * R.u ∧ R.Y p + R.r ≤ 40 * R.u) := by
  have hK := R.one_le_K
  have h₁ (f : Fin 4) (hf : R.sec p = .inr (cpos f)) : R.r ≤ R.tan f p + 40 * R.u := by
    have := pos_le_tan_of_corner h hf
    have := R.le_lst f R.lstMark (by simp only [lstMark]; omega)
    omega
  have h₂ (f : Fin 4) (hf : R.sec p = .inr (cneg f)) : R.tan f p + R.r ≤ 40 * R.u := by
    have := tan_lt_pos_of_corner h hf
    have := R.fst_le f R.fstMark rfl
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact ⟨h₁ 1 hs, h₁ 0 hs⟩
  · exact ⟨h₂ 1 hs, h₁ 2 hs⟩
  · exact ⟨h₂ 3 hs, h₂ 2 hs⟩
  · exact ⟨h₁ 3 hs, h₂ 0 hs⟩

/-- **Length of the arcs.** Two sites of one arc near the square are at distance at most `41 u`. -/
theorem supDist_le_of_sec_eq (hpq : R.sec p = R.sec q)
    (hp : R.r ≤ R.rho p + 4 * (R.N * R.g) ∧ R.rho p ≤ R.r + 30 * R.hmax)
    (hq : R.r ≤ R.rho q + 4 * (R.N * R.g) ∧ R.rho q ≤ R.r + 30 * R.hmax) : supDist p q ≤ 41 * R.u := by
  have h₀ := R.scales
  rcases hs : R.sec p with ⟨f, i⟩ | j
  · obtain ⟨h₁, h₂, h₃⟩ := (sec_eq_inl_iff (by omega)).mp hs
    obtain ⟨h₄, h₅, h₆⟩ := (sec_eq_inl_iff (by omega)).mp (hpq.symm.trans hs)
    have h₇ := R.gap_le f (R.lo i) (R.hi i) rfl
    have h₈ := R.supDist_le_face f p q
    omega
  · have h₁ := corner_coords (p := p) (by omega) hs
    have h₂ := corner_coords (p := q) (by omega) (hpq.symm.trans hs)
    have h₃ := R.rho_eq_max (p := p)
    have h₄ := R.rho_eq_max (p := q)
    have h₅ := R.supDist_le_max p q
    obtain rfl | rfl | rfl | rfl := fin4 j
    · have := h₁.1 rfl; have := h₂.1 rfl; omega
    · have := h₁.2.1 rfl; have := h₂.2.1 rfl; omega
    · have := h₁.2.2.1 rfl; have := h₂.2.2.1 rfl; omega
    · have := h₁.2.2.2 rfl; have := h₂.2.2.2 rfl; omega

end Arcs

/-! ### Fact 2: sites of the band -/

section Band
variable {R : RingData L} {σ : R.Choice} {p q : Site L} {f : Fin 4}

/-- Sites with level at least `-30` have `v ≥ -30 H ≥ -30 hmax`. -/
theorem neg_le_v_of_le_lev (hp : R.Occ σ p) (hl : -30 ≤ R.lev σ p) :
    -(30 * R.H σ p) ≤ R.v σ p ∧ -(30 * R.hmax : ℝ) ≤ R.v σ p := by
  have h₁ : -(30 * R.H σ p) ≤ R.v σ p := by
    rw [v_eq_lev_mul hp]
    linarith [mul_le_mul_of_nonneg_right hl (R.H_pos σ p).le]
  have h₂ := R.H_le_hmax σ p
  exact ⟨h₁, by linarith⟩

/-- Sites with level at least `-30` do not lie far outside of the square of radius `r`. -/
theorem rho_le_of_le_lev (hp : R.Occ σ p) (hl : -30 ≤ R.lev σ p) : R.rho p ≤ R.r + 30 * R.hmax := by
  have h₁ := (neg_le_v_of_le_lev hp hl).2
  have h₂ := R.h_nonneg σ p
  rw [v] at h₁
  have : (R.rho p : ℝ) ≤ R.r + 30 * R.hmax := by linarith
  exact_mod_cast this

/-- **Fact 2, heights.** In the band `|v| ≤ 30 hmax` and `|v| ≤ 3 z / 20`. -/
theorem abs_v_le_of_band (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) :
    |R.v σ p| ≤ 30 * R.hmax ∧ |R.v σ p| ≤ 3 / 20 * R.z σ p := by
  have h₁ : |R.v σ p| ≤ 30 * R.H σ p := by
    rw [abs_v_eq hp]
    exact mul_le_mul_of_nonneg_right hl (R.H_pos σ p).le
  have h₂ : (R.w : ℝ) ≤ R.z σ p := by exact_mod_cast hp.le
  have h₃ := R.H_le_hmax σ p
  have h₄ := R.H_le σ p
  constructor <;> linarith

/-- The band is close to the square of radius `r`. -/
theorem rho_of_band (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) :
    R.r ≤ R.rho p + R.N * R.g + 30 * R.hmax ∧ R.rho p ≤ R.r + 30 * R.hmax := by
  have h₁ := abs_le.mp (abs_v_le_of_band hp hl).1
  have h₂ := R.h_nonneg σ p
  have h₃ := R.h_le σ p
  rw [v] at h₁
  constructor
  · have : (R.r : ℝ) ≤ R.rho p + R.N * R.g + 30 * R.hmax := by linarith
    exact_mod_cast this
  · have : (R.rho p : ℝ) ≤ R.r + 30 * R.hmax := by linarith
    exact_mod_cast this

/-- The descriptions of the arcs in `sec_eq_inl_iff`, `sec_eq_cpos_iff` and `sec_eq_cneg_iff` apply to the
band. -/
theorem lt_rho_of_band (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) : R.r < R.rho p + 10 * R.u := by
  have h₀ := R.scales
  have h₁ := rho_of_band hp hl
  omega

/-- **Fact 2, tangential distances.** In the band the tangential distance to every mark line of the face is at
least `z / 2`. -/
theorem z_le_tan_sub (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hf : R.nrm f p = R.rho p) (i : Fin R.K) :
    R.z σ p ≤ 2 * (R.tan f p - R.pos f i).natAbs := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨hv₁, hv₂⟩ := abs_v_le_of_band hp hl
  obtain ⟨hρ₁, hρ₂⟩ := rho_of_band hp hl
  have h₀ := R.scales
  obtain ⟨-, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R.scales_real
  have hz : R.w < R.z σ p := hp
  have hd := dep_add_le (σ (f, i))
  -- the normal distance to the center of the opening is at least `z`
  have h₁ : R.z σ p ≤ supDist p (R.ctr (f, i) (σ (f, i))) := z_le (f, i)
  have h₂ := R.supDist_le_face f p (R.ctr (f, i) (σ (f, i)))
  have h₃ : R.nrm f (R.ctr (f, i) (σ (f, i))) = _ := nrm_ctr (f, i) (σ (f, i))
  have h₄ : R.tan f (R.ctr (f, i) (σ (f, i))) = R.pos f i := tan_ctr (f, i) (σ (f, i))
  rw [h₃, h₄, hf] at h₂
  have h₅ : (R.z σ p : ℤ) ≤ |(R.rho p : ℤ) - (R.r - R.dep (σ (f, i)))| := by
    rw [Int.abs_eq_natAbs]
    omega
  have h₅ : (R.z σ p : ℝ) ≤ |(R.rho p : ℝ) - (R.r - R.dep (σ (f, i)))| := by exact_mod_cast h₅
  have h₆ : (R.rho p : ℝ) - (R.r - R.dep (σ (f, i))) = (R.dep (σ (f, i)) - R.h σ p) - R.v σ p := by
    rw [v]
    ring
  have h₇ : 17 / 20 * (R.z σ p : ℝ) ≤ |(R.dep (σ (f, i)) : ℝ) - R.h σ p| := by
    rw [h₆] at h₅
    have := h₅.trans (abs_sub _ _)
    linarith
  -- so `z` is small, and `h` is the depth of the opening
  have h₈ : |(R.dep (σ (f, i)) : ℝ) - R.h σ p| ≤ R.N * R.g := by
    have e₁ := R.h_nonneg σ p
    have e₂ := R.h_le σ p
    have e₃ : (R.dep (σ (f, i)) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast hd
    have e₄ : (0 : ℝ) ≤ R.dep (σ (f, i)) := Nat.cast_nonneg _
    have e₅ : (0 : ℝ) ≤ R.g := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₉ : R.z σ p ≤ 2 * (R.N * R.g) := by
    have : (R.z σ p : ℝ) ≤ 2 * (R.N * R.g) := by linarith
    exact_mod_cast this
  have e₁ := R.supDist_le_face f p (R.mark (f, i))
  have e₂ : R.nrm f (R.mark (f, i)) = R.r := nrm_mark (f, i)
  have e₃ : R.tan f (R.mark (f, i)) = R.pos f i := tan_mark (f, i)
  rw [e₂, e₃, hf] at e₁
  have e₄ : R.h σ p = R.dep (σ (f, i)) := h_eq_dep (by omega)
  rw [e₄, sub_self, abs_zero] at h₇
  have e₅ : (R.w : ℝ) < R.z σ p := by exact_mod_cast hz
  linarith

/-- The marks next to a site near the square are within `41 u` in the tangential direction. -/
theorem tan_sub_end_le (hρ : R.rho p ≤ R.r + 30 * R.hmax) (hf : R.nrm f p = R.rho p) (i : Fin R.K)
    (h : (i : ℕ) + 1 = R.cnt f (R.tan f p) ∨ (i : ℕ) = R.cnt f (R.tan f p)) :
    (R.tan f p - R.pos f i).natAbs ≤ 41 * R.u := by
  have h₀ := R.scales
  have h₁ := R.rho_eq f p
  have h₂ := R.cnt_le f (R.tan f p)
  have h₃ (j : Fin R.K) := pos_le_iff (R := R) (f := f) (t := R.tan f p) j
  have hi := i.isLt
  generalize R.cnt f (R.tan f p) = m at *
  rcases h with h | h
  · have h₄ := (h₃ i).mpr (by omega)
    rcases h₂.lt_or_eq with h₅ | h₅
    · have h₆ := R.gap_le f i ⟨m, h₅⟩ h.symm
      have h₇ : ¬ R.pos f ⟨m, h₅⟩ ≤ R.tan f p := fun h' => absurd ((h₃ _).mp h') (lt_irrefl m)
      omega
    · have h₆ := R.le_lst f i (h.trans h₅)
      omega
  · have h₄ : ¬ R.pos f i ≤ R.tan f p := fun h' => absurd ((h₃ _).mp h') (by omega)
    rcases Nat.eq_zero_or_pos m with h₅ | h₅
    · have h₆ := R.fst_le f i (h.trans h₅)
      omega
    · have h₆ := R.gap_le f ⟨m - 1, by omega⟩ i (by dsimp only; omega)
      have h₇ := (h₃ ⟨m - 1, by omega⟩).mpr (by dsimp only; omega)
      omega

/-- For a site of the band on the face `f`, a bound for the tangential distance to a mark of `f` is a bound
for the distance to the center of the opening at this mark, if it is not too small. -/
theorem supDist_ctr_le_of_band (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hf : R.nrm f p = R.rho p)
    (i : Fin R.K) {n : ℕ} (hn : R.N * R.g + 30 * R.hmax ≤ n) (h : (R.tan f p - R.pos f i).natAbs ≤ n) :
    supDist p (R.ctr (f, i) (σ (f, i))) ≤ n := by
  obtain ⟨hρ₁, hρ₂⟩ := rho_of_band hp hl
  have h₁ := R.supDist_le_face f p (R.ctr (f, i) (σ (f, i)))
  have h₂ : R.nrm f (R.ctr (f, i) (σ (f, i))) = _ := nrm_ctr (f, i) (σ (f, i))
  have h₃ : R.tan f (R.ctr (f, i) (σ (f, i))) = R.pos f i := tan_ctr (f, i) (σ (f, i))
  have h₄ := dep_add_le (σ (f, i))
  rw [h₂, h₃, hf] at h₁
  omega

/-- The distance from a site of the band to the openings is at most `41 u`. -/
theorem z_le_of_band (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) : R.z σ p ≤ 41 * R.u := by
  have h₀ := R.scales
  have h₁ := (rho_of_band hp hl).2
  have h₂ := R.nrm_face p
  have h₃ := R.cnt_le (R.face p) (R.tan (R.face p) p)
  rcases Nat.eq_zero_or_pos (R.cnt (R.face p) (R.tan (R.face p) p)) with h₄ | h₄
  · exact (z_le (R.face p, ⟨0, R.one_le_K⟩)).trans (supDist_ctr_le_of_band hp hl h₂ _ (by omega)
      (tan_sub_end_le h₁ h₂ _ (.inr h₄.symm)))
  · exact (z_le (R.face p, ⟨R.cnt (R.face p) (R.tan (R.face p) p) - 1, by omega⟩)).trans
      (supDist_ctr_le_of_band hp hl h₂ _ (by omega)
        (tan_sub_end_le h₁ h₂ _ (.inl (by dsimp only; omega))))

/-- A site of the band near an opening lies on the face of this opening. -/
theorem nrm_eq_rho_of_near (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) {j : Fin R.K}
    (hj : R.z σ p = supDist p (R.ctr (f, j) (σ (f, j)))) (hz : R.z σ p < 9 * R.u) :
    R.nrm f p = R.rho p ∧ (R.tan f p - R.pos f j).natAbs ≤ R.z σ p := by
  haveI := R.neZero
  have h₀ := R.scales
  obtain ⟨hρ₁, hρ₂⟩ := rho_of_band hp hl
  have h₂ : R.nrm f (R.ctr (f, j) (σ (f, j))) = _ := nrm_ctr (f, j) (σ (f, j))
  have h₃ : R.tan f (R.ctr (f, j) (σ (f, j))) = R.pos f j := tan_ctr (f, j) (σ (f, j))
  have h₄ := dep_add_le (σ (f, j))
  have h₅ := rho_ctr (f, j) (σ (f, j))
  have h₆ := R.supDist_eq_face f (p := p) (q := R.ctr (f, j) (σ (f, j))) (by omega)
  rw [h₂, h₃, ← hj] at h₆
  have h₇ : (R.nrm f p - (R.r - R.dep (σ (f, j)))).natAbs ≤ R.z σ p := h₆ ▸ le_max_left _ _
  have h₈ : (R.tan f p - R.pos f j).natAbs ≤ R.z σ p := h₆ ▸ le_max_right _ _
  have h₉ := R.pos_le f j
  clear h₂ h₃ h₆ hj
  have e₁ : 0 < R.nrm f p := by clear h₈ h₉ hρ₁ hρ₂; omega
  have e₂ : (R.tan f p).natAbs < R.rho p := by clear h₇ e₁ hρ₂; omega
  have e₃ := R.rho_eq f p
  exact ⟨by clear h₀ hρ₁ hρ₂ h₄ h₅ h₇ h₈ h₉; omega, h₈⟩

/-- **The nearest opening.** For a site of the band the opening at one of the ends of its arc is at most eight
times as far as the nearest opening. -/
theorem exists_end_near (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) :
    ∃ μ, (μ = (R.ends (R.sec p)).1 ∨ μ = (R.ends (R.sec p)).2) ∧
      supDist p (R.ctr μ (σ μ)) ≤ 8 * R.z σ p := by
  have h₀ := R.scales
  obtain ⟨hρ₁, hρ₂⟩ := rho_of_band hp hl
  rcases le_or_gt (9 * R.u) (R.z σ p) with hz | hz
  · -- far from all openings
    have hf := R.nrm_face p
    have h₂ := R.cnt_le (R.face p) (R.tan (R.face p) p)
    have h₃ : R.sec p = R.arcOf (R.face p) (R.cnt (R.face p) (R.tan (R.face p) p)) := rfl
    rw [h₃]
    rcases Nat.eq_zero_or_pos (R.cnt (R.face p) (R.tan (R.face p) p)) with h₅ | h₅
    · refine ⟨_, end_after (by have := R.one_le_K; omega), ?_⟩
      exact (supDist_ctr_le_of_band hp hl hf _ (by omega)
        (tan_sub_end_le hρ₂ hf _ (.inr rfl))).trans (by omega)
    · refine ⟨_, end_before h₅ h₂, ?_⟩
      exact (supDist_ctr_le_of_band hp hl hf _ (by omega)
        (tan_sub_end_le hρ₂ hf _ (.inl (by dsimp only; omega)))).trans (by omega)
  · -- near an opening
    obtain ⟨⟨f, j⟩, hj⟩ := R.exists_z σ p
    obtain ⟨hf, h₁₀⟩ := nrm_eq_rho_of_near hp hl hj hz
    rw [sec_eq (f := f) (by omega)]
    have h₉ := R.cnt_le f (R.tan f p)
    have hlt (i : Fin R.K) := pos_le_iff (R := R) (f := f) (t := R.tan f p) i
    generalize hm : R.cnt f (R.tan f p) = m at *
    have hjK := j.isLt
    rcases lt_trichotomy (j : ℕ) m with h | h | h
    · refine ⟨_, end_before (by omega) h₉, ?_⟩
      have h₁₁ := (hlt ⟨m - 1, by omega⟩).mpr (by dsimp only; omega)
      rcases Nat.lt_or_ge j (m - 1) with h' | h'
      · have h₁₂ := R.gap f j ⟨m - 1, by omega⟩ h'
        exact supDist_ctr_le_of_band hp hl hf _ (by omega) (by omega)
      · have h₁₂ : (⟨m - 1, by omega⟩ : Fin R.K) = j := Fin.ext (by dsimp only; omega)
        rw [h₁₂, ← hj]
        omega
    · refine ⟨_, end_after (by omega), ?_⟩
      have h₁₂ : (⟨m, by omega⟩ : Fin R.K) = j := Fin.ext h.symm
      rw [h₁₂, ← hj]
      omega
    · refine ⟨_, end_after (by omega), ?_⟩
      have h₁₁ : ¬ R.pos f ⟨m, by omega⟩ ≤ R.tan f p := fun h' => by
        have := (hlt _).mp h'
        dsimp only at this
        omega
      have h₁₂ := R.gap f ⟨m, by omega⟩ j h
      exact supDist_ctr_le_of_band hp hl hf _ (by omega) (by omega)

/-! ### Facts 3 and 8: arcs and mark lines -/

/-- **Fact 8, all mark lines.** Let `p` lie in the band, on the face `f` or on an adjacent face. Then `p` is
at distance at least `z / 10` from every site on the other side of a mark line of `f`. The sites on the line
belong to the side with the larger tangential coordinate. -/
theorem mark_line_sup (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hf : -(R.rho p : ℤ) < R.nrm f p)
    {i : Fin R.K} (h : ¬(R.pos f i ≤ R.tan f p ↔ R.pos f i ≤ R.tan f q)) :
    R.z σ p ≤ 10 * supDist p q := by
  haveI := R.neZero
  have h₀ := R.scales
  have h₁ := rho_of_band hp hl
  have h₂ := z_le_of_band hp hl
  by_contra hcon
  have h₃ := R.rho_le_add' p q
  have h₄ : (R.tan f p - R.tan f q).natAbs ≤ supDist p q := by
    rw [R.supDist_eq_face f (by omega)]
    exact le_max_right _ _
  have h₅ : (R.tan f p - R.pos f i).natAbs ≤ supDist p q := (natAbs_sub_le_of_cross h).trans h₄
  clear h h₃ h₄
  by_cases h₆ : R.nrm f p = R.rho p
  · have h₇ := z_le_tan_sub hp hl h₆ i
    omega
  · have h₇ := R.rho_eq f p
    have h₈ := R.pos_le f i
    have h₉ : (R.tan f p).natAbs = R.rho p := by omega
    clear h₆ h₇ hf
    omega

/-- **Fact 3, main form.** A site at distance less than `z p / 10` from a site `p` of the band lies in the
same arc, and it is not in the middle of the square. -/
theorem sec_eq_of_supDist_lt (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (h : 10 * supDist p q < R.z σ p) :
    R.sec q = R.sec p ∧ R.r < R.rho q + 10 * R.u := by
  haveI := R.neZero
  have h₀ := R.scales
  have h₁ := rho_of_band hp hl
  have h₂ := z_le_of_band hp hl
  have h₃ := R.rho_le_add p q
  have h₄ := R.rho_le_add' p q
  have h₅ := R.nrm_face p
  have h₆ := R.supDist_eq_face (R.face p) (p := p) (q := q) (by omega)
  refine ⟨?_, by omega⟩
  rw [sec_eq (p := p) (f := R.face p) (by omega), sec_eq (p := q) (f := R.face p) (by omega)]
  congr 1
  refine congrArg card (filter_congr fun i _ => ?_)
  by_contra h₇
  have := mark_line_sup (q := q) hp hl (f := R.face p) (i := i) (by omega) fun h₈ => h₇ h₈.symm
  omega

/-- **Fact 3.** A site `p` of the band is at distance at least `(w + z p) / 20` from every site of another arc
and from the middle of the square. The other site may be occupied or not, and it may have any level. -/
theorem arc_separation_sup (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30)
    (h : R.sec q ≠ R.sec p ∨ R.rho q + 10 * R.u ≤ R.r) : R.w + R.z σ p ≤ 20 * supDist p q := by
  have hz : R.w < R.z σ p := hp
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := sec_eq_of_supDist_lt (q := q) hp hl (by omega)
  rcases h with h | h
  · exact h h₁
  · omega

/-- **Fact 8, arcs inside a face.** A site `p` of the band in the arc `inl (f, i)` is at distance at least
`(w + z p) / 20` from every site outside the strip between the two mark lines. -/
theorem strip_separation_sup (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) {i : Fin (R.K - 1)}
    (hs : R.sec p = .inl (f, i))
    (h : ¬(R.pos f (R.lo i) ≤ R.tan f q ∧ R.tan f q < R.pos f (R.hi i))) :
    R.w + R.z σ p ≤ 20 * supDist p q := by
  have hz : R.w < R.z σ p := hp
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := sec_eq_of_supDist_lt (q := q) hp hl (by omega)
  exact h ((sec_eq_inl_iff h₂).mp (h₁.trans hs)).2

/-- **Fact 8, corner arcs.** A site `p` of the band in the corner arc at the positive end of the face `f` is
at distance at least `(w + z p) / 20` from every site before the last mark line of `f`. -/
theorem corner_separation_pos_sup (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hs : R.sec p = .inr (cpos f))
    (h : R.tan f q < R.pos f R.lstMark) : R.w + R.z σ p ≤ 20 * supDist p q := by
  have hz : R.w < R.z σ p := hp
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := sec_eq_of_supDist_lt (q := q) hp hl (by omega)
  exact absurd (pos_le_tan_of_corner h₂ (h₁.trans hs)) (not_le.mpr h)

/-- **Fact 8, corner arcs.** The same at the negative end of the face `f` and for its first mark line. -/
theorem corner_separation_neg_sup (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hs : R.sec p = .inr (cneg f))
    (h : R.pos f R.fstMark ≤ R.tan f q) : R.w + R.z σ p ≤ 20 * supDist p q := by
  have hz : R.w < R.z σ p := hp
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := sec_eq_of_supDist_lt (q := q) hp hl (by omega)
  exact absurd (tan_lt_pos_of_corner h₂ (h₁.trans hs)) (not_lt.mpr h)

/-- **Fact 8, points of a mark line.** Let `x` lie on one of the two sides of the ray that starts at the
center of a selected opening and points outward, at distance `t ≥ w` from the center. Then the band is at
distance at least `t / 2` from `x`. -/
theorem ray_separation_sup {μ : R.Mark} {x : Site L} {t : ℕ} (ht : R.w ≤ t)
    (hn : R.nrm μ.1 x = R.r - R.dep (σ μ) + t)
    (htan : R.tan μ.1 x = R.pos μ.1 μ.2 - 1 ∨ R.tan μ.1 x = R.pos μ.1 μ.2)
    (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) : t ≤ 2 * supDist x p := by
  have h₀ := R.scales
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R.scales_real
  obtain ⟨hv₁, -⟩ := abs_v_le_of_band hp hl
  have hd := dep_add_le (σ μ)
  have hρ : R.r + t ≤ R.rho p + R.dep (σ μ) + supDist x p := by
    have h₁ := R.nrm_le_rho μ.1 x
    have h₂ := R.rho_le_add x p
    omega
  have hρ : (R.r : ℝ) + t ≤ R.rho p + R.dep (σ μ) + supDist x p := by exact_mod_cast hρ
  have hv := abs_le.mp hv₁
  have hD : (0 : ℝ) ≤ supDist x p := Nat.cast_nonneg _
  have ht₀ : (R.w : ℝ) ≤ t := by exact_mod_cast ht
  suffices (t : ℝ) ≤ 2 * supDist x p by exact_mod_cast this
  rcases le_or_gt (10 * t) R.u with h₁ | h₁
  · -- near the mark the height of `x` is exactly `-t`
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
    have h₉ : |R.v σ p| ≤ 30 * R.H σ p := by
      rw [abs_v_eq hp]
      exact mul_le_mul_of_nonneg_right hl (R.H_pos σ p).le
    have h₁₀ := R.H_le σ p
    have h₁₁ := (abs_le.mp h₉).1
    rw [v] at h₁₁
    linarith
  · -- far from the mark the interpolated depth is negligible
    have h₂ : (R.u : ℝ) ≤ 10 * t := by exact_mod_cast h₁.le
    have h₃ := R.h_nonneg σ p
    have h₄ : (R.dep (σ μ) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast hd
    have h₅ := hv.1
    rw [v] at h₅
    linarith

/-- **Fact 8, level of a mark line.** Outside the opening the ray of `ray_separation` lies in the exterior. -/
theorem lev_le_of_ray {μ : R.Mark} {t : ℕ} (ht : R.w < t)
    (hn : R.nrm μ.1 p = R.r - R.dep (σ μ) + t)
    (htan : R.tan μ.1 p = R.pos μ.1 μ.2 - 1 ∨ R.tan μ.1 p = R.pos μ.1 μ.2) :
    R.Occ σ p ∧ R.lev σ p ≤ -100 := by
  have h₀ := R.scales
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R.scales_real
  have hd := dep_add_le (σ μ)
  have hρ : R.r + t ≤ R.rho p + R.dep (σ μ) := by have := R.nrm_le_rho μ.1 p; omega
  have hρ : (R.r : ℝ) + t ≤ R.rho p + R.dep (σ μ) := by exact_mod_cast hρ
  have ht₀ : (R.w : ℝ) + 1 ≤ t := by exact_mod_cast ht
  have hv : R.v σ p ≤ -(999 / 1000 * t) ∧ (R.w : ℝ) < |R.v σ p| := by
    rcases le_or_gt (10 * t) R.u with h₁ | h₁
    · have h₂ := R.supDist_le_face μ.1 p (R.mark μ)
      rw [nrm_mark, tan_mark, hn] at h₂
      have h₃ : R.h σ p = R.dep (σ μ) := h_eq_dep (by omega)
      have h₄ : R.v σ p ≤ -t := by rw [v, h₃]; linarith
      exact ⟨by linarith, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
    · have h₂ : (R.u : ℝ) ≤ 10 * t := by exact_mod_cast h₁.le
      have h₃ := R.h_nonneg σ p
      have h₄ : (R.dep (σ μ) : ℝ) + R.g ≤ R.N * R.g := by exact_mod_cast hd
      have h₅ : R.v σ p ≤ -(999 / 1000 * t) := by rw [v]; linarith
      exact ⟨h₅, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
  have hp : R.Occ σ p := occ_of_lt_abs_v hv.2
  have h₁ := R.supDist_le_face μ.1 p (R.ctr μ (σ μ))
  rw [nrm_ctr, tan_ctr, hn] at h₁
  have h₂ : R.z σ p ≤ _ := z_le μ
  have h₃ : (R.z σ p : ℝ) ≤ t := by exact_mod_cast (by omega : R.z σ p ≤ t)
  have h₄ := R.H_le σ p
  refine ⟨hp, ?_⟩
  rw [lev_of_occ hp, div_le_iff₀ (R.H_pos σ p)]
  linarith [hv.1]

end Band

/-! ### Fact 5: numbers of sites -/

section Counts
variable [NeZero L] {R : RingData L} {p : Site L} {f : Fin 4}

theorem mem_band {σ : R.Choice} {a : R.Arc} :
    p ∈ R.band σ a ↔ R.Occ σ p ∧ |R.lev σ p| ≤ 30 ∧ R.sec p = a := mem_filter_univ p

/-- **Fact 5, total number.** At most `4 K (2 n + 1)²` sites are within `n` of the centers of the openings. -/
theorem card_z_le (σ : R.Choice) (n : ℕ) : #{p : Site L | R.z σ p ≤ n} ≤ 4 * R.K * (2 * n + 1) ^ 2 := by
  have h : ({p : Site L | R.z σ p ≤ n} : Finset (Site L)) ⊆
      (univ : Finset R.Mark).biUnion fun μ => {p | supDist (R.ctr μ (σ μ)) p ≤ n} := fun p hp => by
    obtain ⟨μ, hμ⟩ := R.exists_z σ p
    refine mem_biUnion.mpr ⟨μ, mem_univ _, (mem_filter_univ p).mpr ?_⟩
    rw [SeparatedSigns.supDist_comm, ← hμ]
    exact (mem_filter_univ p).mp hp
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ _ fun μ _ =>
    SeparatedSigns.card_supDist_le _ n).trans_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Fact 5, one arc.** At most `512 (n + 1)²` sites of the band in one arc are within `n` of the centers of
the openings. -/
theorem card_band_z_le (σ : R.Choice) (a : R.Arc) (n : ℕ) :
    #{p ∈ R.band σ a | R.z σ p ≤ n} ≤ 512 * (n + 1) ^ 2 := by
  have h : {p ∈ R.band σ a | R.z σ p ≤ n} ⊆
      ({p | supDist (R.ctr (R.ends a).1 (σ (R.ends a).1)) p ≤ 8 * n} : Finset (Site L)) ∪
        ({p | supDist (R.ctr (R.ends a).2 (σ (R.ends a).2)) p ≤ 8 * n} : Finset (Site L)) := fun p hp' => by
    obtain ⟨hp', hz⟩ := mem_filter.mp hp'
    obtain ⟨hp, hl, rfl⟩ := mem_band.mp hp'
    obtain ⟨μ, hμ, h⟩ := exists_end_near hp hl
    rw [SeparatedSigns.supDist_comm] at h
    rw [mem_union, mem_filter_univ, mem_filter_univ]
    rcases hμ with rfl | rfl
    · exact .inl (by omega)
    · exact .inr (by omega)
  refine (card_le_card h).trans ((card_union_le _ _).trans ((Nat.add_le_add
    (SeparatedSigns.card_supDist_le _ _) (SeparatedSigns.card_supDist_le _ _)).trans ?_))
  calc (2 * (8 * n) + 1) ^ 2 + (2 * (8 * n) + 1) ^ 2 = 2 * (16 * n + 1) ^ 2 := by ring
    _ ≤ 2 * (16 * (n + 1)) ^ 2 := by gcongr; omega
    _ = 512 * (n + 1) ^ 2 := by ring

/-- **Fact 5, everything.** At most `9 r²` sites do not lie in the exterior. -/
theorem card_lev_gt_le (σ : R.Choice) : #{p : Site L | -40 < R.lev σ p} ≤ 9 * R.r ^ 2 := by
  have h₀ := R.scales
  have h : ({p : Site L | -40 < R.lev σ p} : Finset (Site L)) ⊆
      ({p | supDist R.c p ≤ 5 * R.r / 4} : Finset (Site L)) := fun p hp => by
    have hp := (mem_filter_univ p).mp hp
    have h₁ : ¬ 5 * R.r ≤ 4 * R.rho p := fun h => not_lt.mpr (lev_le_of_exterior h).2 hp
    rw [mem_filter_univ, SeparatedSigns.supDist_comm]
    rw [rho] at h₁
    omega
  refine (card_le_card h).trans ((SeparatedSigns.card_supDist_le _ _).trans ?_)
  calc (2 * (5 * R.r / 4) + 1) ^ 2 ≤ (3 * R.r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 9 * R.r ^ 2 := by ring

/-- The band has at most `62 hmax` sites on every line in the normal direction. -/
theorem card_column_le (σ : R.Choice) (f : Fin 4) (t : ℤ) :
    #{p : Site L | (R.Occ σ p ∧ |R.lev σ p| ≤ 30) ∧ R.nrm f p = R.rho p ∧ R.tan f p = t} ≤
      62 * R.hmax := by
  have h₀ := R.scales
  set S : Finset (Site L) :=
    {p | (R.Occ σ p ∧ |R.lev σ p| ≤ 30) ∧ R.nrm f p = R.rho p ∧ R.tan f p = t} with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨q, hq, hmin⟩ := exists_min_image S R.rho h
  obtain ⟨⟨hq₁, hq₂⟩, hq₃, hq₄⟩ := (mem_filter_univ q).mp hq
  have h₁ : ∀ p ∈ S, R.rho p ∈ Icc (R.rho q) (R.rho q + 61 * R.hmax) := fun p hp => by
    obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄⟩ := (mem_filter_univ p).mp hp
    have h₂ := hmin p hp
    refine mem_Icc.mpr ⟨h₂, ?_⟩
    have h₃ := (rho_of_band hp₁ hp₂).2
    have h₄ := (rho_of_band hq₁ hq₂).2
    have h₅ := R.supDist_eq_face f (p := q) (q := p) (by omega)
    rw [hq₃, hp₃, hq₄, hp₄] at h₅
    have h₆ : R.rho p = R.rho q + supDist q p := by omega
    have h₆ : (R.rho p : ℝ) = R.rho q + supDist q p := by exact_mod_cast h₆
    have h₇ := abs_le.mp (abs_v_le_of_band hp₁ hp₂).1
    have h₈ := abs_le.mp (abs_v_le_of_band hq₁ hq₂).1
    have h₉ := R.h_le_add σ q p
    rw [v] at h₇ h₈
    have h₁₀ : (0 : ℝ) ≤ R.hmax := Nat.cast_nonneg _
    have : (R.rho p : ℝ) ≤ R.rho q + 61 * R.hmax := by linarith
    exact_mod_cast this
  have h₂ : Set.InjOn R.rho (S : Set (Site L)) := fun p hp p' hp' e => by
    obtain ⟨-, hp₃, hp₄⟩ := (mem_filter_univ p).mp (mem_coe.mp hp)
    obtain ⟨-, hp₃', hp₄'⟩ := (mem_filter_univ p').mp (mem_coe.mp hp')
    exact ext_face f (by rw [hp₃, hp₃', e]) (by rw [hp₄, hp₄'])
  refine (card_le_card_of_injOn R.rho h₁ h₂).trans ?_
  rw [Nat.card_Icc]
  omega

/-- The range of the tangential coordinate bounds the number of sites of the band in one arc and one face. -/
theorem card_band_face_le (σ : R.Choice) (f : Fin 4) (a : R.Arc) {b : ℤ} {n : ℕ}
    (h : ∀ p ∈ R.band σ a, R.nrm f p = R.rho p → b ≤ R.tan f p ∧ R.tan f p < b + n) :
    #{p ∈ R.band σ a | R.nrm f p = R.rho p} ≤ 62 * R.hmax * n := by
  refine (card_le_mul_card_image_of_maps_to (f := R.tan f) (t := Ico b (b + n)) (fun p hp => ?_)
    (62 * R.hmax) fun t _ => ?_).trans_eq ?_
  · obtain ⟨hp, hf⟩ := mem_filter.mp hp
    exact mem_Ico.mpr (h p hp hf)
  · refine (card_le_card fun p hp => ?_).trans (card_column_le σ f t)
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    obtain ⟨hp, hf⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂, -⟩ := mem_band.mp hp
    exact (mem_filter_univ p).mpr ⟨⟨h₁, h₂⟩, hf, ht⟩
  · rw [Int.card_Ico]
    congr 1
    omega

/-- **Fact 5, size of the band.** The band has at most `10416 u hmax` sites in one arc. -/
theorem card_band_le (σ : R.Choice) (a : R.Arc) : #(R.band σ a) ≤ 10416 * R.u * R.hmax := by
  have h₀ := R.scales
  have h (f : Fin 4) : #{p ∈ R.band σ a | R.nrm f p = R.rho p} ≤ 62 * R.hmax * (41 * R.u + 1) := by
    rcases ({p ∈ R.band σ a | R.nrm f p = R.rho p} : Finset (Site L)).eq_empty_or_nonempty with h₁ | h₁
    · rw [h₁, card_empty]; exact Nat.zero_le _
    obtain ⟨q, hq, hmin⟩ := exists_min_image _ (R.tan f) h₁
    obtain ⟨hq₁, hq₂, hq₃⟩ := mem_band.mp (mem_filter.mp hq).1
    refine card_band_face_le σ f a (b := R.tan f q) fun p hp h₅ => ?_
    refine ⟨hmin p (mem_filter.mpr ⟨hp, h₅⟩), ?_⟩
    obtain ⟨h₂, h₃, h₄⟩ := mem_band.mp hp
    have h₆ := rho_of_band h₂ h₃
    have h₇ := rho_of_band hq₁ hq₂
    have h₈ := supDist_le_of_sec_eq (h₄.trans hq₃.symm) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have h₉ := R.supDist_eq_face f (p := p) (q := q) (by omega)
    omega
  have h₁ : R.band σ a ⊆ (univ : Finset (Fin 4)).biUnion
      fun f => {p ∈ R.band σ a | R.nrm f p = R.rho p} := fun p hp =>
    mem_biUnion.mpr ⟨R.face p, mem_univ _, mem_filter.mpr ⟨hp, R.nrm_face p⟩⟩
  refine (card_le_card h₁).trans ((card_biUnion_le_card_mul _ _ _ fun f _ => h f).trans ?_)
  rw [card_univ, Fintype.card_fin]
  calc 4 * (62 * R.hmax * (41 * R.u + 1)) = 248 * (41 * R.u + 1) * R.hmax := by ring
    _ ≤ 10416 * R.u * R.hmax := Nat.mul_le_mul_right _ (by omega)

end Counts

/-! ### Facts 9 and 10: rooms for copies and diameters -/

section Rooms
variable [NeZero L] {R : RingData L} {p q : Site L} {f : Fin 4} {a b : R.Arc}

theorem mem_room : p ∈ R.room a ↔ 2 * (R.N * R.g : ℕ) ≤ R.r - R.nrm (R.roomFace a) p ∧
    R.r - R.nrm (R.roomFace a) p < 3 * (R.N * R.g : ℕ) ∧
    R.roomLo a ≤ R.tan (R.roomFace a) p ∧ R.tan (R.roomFace a) p < R.roomLo a + R.roomLen a :=
  mem_filter_univ p

/-- **Fact 9, position of the rooms.** The room of an arc lies in the same arc, on the face `roomFace a`, with
depth in `[2 N g, 3 N g)`. -/
theorem room_spec (h : p ∈ R.room a) : R.sec p = a ∧ R.nrm (R.roomFace a) p = R.rho p ∧
    R.rho p + 2 * (R.N * R.g) ≤ R.r ∧ R.r < R.rho p + 3 * (R.N * R.g) := by
  have h₀ := R.scales
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_room.mp h
  have h₅ := R.rho_eq (R.roomFace a) p
  rcases a with ⟨f, i⟩ | j
  · have h₆ := R.gap_le f (R.lo i) (R.hi i) rfl
    have h₇ := R.gap f (R.lo i) (R.hi i) (Nat.lt_succ_self _)
    have h₈ := R.pos_le f (R.lo i)
    have h₉ := R.pos_le f (R.hi i)
    simp only [roomFace, roomLo, roomLen] at *
    have h₁₀ : R.nrm f p = R.rho p := by omega
    exact ⟨(sec_eq_inl_iff (by omega)).mpr ⟨h₁₀, by omega, by omega⟩, h₁₀, by omega, by omega⟩
  · have h₁₀ : R.nrm (R.roomFace (.inr j)) p = R.rho p := by
      obtain rfl | rfl | rfl | rfl := fin4 j <;>
        simp only [roomFace, roomLo, roomLen, Matrix.cons_val] at * <;> omega
    refine ⟨?_, h₁₀, by omega, by omega⟩
    rw [sec_eq (f := R.roomFace (.inr j)) (by omega)]
    obtain rfl | rfl | rfl | rfl := fin4 j <;>
      simp only [roomFace, roomLo, roomLen, Matrix.cons_val] at *
    · exact arcOf_cnt_of_gt (by omega)
    · exact arcOf_cnt_of_gt (by omega)
    · exact arcOf_cnt_of_lt (by omega)
    · exact arcOf_cnt_of_lt (by omega)

/-- **Fact 9, level of the rooms.** The rooms lie deep inside. -/
theorem le_lev_of_mem_room (σ : R.Choice) (h : p ∈ R.room a) : R.Occ σ p ∧ 40 ≤ R.lev σ p := by
  have h₀ := R.scales
  have h₁ := (room_spec h).2.2.1
  exact le_lev_of_depth (by norm_num) (by exact_mod_cast (by omega :
    R.rho p + R.N * R.g + 40 * R.hmax ≤ R.r))

/-- **Fact 9.** Rooms of different arcs are disjoint. -/
theorem disjoint_room (h : a ≠ b) : Disjoint (R.room a) (R.room b) :=
  disjoint_left.mpr fun _ h₁ h₂ => h ((room_spec h₁).1.symm.trans (room_spec h₂).1)

/-- The supports of the fields of different arcs are disjoint. -/
theorem disjoint_band_union_room (σ : R.Choice) (h : a ≠ b) :
    Disjoint (R.band σ a ∪ R.room a) (R.band σ b ∪ R.room b) := by
  have h₁ (a : R.Arc) (p : Site L) (hp : p ∈ R.band σ a ∪ R.room a) : R.sec p = a :=
    (mem_union.mp hp).elim (fun hp => (mem_band.mp hp).2.2) fun hp => (room_spec hp).1
  exact disjoint_left.mpr fun p hp hq => h ((h₁ a p hp).symm.trans (h₁ b p hq))

/-- The rooms do not meet the band. -/
theorem disjoint_band_room (σ : R.Choice) (a b : R.Arc) : Disjoint (R.band σ a) (R.room b) :=
  disjoint_left.mpr fun p hp hq => by
    have h₁ := (abs_le.mp (mem_band.mp hp).2.1).2
    have h₂ := (le_lev_of_mem_room σ hq).2
    linarith

/-- The rooms do not meet the neighborhoods of the candidates. -/
theorem disjoint_room_thicken_Sq (a : R.Arc) (μ : R.Mark) (k : Fin R.N) :
    Disjoint (R.room a) (thicken (R.Sq μ k) (R.w + R.s + R.r₀)) := by
  refine disjoint_left.mpr fun p hp hp' => ?_
  have h₀ := R.scales
  obtain ⟨q, hq, h₁⟩ := mem_thicken.mp hp'
  have h₂ : supDist q (R.ctr μ k) ≤ R.w := (mem_filter_univ q).mp hq
  have h₃ := (room_spec hp).2.2.1
  have h₄ := supDist_le_dist p q
  have h₅ := R.rho_le_add' p q
  have h₆ := R.rho_le_add' q (R.ctr μ k)
  have h₇ := rho_ctr μ k
  have h₈ := dep_add_le k
  omega

/-- **Fact 9, middle of the arcs.** The tangential distance from a room to the mark lines is at least `u / 4`.
This includes the lines of the adjacent faces. -/
theorem le_tan_sub_of_mem_room (h : p ∈ R.room a) (hf : -(R.rho p : ℤ) < R.nrm f p) (i : Fin R.K) :
    R.u ≤ 4 * (R.tan f p - R.pos f i).natAbs := by
  have h₀ := R.scales
  obtain ⟨-, h₁, h₂, h₃⟩ := room_spec h
  obtain ⟨-, -, h₄, h₅⟩ := mem_room.mp h
  have h₆ := R.rho_eq f p
  have h₇ := R.pos_le f i
  by_cases hff : f = R.roomFace a
  swap
  · have h₈ := R.nrm_le_of_ne hff p
    have h₉ : ((R.tan (R.roomFace a) p).natAbs : ℤ) < R.rho p := by
      rcases a with ⟨f', i'⟩ | j
      · have e₁ := R.pos_le f' (R.lo i')
        have e₂ := R.pos_le f' (R.hi i')
        have e₃ := R.gap f' (R.lo i') (R.hi i') (Nat.lt_succ_self _)
        simp only [roomFace, roomLo, roomLen] at *
        omega
      · obtain rfl | rfl | rfl | rfl := fin4 j <;>
          simp only [roomFace, roomLo, roomLen, Matrix.cons_val] at * <;> omega
    omega
  · subst hff
    rcases a with ⟨f', i'⟩ | j
    · have e₃ := R.gap f' (R.lo i') (R.hi i') (Nat.lt_succ_self _)
      simp only [roomFace, roomLo, roomLen] at *
      rcases Nat.lt_or_ge i' i with h' | h'
      · have e₄ := pos_mono (R := R) f' (i := R.hi i') (j := i) h'
        omega
      · have e₄ := pos_mono (R := R) f' (i := i) (j := R.lo i') h'
        omega
    · obtain rfl | rfl | rfl | rfl := fin4 j <;>
        simp only [roomFace, roomLo, roomLen, Matrix.cons_val] at * <;> omega

/-- **Fact 10.** The band in one arc and the room of this arc form a set of diameter at most `82 u`. -/
theorem diamLE_band_union_room (σ : R.Choice) (a : R.Arc) :
    DiamLE (R.band σ a ∪ R.room a) (82 * R.u) := by
  have h₀ := R.scales
  have h₁ : ∀ p ∈ R.band σ a ∪ R.room a, R.sec p = a ∧
      R.r ≤ R.rho p + 4 * (R.N * R.g) ∧ R.rho p ≤ R.r + 30 * R.hmax := fun p hp => by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨h₂, h₃, h₄⟩ := mem_band.mp hp
      have h₅ := rho_of_band h₂ h₃
      exact ⟨h₄, by omega, by omega⟩
    · obtain ⟨h₂, -, h₃, h₄⟩ := room_spec hp
      exact ⟨h₂, by omega, by omega⟩
  intro p hp q hq
  have h₂ := supDist_le_of_sec_eq ((h₁ p hp).1.trans (h₁ q hq).1.symm) (h₁ p hp).2 (h₁ q hq).2
  have h₃ := dist_le_two_mul_supDist p q
  omega

/-- The number of sites of a room. -/
theorem le_card_room (a : R.Arc) : R.N * R.g * R.roomLen a ≤ #(R.room a) := by
  have h₀ := R.scales
  have h₁ : ∀ y < R.roomLen a, (R.roomLo a + y).natAbs ≤ R.r := fun y hy => by
    rcases a with ⟨f, i⟩ | j
    · have e₁ := R.pos_le f (R.lo i)
      have e₂ := R.pos_le f (R.hi i)
      have e₃ := R.gap f (R.lo i) (R.hi i) (Nat.lt_succ_self _)
      simp only [roomLo, roomLen] at *
      omega
    · obtain rfl | rfl | rfl | rfl := fin4 j <;>
        simp only [roomLo, roomLen, Matrix.cons_val] at * <;> omega
  have h₂ : #(range (R.N * R.g) ×ˢ range (R.roomLen a)) = R.N * R.g * R.roomLen a := by
    rw [card_product, card_range, card_range]
  rw [← h₂]
  refine card_le_card_of_injOn (fun x => R.site (R.roomFace a) (R.r - 2 * (R.N * R.g : ℕ) - x.1)
    (R.roomLo a + x.2)) (fun x hx => ?_) ?_
  · obtain ⟨h₃, h₄⟩ := mem_product.mp (mem_coe.mp hx)
    rw [mem_range] at h₃ h₄
    have h₅ := h₁ _ h₄
    refine mem_coe.mpr (mem_room.mpr ?_)
    rw [nrm_site _ (by omega), tan_site _ (by omega)]
    omega
  · intro x hx y hy hxy
    obtain ⟨h₃, h₄⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨h₅, h₆⟩ := mem_product.mp (mem_coe.mp hy)
    rw [mem_range] at h₃ h₄ h₅ h₆
    have h₇ := h₁ _ h₄
    have h₈ := h₁ _ h₆
    have e₁ := congrArg (R.nrm (R.roomFace a)) hxy
    have e₂ := congrArg (R.tan (R.roomFace a)) hxy
    dsimp only at e₁ e₂
    rw [nrm_site _ (by omega), nrm_site _ (by omega)] at e₁
    rw [tan_site _ (by omega), tan_site _ (by omega)] at e₂
    exact Prod.ext (by omega) (by omega)

/-- **Fact 9, sizes.** The room of an arc has at least as many sites as the band in this arc. -/
theorem card_band_le_card_room (σ : R.Choice) (a : R.Arc) : #(R.band σ a) ≤ #(R.room a) := by
  have h₀ := R.scales
  have hg : 10000 * R.hmax ≤ R.N * R.g := by omega
  refine le_trans ?_ (R.le_card_room a)
  rcases a with ⟨f, i⟩ | j
  · have h₁ := R.gap f (R.lo i) (R.hi i) (Nat.lt_succ_self _)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, R.pos f (R.hi i) = R.pos f (R.lo i) + n :=
      ⟨(R.pos f (R.hi i) - R.pos f (R.lo i)).toNat, by omega⟩
    have h₂ : R.roomLen (.inl (f, i)) = n / 2 := by simp only [roomLen]; omega
    have h₃ : ∀ p ∈ R.band σ (.inl (f, i)), R.nrm f p = R.rho p ∧
        R.pos f (R.lo i) ≤ R.tan f p ∧ R.tan f p < R.pos f (R.hi i) := fun p hp => by
      obtain ⟨e₁, e₂, e₃⟩ := mem_band.mp hp
      exact (sec_eq_inl_iff (lt_rho_of_band e₁ e₂)).mp e₃
    have h₄ : R.band σ (.inl (f, i)) ⊆ {p ∈ R.band σ (.inl (f, i)) | R.nrm f p = R.rho p} := fun p hp =>
      mem_filter.mpr ⟨hp, (h₃ p hp).1⟩
    refine (card_le_card h₄).trans ((card_band_face_le σ f _ (b := R.pos f (R.lo i)) (n := n)
      fun p hp _ => hn ▸ (h₃ p hp).2).trans ?_)
    rw [h₂]
    calc 62 * R.hmax * n ≤ 62 * R.hmax * (3 * (n / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 186 * R.hmax * (n / 2) := by ring
      _ ≤ R.N * R.g * (n / 2) := Nat.mul_le_mul_right _ (by omega)
  · refine (card_band_le σ _).trans ?_
    simp only [roomLen]
    calc 10416 * R.u * R.hmax = 10416 * R.hmax * R.u := by ring
      _ ≤ 4 * (R.N * R.g) * R.u := Nat.mul_le_mul_right _ (by omega)
      _ = R.N * R.g * (4 * R.u) := by ring

/-- **Fact 9, copies.** One injective map sends the band in every arc into the room of this arc. -/
theorem exists_copies (σ : R.Choice) : ∃ φ : Site L → Site L,
    (∀ a, ∀ p ∈ R.band σ a, φ p ∈ R.room a) ∧
      Set.InjOn φ {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30} := by
  choose φ h₁ h₂ using fun a => exists_injOn_of_card_le (card_band_le_card_room σ a)
  have h₃ : ∀ a, ∀ p ∈ R.band σ a, φ (R.sec p) p ∈ R.room a := fun a p hp => by
    rw [(mem_band.mp hp).2.2]
    exact h₂ a p hp
  refine ⟨fun p => φ (R.sec p) p, h₃, fun p hp q hq hpq => ?_⟩
  have hp' : p ∈ R.band σ (R.sec p) := mem_band.mpr ⟨hp.1, hp.2, rfl⟩
  have hq' : q ∈ R.band σ (R.sec q) := mem_band.mpr ⟨hq.1, hq.2, rfl⟩
  dsimp only at hpq
  have h₄ : R.sec q = R.sec p := by
    rw [← (room_spec (h₃ _ q hq')).1, ← hpq, (room_spec (h₃ _ p hp')).1]
  rw [h₄] at hpq hq'
  exact h₁ (R.sec p) (mem_coe.mpr hp') (mem_coe.mpr hq') hpq

/-- A site at distance less than `u / 4` from a room lies in the same arc. -/
theorem sec_eq_of_near_room (h : p ∈ R.room a) (hd : 4 * supDist p q < R.u) :
    R.sec q = a ∧ R.r < R.rho q + 10 * R.u := by
  have h₀ := R.scales
  obtain ⟨h₁, h₂, h₃, h₄⟩ := room_spec h
  have h₅ := R.rho_le_add p q
  have h₆ := R.rho_le_add' p q
  have h₇ := R.supDist_eq_face (R.roomFace a) (p := p) (q := q) (by omega)
  refine ⟨?_, by omega⟩
  rw [← h₁, sec_eq (p := p) (f := R.roomFace a) (by omega), sec_eq (p := q) (f := R.roomFace a) (by omega)]
  congr 1
  refine congrArg card (filter_congr fun i _ => ?_)
  have h₈ := le_tan_sub_of_mem_room h (f := R.roomFace a) (by omega) i
  omega

end Rooms

/-! ### The facts in the graph distance -/

section Graph
variable {R : RingData L} {σ : R.Choice} {p q x : Site L} {f : Fin 4} {a : R.Arc}

/-- **Level gap.** The sets `{lev ≤ α}` and `{lev ≥ β}` are at distance at least `(β - α) H / 2`, for `|α|`
and `|β|` at most `100`. -/
theorem level_gap (hp : R.Occ σ p) (hq : R.Occ σ q) {α β : ℝ} (hα : |α| ≤ 100) (hβ : |β| ≤ 100)
    (h₁ : R.lev σ p ≤ α) (h₂ : β ≤ R.lev σ q) :
    (β - α) * R.H σ p ≤ 2 * Site.dist p q ∧ (β - α) * R.H σ q ≤ 2 * Site.dist p q := by
  have h : (supDist p q : ℝ) ≤ Site.dist p q := by exact_mod_cast supDist_le_dist p q
  obtain ⟨h₃, h₄⟩ := level_gap_sup hp hq hα hβ h₁ h₂
  constructor <;> linarith

/-- **Fact 4.** -/
theorem lev_sub_gap (hp : R.Occ σ p) (hq : R.Occ σ q) (hl : |R.lev σ p| ≤ 30) {d : ℝ} (hd : d ≤ 1)
    (h : d ≤ |R.lev σ p - R.lev σ q|) : d * R.H σ p ≤ 2 * Site.dist p q := by
  have h₁ : (supDist p q : ℝ) ≤ Site.dist p q := by exact_mod_cast supDist_le_dist p q
  linarith [lev_sub_gap_sup hp hq hl hd h]

/-- **Fact 3.** A site `p` of the band is far from the other arcs and from the middle of the square. There is
no condition on the level of `q`. -/
theorem arc_separation (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30)
    (h : R.sec q ≠ R.sec p ∨ R.rho q + 10 * R.u ≤ R.r) : R.w + R.z σ p ≤ 20 * Site.dist p q :=
  (arc_separation_sup hp hl h).trans (Nat.mul_le_mul_left _ (supDist_le_dist p q))

/-- **Fact 8, all mark lines** of the face of `p` and of the adjacent faces. -/
theorem mark_line (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hf : -(R.rho p : ℤ) < R.nrm f p) {i : Fin R.K}
    (h : ¬(R.pos f i ≤ R.tan f p ↔ R.pos f i ≤ R.tan f q)) : R.w + R.z σ p ≤ 20 * Site.dist p q := by
  have h₁ : R.w < R.z σ p := hp
  have h₂ := mark_line_sup hp hl hf h
  have h₃ := supDist_le_dist p q
  omega

/-- **Fact 8, arcs inside a face.** -/
theorem strip_separation (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) {i : Fin (R.K - 1)}
    (hs : R.sec p = .inl (f, i))
    (h : ¬(R.pos f (R.lo i) ≤ R.tan f q ∧ R.tan f q < R.pos f (R.hi i))) :
    R.w + R.z σ p ≤ 20 * Site.dist p q :=
  (strip_separation_sup hp hl hs h).trans (Nat.mul_le_mul_left _ (supDist_le_dist p q))

/-- **Fact 8, corner arcs**, for the last mark line of the face where the corner is the positive end. -/
theorem corner_separation_pos (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hs : R.sec p = .inr (cpos f))
    (h : R.tan f q < R.pos f R.lstMark) : R.w + R.z σ p ≤ 20 * Site.dist p q :=
  (corner_separation_pos_sup hp hl hs h).trans (Nat.mul_le_mul_left _ (supDist_le_dist p q))

/-- **Fact 8, corner arcs**, for the first mark line of the face where the corner is the negative end. -/
theorem corner_separation_neg (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) (hs : R.sec p = .inr (cneg f))
    (h : R.pos f R.fstMark ≤ R.tan f q) : R.w + R.z σ p ≤ 20 * Site.dist p q :=
  (corner_separation_neg_sup hp hl hs h).trans (Nat.mul_le_mul_left _ (supDist_le_dist p q))

/-- **Fact 8, points of a mark line.** The site `x` lies on one of the two sides of the outward ray at the
mark `μ`, at distance `t ≥ w` from the center of the opening. -/
theorem ray_separation {μ : R.Mark} {t : ℕ} (ht : R.w ≤ t) (hn : R.nrm μ.1 x = R.r - R.dep (σ μ) + t)
    (htan : R.tan μ.1 x = R.pos μ.1 μ.2 - 1 ∨ R.tan μ.1 x = R.pos μ.1 μ.2)
    (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 30) : t ≤ 2 * Site.dist x p :=
  (ray_separation_sup ht hn htan hp hl).trans (Nat.mul_le_mul_left _ (supDist_le_dist x p))

section Rooms
variable [NeZero L]

/-- **Fact 9.** The room of an arc is at distance at least `u / 4` from the other arcs and their rooms. -/
theorem room_separation (h : p ∈ R.room a) (hq : R.sec q ≠ a ∨ R.rho q + 10 * R.u ≤ R.r) :
    R.u ≤ 4 * Site.dist p q := by
  by_contra hcon
  have h₁ := supDist_le_dist p q
  obtain ⟨h₂, h₃⟩ := sec_eq_of_near_room (q := q) h (by omega)
  rcases hq with hq | hq
  · exact hq h₂
  · omega

/-- **Fact 9.** The rooms are at distance at least `N g / 2` from the band and from the exterior. -/
theorem room_level_separation (h : p ∈ R.room a) (hq : R.Occ σ q) (hl : R.lev σ q ≤ 30) :
    R.N * R.g ≤ 2 * Site.dist p q := by
  have h₀ := R.scales
  have h₁ := (room_spec h).2.2.1
  have h₂ : R.v σ q ≤ 30 * R.hmax := by
    rw [v_eq_lev_mul hq]
    exact (mul_le_mul_of_nonneg_right hl (R.H_pos σ q).le).trans
      (mul_le_mul_of_nonneg_left (R.H_le_hmax σ q) (by norm_num))
  have h₃ := R.h_le σ q
  rw [v] at h₂
  have h₄ : (R.r : ℝ) ≤ R.rho q + R.N * R.g + 30 * R.hmax := by linarith
  have h₄ : R.r ≤ R.rho q + R.N * R.g + 30 * R.hmax := by exact_mod_cast h₄
  have h₅ := R.rho_le_add' p q
  have h₆ := supDist_le_dist p q
  omega

/-- **Fact 9.** The rooms are at distance at least `N g + t` from the points of the mark lines in
`ray_separation`. -/
theorem ray_room_separation {μ : R.Mark} {t : ℕ} (hn : R.nrm μ.1 x = R.r - R.dep (σ μ) + t)
    (h : p ∈ R.room a) : t + R.N * R.g ≤ Site.dist x p := by
  have h₁ := (room_spec h).2.2.1
  have h₂ := dep_add_le (σ μ)
  have h₃ := R.nrm_le_rho μ.1 x
  have h₄ := R.rho_le_add x p
  have h₅ := supDist_le_dist x p
  omega

end Rooms

/-! ### Leaving an arc or a range of levels -/

/-- A site `q` of a selected opening is at distance at least `z p - w` from `p`. -/
theorem z_le_of_not_occ (hq : ¬ R.Occ σ q) : R.z σ p ≤ R.w + Site.dist p q := by
  have h₁ := R.z_le_add σ p q
  have h₂ : R.z σ q ≤ R.w := not_lt.mp hq
  have h₃ := supDist_le_dist p q
  omega

/-- **The distance to the exit.** Let `p` be occupied with `|lev p| ≤ 25`. An occupied site `q` in another
arc, or with a level that differs by at least `d ≤ 1`, is at distance at least `d H / 2`. The site `q` need
not lie in the band. -/
theorem exit_dist (hp : R.Occ σ p) (hl : |R.lev σ p| ≤ 25) (hq : R.Occ σ q) {d : ℝ} (hd : d ≤ 1)
    (h : R.sec q ≠ R.sec p ∨ d ≤ |R.lev σ q - R.lev σ p|) : d * R.H σ p ≤ 2 * Site.dist p q := by
  have hl : |R.lev σ p| ≤ 30 := hl.trans (by norm_num)
  rcases h with h | h
  · have h₁ : (R.w : ℝ) + R.z σ p ≤ 20 * Site.dist p q := by exact_mod_cast arc_separation hp hl (.inl h)
    have h₂ := R.H_le σ p
    have h₃ : d * R.H σ p ≤ 1 * R.H σ p := mul_le_mul_of_nonneg_right hd (R.H_pos σ p).le
    have h₄ : (0 : ℝ) ≤ Site.dist p q := Nat.cast_nonneg _
    linarith
  · exact lev_sub_gap hp hq hl hd (by rwa [abs_sub_comm])

/-- **The distance to the exit, far from the openings.** For `z p ≥ 400 hmax` the half height is `hmax`. Then
the statement holds for every site `q`, including the sites of the selected openings. -/
theorem exit_dist_far (hl : |R.lev σ p| ≤ 25) (hz : 400 * R.hmax ≤ R.z σ p) {d : ℝ} (hd : d ≤ 1)
    (h : R.sec q ≠ R.sec p ∨ d ≤ |R.lev σ q - R.lev σ p| ∨ ¬ R.Occ σ q) :
    d * R.hmax ≤ 2 * Site.dist p q := by
  obtain ⟨h₁, h₂, -⟩ := R.scales
  have hp : R.Occ σ p := lt_of_lt_of_le (by omega) hz
  by_cases hq : R.Occ σ q
  · have h₃ : R.H σ p = R.hmax := H_eq_hmax (by omega)
    rw [← h₃]
    exact exit_dist hp hl hq hd (h.imp_right fun h => h.resolve_right (not_not_intro hq))
  · have h₃ := R.z_le_of_not_occ (p := p) hq
    have h₄ : (R.hmax : ℝ) ≤ Site.dist p q := by exact_mod_cast (by omega : R.hmax ≤ Site.dist p q)
    have h₅ : d * (R.hmax : ℝ) ≤ 1 * R.hmax := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
    have h₆ : (0 : ℝ) ≤ R.hmax := Nat.cast_nonneg _
    linarith

/-- A site outside a larger set of the form `{sec = a, α - d < lev < β + d}` lies in another arc or has a
level that differs by at least `d`. -/
theorem exit_cases {α β d : ℝ} (hs : R.sec p = a) (hα : α ≤ R.lev σ p) (hβ : R.lev σ p ≤ β)
    (h : ¬(R.sec q = a ∧ α - d < R.lev σ q ∧ R.lev σ q < β + d)) :
    R.sec q ≠ R.sec p ∨ d ≤ |R.lev σ q - R.lev σ p| := by
  by_cases h₁ : R.sec q = R.sec p
  · right
    by_contra h₂
    have h₃ := abs_lt.mp (not_le.mp h₂)
    exact h ⟨h₁.trans hs, by linarith, by linarith⟩
  · exact .inl h₁

end Graph

end RingData

/-! ### Chains -/

/-- `Z` is a list of sets of diameter at most `ρ` that leads from `p` to `q`: consecutive sets intersect, `p`
lies in the first set and `q` in the last one. -/
structure IsSetChain (ρ : ℕ) (Z : List (Finset (Site L))) (p q : Site L) : Prop where
  ne_nil : Z ≠ []
  diam : ∀ A ∈ Z, DiamLE A ρ
  link : Z.IsChain fun A B => (A ∩ B).Nonempty
  head : p ∈ Z.head ne_nil
  last : q ∈ Z.getLast ne_nil

/-- A chain of `k` sets of diameter at most `ρ` has length at most `k ρ`. -/
theorem IsSetChain.dist_le {ρ : ℕ} {Z : List (Finset (Site L))} {p q : Site L} (h : IsSetChain ρ Z p q) :
    Site.dist p q ≤ Z.length * ρ := by
  obtain ⟨hne, hd, hc, hp, hq⟩ := h
  induction Z generalizing p with
  | nil => exact absurd rfl hne
  | cons A Z ih =>
    rw [List.length_cons, add_mul, one_mul]
    rcases Z with _ | ⟨B, Z⟩
    · have := hd A List.mem_cons_self p hp q hq
      omega
    · obtain ⟨⟨x, hx⟩, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
      have h₁ := hd A List.mem_cons_self p hp x hxA
      have h₂ := ih (p := x) (List.cons_ne_nil _ _) (fun A' hA' => hd A' (List.mem_cons_of_mem _ hA')) hc hxB
        (by rwa [List.getLast_cons_cons] at hq)
      have h₃ := Site.dist_triangle p x q
      omega

namespace RingData
variable {R : RingData L} {σ : R.Choice} {p q : Site L} {ρ : ℕ} {Z : List (Finset (Site L))} {d : ℝ}

/-- **Chains near the openings.** Let all sites of a chain of `k` sets of diameter at most `ρ` be occupied,
and let it lead from a site `p` with `|lev p| ≤ 25` to a site `q` in another arc, or with a level that differs
by at least `d ≤ 1`, or in a selected opening. Then `k ρ ≥ d H / 2`. The last case cannot occur under these
assumptions. -/
theorem chain_length (hZ : IsSetChain ρ Z p q) (hocc : ∀ A ∈ Z, ∀ x ∈ A, R.Occ σ x)
    (hl : |R.lev σ p| ≤ 25) (hd : d ≤ 1)
    (h : R.sec q ≠ R.sec p ∨ d ≤ |R.lev σ q - R.lev σ p| ∨ ¬ R.Occ σ q) :
    d * R.H σ p ≤ 2 * (Z.length * ρ) := by
  have hp : R.Occ σ p := hocc _ (List.head_mem hZ.ne_nil) p hZ.head
  have hq : R.Occ σ q := hocc _ (List.getLast_mem hZ.ne_nil) q hZ.last
  have h₁ : (Site.dist p q : ℝ) ≤ Z.length * ρ := by exact_mod_cast hZ.dist_le
  have h₂ := exit_dist hp hl hq hd (h.imp_right fun h => h.resolve_right (not_not_intro hq))
  linarith

/-- **Chains far from the openings.** For `z p ≥ 400 hmax` every chain from `p` that leaves the arc of `p`,
changes the level by at least `d ≤ 1` or reaches a selected opening has `k ρ ≥ d hmax / 2`. -/
theorem chain_length_far (hZ : IsSetChain ρ Z p q) (hl : |R.lev σ p| ≤ 25)
    (hz : 400 * R.hmax ≤ R.z σ p) (hd : d ≤ 1)
    (h : R.sec q ≠ R.sec p ∨ d ≤ |R.lev σ q - R.lev σ p| ∨ ¬ R.Occ σ q) :
    d * R.hmax ≤ 2 * (Z.length * ρ) := by
  have h₁ : (Site.dist p q : ℝ) ≤ Z.length * ρ := by exact_mod_cast hZ.dist_le
  linarith [exit_dist_far hl hz hd h]

/-- **Chains out of a set of levels.** A chain of occupied sites from `{sec = a, α ≤ lev ≤ β}` to the
complement of `{sec = a, α - d < lev < β + d}` has `k ρ ≥ d H / 2`, for `-25 ≤ α`, `β ≤ 25` and `d ≤ 1`. -/
theorem chain_exit {a : R.Arc} {α β : ℝ} (hZ : IsSetChain ρ Z p q) (hocc : ∀ A ∈ Z, ∀ x ∈ A, R.Occ σ x)
    (hα : -25 ≤ α) (hβ : β ≤ 25) (hd : d ≤ 1) (hp : R.sec p = a ∧ α ≤ R.lev σ p ∧ R.lev σ p ≤ β)
    (hq : ¬(R.sec q = a ∧ α - d < R.lev σ q ∧ R.lev σ q < β + d)) :
    d * R.H σ p ≤ 2 * (Z.length * ρ) :=
  chain_length hZ hocc (abs_le.mpr ⟨hα.trans hp.2.1, hp.2.2.trans hβ⟩) hd
    ((exit_cases hp.1 hp.2.1 hp.2.2 hq).imp_right .inl)

/-- **Chains out of a set of levels, far from the openings.** For `z p ≥ 400 hmax` the sites of the chain need
not be occupied. -/
theorem chain_exit_far {a : R.Arc} {α β : ℝ} (hZ : IsSetChain ρ Z p q) (hz : 400 * R.hmax ≤ R.z σ p)
    (hα : -25 ≤ α) (hβ : β ≤ 25) (hd : d ≤ 1) (hp : R.sec p = a ∧ α ≤ R.lev σ p ∧ R.lev σ p ≤ β)
    (hq : ¬(R.sec q = a ∧ α - d < R.lev σ q ∧ R.lev σ q < β + d)) :
    d * R.hmax ≤ 2 * (Z.length * ρ) :=
  chain_length_far hZ (abs_le.mpr ⟨hα.trans hp.2.1, hp.2.2.trans hβ⟩) hz hd
    ((exit_cases hp.1 hp.2.1 hp.2.2 hq).imp_right .inl)

end RingData

end GibbsDepth
