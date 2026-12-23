import GibbsDepth.TwoRings

/-!
# The chambers of a main ring with first squares at its marks (Section 15.4)

This file contains the geometry for `MainRing.lean`. The definitions are those of `TwoRings.lean`:
`T.first μ i` is the first ring for the trial `i` at the main mark `μ`, `j μ` is the successful trial, and
`T.ch j p` is the chamber of the site `p`. The sectors are the arcs `T.S.sec p` of the virtual disk.

**Near a first square.** The center line of the main ring has constant depth near a main mark. So the inward
coordinate `v` is there minus the normal coordinate from the center of the successful first square, see
`TwoRings.near_first`. On the lateral faces of this square `v` or `-v` is the tangential coordinate. So the
chamber of a site is the number of marks of a lateral face before this site, or the number of the marks after
it, see `TwoRings.ch_near`.

**The three facts for the comparison of pressures.**
* `TwoRings.fld_cases`: every field of a first square lies in one chamber. The fields on the outward face lie
  in the first chamber, and those on the inward face in the last one. A field on a lateral face lies between
  two consecutive marks, and by `TwoRings.sec_lat` it lies in one sector.
* `TwoRings.sec_eq_of_middle`: two sites with distance less than `u₁` lie in the same sector, if one of them
  is a site in use in a middle chamber. The insides of the first squares lie between the sectors. They are
  not in use, and this is necessary: `T.dom` excludes them.
* `TwoRings.subset_lineBox`: a term that crosses the line between two middle chambers and is close to a field
  of a first square lies above the lateral opening on this line.

By `TwoRings.ch_le_add_one` close sites lie in equal or neighboring chambers. The other trials at a mark lie
far below the successful first square, `TwoRings.below_first`, and those at other marks are far away,
`TwoRings.far_first`.

**Sites on the lines.** The fields of a first square can act on sites directly behind an opening, which lie
exactly on a line between two chambers. The shift `T.tie` puts them into the chamber of their field, see
`TwoRings.tie_near`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Finset

namespace GibbsDepth

namespace MainRing
open RingData RingGeometry

/-! ### Faces -/

/-- The two lateral faces of a first square at a mark on the face `f`: the one in the direction of increasing
tangential coordinates for `true`, and the opposite one for `false`. -/
def lat (f : Fin 4) (b : Bool) : Fin 4 := if b then ![1, 0, 1, 0] f else ![3, 2, 3, 2] f

/-- The opposite face. -/
def opp (f : Fin 4) : Fin 4 := ![2, 3, 0, 1] f

/-- The faces right and top. There the tangential coordinate of the lateral faces is the outward normal
coordinate. -/
def Pos (f : Fin 4) : Prop := f = 0 ∨ f = 1

instance : DecidablePred Pos := fun _ => inferInstanceAs (Decidable (_ ∨ _))

section Faces
variable {L : ℕ} (R : RingData L) (f : Fin 4) (p : Site L)

theorem nrm_lat (b : Bool) : R.nrm (lat f b) p = if b then R.tan f p else -R.tan f p := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;> cases b <;>
    simp [lat, nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three]

theorem tan_lat (b : Bool) : R.tan (lat f b) p = if Pos f then R.nrm f p else -R.nrm f p := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;> cases b <;>
    simp [lat, Pos, nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three]

theorem nrm_opp : R.nrm (opp f) p = -R.nrm f p := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;> simp [opp, nrm_zero, nrm_one, nrm_two, nrm_three]

/-- Every face is the outward face, the inward face or a lateral face. -/
theorem face_cases (f' : Fin 4) : f' = f ∨ f' = opp f ∨ ∃ b, f' = lat f b := by
  revert f f'; decide

/-- Every corner is an end of a lateral face. -/
theorem corner_cases (c : Fin 4) : ∃ b, c = cpos (lat f b) ∨ c = cneg (lat f b) := by
  revert f c; decide

/-- The sum of the two coordinates is positive on the faces right and top, and negative on the other two. -/
theorem sum_coords : R.X p + R.Y p = if Pos f then R.nrm f p + R.tan f p else R.tan f p - R.nrm f p := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp [Pos, nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] <;> ring

end Faces

/-- Two numbers with the same smaller indices are equal. -/
theorem eq_of_lt_iff {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : ∀ m < n, m < a ↔ m < b) : a = b := by
  rcases lt_trichotomy a b with h₁ | h₁ | h₁
  · exact absurd ((h a (by omega)).mpr h₁) (lt_irrefl _)
  · exact h₁
  · exact absurd ((h b (by omega)).mp h₁) (lt_irrefl _)

/-! ### Coordinates of the first squares -/

theorem valMinAbs_sub_add {L : ℕ} [NeZero L] {x c : ZMod L} {a : ℤ}
    (h : 2 * ((x - c).valMinAbs - a).natAbs < L) : (x - (c + a)).valMinAbs = (x - c).valMinAbs - a := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, by rw [Set.mem_Ioc]; omega⟩
  rw [Int.cast_sub, ZMod.coe_valMinAbs]
  ring

theorem valMinAbs_sub_sub_eq {L : ℕ} [NeZero L] {x c : ZMod L} {a : ℤ}
    (h : 2 * ((x - c).valMinAbs + a).natAbs < L) : (x - (c - a)).valMinAbs = (x - c).valMinAbs + a := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, by rw [Set.mem_Ioc]; omega⟩
  rw [Int.cast_add, ZMod.coe_valMinAbs]
  ring

/-- The coordinates with respect to another center differ by a translation. -/
theorem coords_of_center {L : ℕ} [NeZero L] {R R' : RingData L} {f : Fin 4} {x y : ℤ} {p : Site L}
    (hc : R'.c = R.site f x y) (h₁ : 2 * (R.nrm f p - x).natAbs < L) (h₂ : 2 * (R.tan f p - y).natAbs < L) :
    R'.nrm f p = R.nrm f p - x ∧ R'.tan f p = R.tan f p - y := by
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three, X, Y, site,
      Matrix.cons_val] at hc h₁ h₂ ⊢ <;> rw [hc] <;> dsimp only
  · exact ⟨valMinAbs_sub_add h₁, valMinAbs_sub_add h₂⟩
  · exact ⟨valMinAbs_sub_add h₁, valMinAbs_sub_add h₂⟩
  · exact ⟨by rw [valMinAbs_sub_sub_eq (by omega)]; ring, valMinAbs_sub_add h₂⟩
  · exact ⟨by rw [valMinAbs_sub_sub_eq (by omega)]; ring, valMinAbs_sub_add h₂⟩

end MainRing

namespace TwoRings
open RingData RingGeometry MainRing

section Coordinates
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {μ : T.S.Mark} {i : Fin T.Nt} {p q : Site L}
  {j : T.centerLine.Choice}

/-- The depth of a first square. -/
theorem depth_le (T : TwoRings G) (i : Fin T.Nt) : (T.Nt - 1 - i) * T.V + T.V ≤ T.Nt * T.V := by
  have h : T.Nt - 1 - i + 1 ≤ T.Nt := by have := i.isLt; omega
  calc (T.Nt - 1 - i) * T.V + T.V = (T.Nt - 1 - i + 1) * T.V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- The coordinates of a first square, for all sites of the disk. -/
theorem first_coords (hp : T.S.rho p ≤ 2 * T.S.r) :
    (T.first μ i).nrm μ.1 p = T.S.nrm μ.1 p - ((T.S.r : ℤ) - ((T.Nt - 1 - i) * T.V : ℕ) - T.r₁) ∧
      (T.first μ i).tan μ.1 p = T.S.tan μ.1 p - T.S.pos μ.1 μ.2 := by
  have h₀ := T.lengths
  have h₁ := T.depth_le i
  have h₂ := T.S.pos_le μ.1 μ.2
  have h₃ := T.S.rho_eq μ.1 p
  exact coords_of_center (T.first_center μ i) (by omega) (by omega)

/-- **Near a first square** the main ring looks like a half plane, and its inward coordinate is the inward
coordinate from the center of the first square. -/
theorem near_first' (hp : (T.first μ (j μ)).rho p ≤ 2 * (T.Nt * T.V)) :
    T.S.rho p ≤ T.S.r + 2 * (T.Nt * T.V) ∧ T.S.nrm μ.1 p = T.S.rho p ∧
      T.S.r ≤ T.S.rho p + 4 * (T.Nt * T.V) ∧ T.centerLine.v j p = -((T.first μ (j μ)).nrm μ.1 p : ℝ) := by
  have h₀ := T.lengths
  have h₁ := T.depth_le (j μ)
  have h₂ := T.pos_le' μ.1 μ.2
  -- the distance from the center of the first square
  have h₃ : supDist p (T.centerLine.ctr μ (j μ)) ≤ 2 * (T.Nt * T.V) := hp
  have h₄ : T.centerLine.rho (T.centerLine.ctr μ (j μ)) + T.centerLine.dep (j μ) = T.centerLine.r :=
    T.centerLine.rho_ctr μ (j μ)
  have h₅ : T.centerLine.rho p ≤ _ := T.centerLine.rho_le_add p (T.centerLine.ctr μ (j μ))
  have e₁ : T.centerLine.rho p = T.S.rho p := rfl
  have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
  have e₃ : T.centerLine.dep (j μ) = (T.Nt - 1 - j μ) * T.V := rfl
  rw [e₁] at h₅
  rw [e₂, e₃] at h₄
  obtain ⟨h₆, h₇⟩ := T.first_coords (μ := μ) (i := j μ) (p := p) (by omega)
  have h₈ := (T.first μ (j μ)).rho_eq μ.1 p
  have h₉ := T.S.rho_eq μ.1 p
  have h₁₀ : T.S.nrm μ.1 p = T.S.rho p := by omega
  have h₁₁ : T.centerLine.h j p = T.centerLine.dep (j μ) := by
    refine h_eq_dep ?_
    have h₁₂ := SeparatedSigns.supDist_triangle p (T.centerLine.ctr μ (j μ)) (T.centerLine.mark μ)
    rw [supDist_ctr_mark (R := T.centerLine) μ (j μ), e₃] at h₁₂
    change 8 * supDist p (T.centerLine.mark μ) ≤ T.S.u
    omega
  refine ⟨by omega, h₁₀, by omega, ?_⟩
  rw [v, h₁₁, e₁, e₂, e₃, h₆, h₁₀]
  push_cast [show T.r₁ ≤ T.S.r by omega]
  ring

theorem near_first (hp : (T.first μ (j μ)).rho p ≤ T.V) : T.S.rho p ≤ T.S.r + 2 * (T.Nt * T.V) ∧
    T.S.nrm μ.1 p = T.S.rho p ∧ T.S.r ≤ T.S.rho p + 4 * (T.Nt * T.V) ∧
      T.centerLine.v j p = -((T.first μ (j μ)).nrm μ.1 p : ℝ) :=
  near_first' (by have := T.lengths; omega)

/-- First squares at different main marks are far from each other. -/
theorem far_first {μ' : T.S.Mark} (h : μ ≠ μ') (i i' : Fin T.Nt) (p : Site L) :
    T.S.u ≤ (T.first μ i).rho p + (T.first μ' i').rho p + 2 * (T.Nt * T.V) := by
  have h₀ := T.lengths
  have h₁ := T.depth_le i
  have h₂ := T.depth_le i'
  have h₃ : T.S.u ≤ supDist (T.centerLine.mark μ) (T.centerLine.mark μ') :=
    le_supDist_mark (R := T.centerLine) (μ := μ) (μ' := μ') h
  have h₄ : supDist (T.centerLine.ctr μ i) (T.centerLine.mark μ) = (T.Nt - 1 - i) * T.V :=
    supDist_ctr_mark (R := T.centerLine) μ i
  have h₅ : supDist (T.centerLine.ctr μ' i') (T.centerLine.mark μ') = (T.Nt - 1 - i') * T.V :=
    supDist_ctr_mark (R := T.centerLine) μ' i'
  have h₆ := SeparatedSigns.supDist_triangle (T.centerLine.mark μ) (T.centerLine.ctr μ i)
    (T.centerLine.mark μ')
  have h₇ := SeparatedSigns.supDist_triangle (T.centerLine.ctr μ i) p (T.centerLine.mark μ')
  have h₈ := SeparatedSigns.supDist_triangle p (T.centerLine.ctr μ' i') (T.centerLine.mark μ')
  rw [SeparatedSigns.supDist_comm (T.centerLine.mark μ) (T.centerLine.ctr μ i)] at h₆
  rw [SeparatedSigns.supDist_comm (T.centerLine.ctr μ i) p] at h₇
  change T.S.u ≤ supDist p (T.centerLine.ctr μ i) + supDist p (T.centerLine.ctr μ' i') + 2 * (T.Nt * T.V)
  omega

/-- **The unsuccessful trials lie deep below the successful first square.** -/
theorem below_first {i i' : Fin T.Nt} (h : i < i') (hp : (T.first μ i).rho p ≤ 2 * T.r₁) :
    (T.first μ i').rho p ≤ T.Nt * T.V ∧ (T.first μ i').nrm μ.1 p + T.V ≤ 2 * T.r₁ := by
  have h₀ := T.lengths
  have h₁ := T.depth_le i
  have h₂ : (T.Nt - 1 - i') * T.V + T.V ≤ (T.Nt - 1 - i) * T.V := by
    have h₃ : T.Nt - 1 - i' + 1 ≤ T.Nt - 1 - i := by have := i'.isLt; have : (i : ℕ) < i' := h; omega
    calc (T.Nt - 1 - i') * T.V + T.V = (T.Nt - 1 - i' + 1) * T.V := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₃
  have h₃ : supDist p (T.centerLine.ctr μ i) ≤ 2 * T.r₁ := hp
  have h₄ : T.centerLine.rho (T.centerLine.ctr μ i) + T.centerLine.dep i = T.centerLine.r :=
    T.centerLine.rho_ctr μ i
  have h₅ : T.centerLine.rho p ≤ _ := T.centerLine.rho_le_add p (T.centerLine.ctr μ i)
  have e₁ : T.centerLine.rho p = T.S.rho p := rfl
  have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
  have e₃ : T.centerLine.dep i = (T.Nt - 1 - i) * T.V := rfl
  rw [e₁] at h₅
  rw [e₂, e₃] at h₄
  obtain ⟨h₆, h₇⟩ := T.first_coords (μ := μ) (i := i) (p := p) (by omega)
  obtain ⟨h₈, h₉⟩ := T.first_coords (μ := μ) (i := i') (p := p) (by omega)
  have h₁₀ := (T.first μ i).rho_eq μ.1 p
  have h₁₁ := (T.first μ i').rho_eq μ.1 p
  omega

/-- **From the mark lines to the first squares.** A site near the center line of the main ring and near the
line of a mark lies near the first square at this mark. -/
theorem near_of_line (hf : T.S.nrm μ.1 p = T.S.rho p) (hv : |T.centerLine.v j p| ≤ 2 * T.r₁)
    (ht : (T.S.tan μ.1 p - T.S.pos μ.1 μ.2).natAbs ≤ T.V) : (T.first μ (j μ)).rho p ≤ T.V := by
  have h₀ := T.lengths
  have h₁ := T.depth_le (j μ)
  have h₂ := T.pos_le' μ.1 μ.2
  have e₁ : T.centerLine.rho p = T.S.rho p := rfl
  have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
  have e₃ : T.centerLine.dep (j μ) = (T.Nt - 1 - j μ) * T.V := rfl
  have h₃ := T.centerLine.h_nonneg j p
  have h₄ : T.centerLine.h j p ≤ T.Nt * T.V := by
    have := T.centerLine.h_le j p
    exact_mod_cast this
  obtain ⟨h₅, h₆⟩ := abs_le.mp hv
  rw [v, e₁, e₂, Nat.cast_sub (by omega)] at h₅ h₆
  have h₇ : (T.S.rho p : ℝ) ≤ T.S.r + 2 * T.r₁ := by have : (0 : ℝ) ≤ T.r₁ := Nat.cast_nonneg _; linarith
  have h₇ : T.S.rho p ≤ T.S.r + 2 * T.r₁ := by exact_mod_cast h₇
  have h₈ : (T.S.r : ℝ) ≤ T.S.rho p + 3 * T.r₁ + T.Nt * T.V := by linarith
  have h₈ : T.S.r ≤ T.S.rho p + 3 * T.r₁ + T.Nt * T.V := by exact_mod_cast h₈
  have h₉ : T.centerLine.h j p = T.centerLine.dep (j μ) := by
    refine h_eq_dep ?_
    have h₁₂ := T.centerLine.supDist_le_face μ.1 p (T.centerLine.mark μ)
    rw [nrm_mark, tan_mark, e₂] at h₁₂
    change supDist p _ ≤ max (T.S.nrm μ.1 p - (T.S.r - T.r₁ : ℕ)).natAbs
      (T.S.tan μ.1 p - T.S.pos μ.1 μ.2).natAbs at h₁₂
    change 8 * supDist p (T.centerLine.mark μ) ≤ T.S.u
    omega
  rw [h₉, e₃] at h₅ h₆
  obtain ⟨h₁₀, h₁₁⟩ := T.first_coords (μ := μ) (i := j μ) (p := p) (by omega)
  have h₁₂ : (T.S.rho p : ℝ) ≤ T.S.r - ((T.Nt - 1 - j μ) * T.V : ℕ) + 2 * T.r₁ - T.r₁ := by linarith
  have h₁₃ : (T.S.r : ℝ) - ((T.Nt - 1 - j μ) * T.V : ℕ) - 2 * T.r₁ - T.r₁ ≤ T.S.rho p := by linarith
  have h₁₂ : (T.S.rho p : ℤ) ≤ T.S.r - ((T.Nt - 1 - j μ) * T.V : ℕ) + 2 * T.r₁ - T.r₁ := by exact_mod_cast h₁₂
  have h₁₃ : (T.S.r : ℤ) - ((T.Nt - 1 - j μ) * T.V : ℕ) - 2 * T.r₁ - T.r₁ ≤ T.S.rho p := by exact_mod_cast h₁₃
  rw [(T.first μ (j μ)).rho_eq μ.1 p, h₁₀, h₁₁, hf]
  omega

end Coordinates

/-! ### Chambers -/

section Chambers
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} {T : TwoRings G} {j : T.centerLine.Choice} {p q : Site L}

theorem ch_le (T : TwoRings G) (j : T.centerLine.Choice) (p : Site L) : T.ch j p ≤ T.K₁ :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem pos₁_mono (T : TwoRings G) {m m' : Fin T.K₁} (h : m ≤ m') : T.pos₁ m ≤ T.pos₁ m' := by
  have h₀ : (m : ℤ) ≤ m' := by exact_mod_cast h
  have h₁ : (m : ℤ) - T.k₁ ≤ m' - T.k₁ := by omega
  exact mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _)

/-- **The lines between the chambers.** -/
theorem lt_ch_iff (m : Fin T.K₁) : (m : ℕ) < T.ch j p ↔ (T.pos₁ m : ℝ) + T.tie p ≤ T.centerLine.v j p := by
  rw [ch, ← iff_lt_card (P := fun m => (T.pos₁ m : ℝ) + T.tie p ≤ T.centerLine.v j p)]
  intro m m' h h'
  have : (T.pos₁ m : ℝ) ≤ T.pos₁ m' := by exact_mod_cast T.pos₁_mono h
  linarith

theorem tie_bounds (T : TwoRings G) (p : Site L) : 0 ≤ T.tie p ∧ T.tie p ≤ 1 / 2 := by
  rw [tie]; split_ifs <;> norm_num

/-- The positions of the lines. -/
theorem pos₁_eq (m : ℕ) (h : m < T.K₁) : (T.pos₁ ⟨m, h⟩ : ℝ) = ((m : ℝ) - T.k₁) * T.u₁ := by
  rw [pos₁]; push_cast; rfl

/-- **The inward coordinate in the middle chambers.** -/
theorem v_of_middle (h₁ : 1 ≤ T.ch j p) (h₂ : T.ch j p < T.K₁) :
    -((T.k₁ * T.u₁ : ℕ) : ℝ) ≤ T.centerLine.v j p ∧ T.centerLine.v j p < (T.k₁ * T.u₁ : ℕ) + 1 / 2 := by
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have h₃ := (lt_ch_iff (T := T) (j := j) (p := p) ⟨0, by omega⟩).mp h₁
  have h₄ := mt (lt_ch_iff (T := T) (j := j) (p := p) ⟨2 * T.k₁, by omega⟩).mpr (by dsimp only; omega)
  have h₅ := T.tie_bounds p
  rw [pos₁_eq] at h₃ h₄
  push_cast at h₃ h₄ ⊢
  constructor <;> linarith

/-- **Outer sites.** -/
theorem ch_eq_zero (h : T.centerLine.v j p < -((T.k₁ * T.u₁ : ℕ) : ℝ)) : T.ch j p = 0 := by
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  by_contra h₁
  have h₃ := (lt_ch_iff (T := T) (j := j) (p := p) ⟨0, by omega⟩).mp (Nat.pos_of_ne_zero h₁)
  have h₅ := T.tie_bounds p
  rw [pos₁_eq] at h₃
  push_cast at h h₃
  linarith

/-- **Inner sites.** -/
theorem ch_eq_K₁ (h : ((T.k₁ * T.u₁ : ℕ) : ℝ) + 1 / 2 ≤ T.centerLine.v j p) : T.ch j p = T.K₁ := by
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have h₄ := (lt_ch_iff (T := T) (j := j) (p := p) ⟨2 * T.k₁, by omega⟩).mpr (by
    have h₅ := T.tie_bounds p
    rw [pos₁_eq]
    push_cast at h ⊢
    linarith)
  have h₅ := T.ch_le j p
  dsimp only at h₄
  omega

/-- **Close sites lie in equal or neighboring chambers.** -/
theorem ch_le_add_one (h : 101 * supDist p q + 50 < 100 * T.u₁) : T.ch j p ≤ T.ch j q + 1 := by
  by_contra h₁
  have h₂ := T.ch_le j p
  have h₃ := (lt_ch_iff (T := T) (j := j) (p := p) ⟨T.ch j q + 1, by omega⟩).mp (by dsimp only; omega)
  have h₄ := mt (lt_ch_iff (T := T) (j := j) (p := q) ⟨T.ch j q, by omega⟩).mpr (lt_irrefl _)
  have h₅ := (abs_le.mp (T.centerLine.abs_v_sub_le j p q)).2
  have h₆ := T.tie_bounds p
  have h₇ := T.tie_bounds q
  have h₈ : (101 : ℝ) * supDist p q + 50 < 100 * T.u₁ := by exact_mod_cast h
  rw [pos₁_eq] at h₃ h₄
  push_cast at h₃ h₄
  linarith

end Chambers


variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {μ : T.S.Mark} {p q x y : Site L}
  {j : T.centerLine.Choice}

/-! ### The chambers near a first square -/

/-- The shift for the sites on the lines, near a first square. -/
theorem tie_near (hp : (T.first μ (j μ)).rho p ≤ T.V) : T.tie p = if Pos μ.1 then 1 / 2 else 0 := by
  have h₀ := T.lengths
  obtain ⟨h₁, h₂, h₃, -⟩ := near_first hp
  have h₄ := T.pos_le' μ.1 μ.2
  have h₅ := (T.first_coords (μ := μ) (i := j μ) (p := p) (by omega)).2
  have h₆ := (T.first μ (j μ)).rho_eq μ.1 p
  have h₇ := sum_coords T.S.toRingData μ.1 p
  rw [tie]
  split_ifs at h₇ ⊢ with h₈ h₉ h₉
  · rfl
  · omega
  · omega
  · rfl

/-- **The chambers near a first square** are given by the numbers of marks of the lateral faces. -/
theorem ch_near (hp : (T.first μ (j μ)).rho p ≤ T.V) (b : Bool) : T.ch j p =
    if Pos μ.1 then T.K₁ - (T.first μ (j μ)).cnt (lat μ.1 b) ((T.first μ (j μ)).tan (lat μ.1 b) p)
    else (T.first μ (j μ)).cnt (lat μ.1 b) ((T.first μ (j μ)).tan (lat μ.1 b) p) := by
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have h₁ := (near_first hp).2.2.2
  have h₂ := tie_near hp
  set R := T.first μ (j μ) with hR
  set t := R.tan (lat μ.1 b) p with ht
  have h₃ : R.cnt (lat μ.1 b) t ≤ T.K₁ := R.cnt_le _ _
  have h₄ : ∀ m : Fin T.K₁, T.pos₁ m ≤ t ↔ (m : ℕ) < R.cnt (lat μ.1 b) t := fun m =>
    pos_le_iff (R := R) (f := lat μ.1 b) (t := t) m
  rw [tan_lat] at ht
  refine eq_of_lt_iff (T.ch_le j p) (by split_ifs <;> omega) fun m hm => ?_
  rw [lt_ch_iff (T := T) (j := j) (p := p) ⟨m, hm⟩, h₁, h₂]
  split_ifs at ht ⊢ with h₅
  · -- the faces right and top
    have h₆ := h₄ ⟨2 * T.k₁ - m, by omega⟩
    have h₇ : T.pos₁ ⟨2 * T.k₁ - m, by omega⟩ = -T.pos₁ ⟨m, hm⟩ := by
      simp only [pos₁]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h₇] at h₆
    dsimp only at h₆
    rw [← ht]
    constructor
    · intro h₈
      have h₉ : (T.pos₁ ⟨m, hm⟩ : ℝ) < -(t : ℝ) := by linarith
      have h₉ : T.pos₁ ⟨m, hm⟩ < -t := by exact_mod_cast h₉
      have := mt h₆.mpr (by omega)
      omega
    · intro h₈
      have h₉ := mt h₆.mp (by omega)
      have h₁₀ : T.pos₁ ⟨m, hm⟩ + 1 ≤ -t := by omega
      have h₁₀ : (T.pos₁ ⟨m, hm⟩ : ℝ) + 1 ≤ -(t : ℝ) := by exact_mod_cast h₁₀
      linarith
  · -- the faces left and bottom
    rw [← h₄ ⟨m, hm⟩, add_zero, ht]
    exact_mod_cast Iff.rfl

/-! ### The fields of the first squares -/

/-- Positions of the sites of the fields of a first square. -/
theorem fld_near {σ : (T.first μ (j μ)).Choice} {a : (T.first μ (j μ)).Arc}
    (hp : p ∈ (T.first μ (j μ)).fld σ a) :
    T.r₁ ≤ (T.first μ (j μ)).rho p + 4 * (T.N₁ * T.S.g) ∧ (T.first μ (j μ)).rho p ≤ T.r₁ + 30 * T.h₁ := by
  have h := rho_of_mem_fld hp
  change T.r₁ ≤ (T.first μ (j μ)).rho p + _ * (T.N₁ * T.S.g) ∧ (T.first μ (j μ)).rho p ≤ T.r₁ + 30 * T.h₁ at h
  omega

/-- **Every field of a first square lies in one chamber.** The fields of the outward face lie in the first
chamber, and those of the inward face in the last one. A field on a lateral face lies between two consecutive
marks. -/
theorem fld_cases (σ : (T.first μ (j μ)).Choice) (a : (T.first μ (j μ)).Arc) :
    (∀ p ∈ (T.first μ (j μ)).fld σ a, T.ch j p = 0) ∨ (∀ p ∈ (T.first μ (j μ)).fld σ a, T.ch j p = T.K₁) ∨
      ∃ b c, ∀ p ∈ (T.first μ (j μ)).fld σ a,
        (T.first μ (j μ)).nrm (lat μ.1 b) p = (T.first μ (j μ)).rho p ∧ T.ch j p = c := by
  have h₀ := T.lengths
  -- conditions for the lemmas on the arcs
  have key : ∀ p ∈ (T.first μ (j μ)).fld σ a, (T.first μ (j μ)).rho p ≤ T.V ∧
      T.r₁ ≤ (T.first μ (j μ)).rho p + 4 * (T.N₁ * T.S.g) ∧
      (T.first μ (j μ)).r < (T.first μ (j μ)).rho p + 10 * (T.first μ (j μ)).u ∧
        (T.first μ (j μ)).sec p = a := fun p hp => by
    obtain ⟨h₁, h₂⟩ := fld_near hp
    refine ⟨by omega, h₁, ?_, sec_of_mem_fld hp⟩
    change T.r₁ < (T.first μ (j μ)).rho p + 10 * T.u₁
    omega
  rcases a with ⟨f', i⟩ | c
  · rcases face_cases μ.1 f' with hf | hf | ⟨b, hf⟩
    · left
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := key p hp
      have h₅ := ((sec_eq_inl_iff h₃).mp h₄).1
      rw [hf] at h₅
      refine ch_eq_zero ?_
      rw [(near_first h₁).2.2.2, neg_lt_neg_iff, h₅]
      exact_mod_cast (by omega : T.k₁ * T.u₁ < (T.first μ (j μ)).rho p)
    · right; left
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := key p hp
      have h₅ := ((sec_eq_inl_iff h₃).mp h₄).1
      rw [hf, nrm_opp] at h₅
      refine ch_eq_K₁ ?_
      have h₆ : (-(T.first μ (j μ)).nrm μ.1 p : ℝ) = (T.first μ (j μ)).rho p := by exact_mod_cast h₅
      rw [(near_first h₁).2.2.2, h₆]
      have h₇ : ((T.k₁ * T.u₁ : ℕ) : ℝ) + 1 ≤ (T.first μ (j μ)).rho p := by
        exact_mod_cast (by omega : T.k₁ * T.u₁ + 1 ≤ (T.first μ (j μ)).rho p)
      linarith
    · right; right
      refine ⟨b, if Pos μ.1 then T.K₁ - (i + 1) else i + 1, fun p hp => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := key p hp
      obtain ⟨h₅, h₆, h₇⟩ := (sec_eq_inl_iff h₃).mp h₄
      have h₈ := (pos_le_iff _).mp h₆
      have h₉ := mt (pos_le_iff _).mpr (not_le.mpr h₇)
      rw [hf] at h₅ h₈ h₉
      change (i : ℕ) < _ at h₈
      change ¬ (i : ℕ) + 1 < _ at h₉
      refine ⟨h₅, ?_⟩
      have h₁₀ : (T.first μ (j μ)).cnt (lat μ.1 b) ((T.first μ (j μ)).tan (lat μ.1 b) p) = i + 1 := by omega
      rw [ch_near h₁ b, h₁₀]
  · obtain ⟨b, hc⟩ := corner_cases μ.1 c
    have h₅ : (∀ p ∈ (T.first μ (j μ)).fld σ (.inr c),
        (T.first μ (j μ)).cnt (lat μ.1 b) ((T.first μ (j μ)).tan (lat μ.1 b) p) = T.K₁) ∨
        ∀ p ∈ (T.first μ (j μ)).fld σ (.inr c),
          (T.first μ (j μ)).cnt (lat μ.1 b) ((T.first μ (j μ)).tan (lat μ.1 b) p) = 0 := by
      rcases hc with hc | hc
      · left
        intro p hp
        obtain ⟨-, -, h₃, h₄⟩ := key p hp
        exact cnt_eq_K (pos_le_tan_of_corner h₃ (by rw [h₄, hc]))
      · right
        intro p hp
        obtain ⟨-, -, h₃, h₄⟩ := key p hp
        exact cnt_eq_zero (tan_lt_pos_of_corner h₃ (by rw [h₄, hc]))
    by_cases hP : Pos μ.1
    · rcases h₅ with h₅ | h₅
      · exact .inl fun p hp => by rw [ch_near (key p hp).1 b, if_pos hP, h₅ p hp, Nat.sub_self]
      · exact .inr (.inl fun p hp => by rw [ch_near (key p hp).1 b, if_pos hP, h₅ p hp, Nat.sub_zero])
    · rcases h₅ with h₅ | h₅
      · exact .inr (.inl fun p hp => by rw [ch_near (key p hp).1 b, if_neg hP, h₅ p hp])
      · exact .inl fun p hp => by rw [ch_near (key p hp).1 b, if_neg hP, h₅ p hp]

/-- **The sectors on the two sides of a first square.** -/
theorem sec_lat (hp : (T.first μ (j μ)).rho p ≤ T.V) (h0 : 0 < (T.first μ (j μ)).rho p) {b : Bool}
    (hb : (T.first μ (j μ)).nrm (lat μ.1 b) p = (T.first μ (j μ)).rho p) :
    T.S.sec p = if b then T.S.arcOf μ.1 (μ.2 + 1) else T.S.arcOf μ.1 μ.2 := by
  have h₀ := T.lengths
  obtain ⟨h₁, h₂, h₃, -⟩ := near_first hp
  have h₄ := (T.first_coords (μ := μ) (i := j μ) (p := p) (by omega)).2
  rw [nrm_lat] at hb
  have h₅ : T.S.off μ p < T.S.u := by rw [off, ← h₄]; split_ifs at hb <;> omega
  rw [sec_of_off_lt (by omega) h₅]
  cases b
  · simp only [Bool.false_eq_true, if_false] at hb ⊢
    rw [if_pos (by omega)]
  · simp only [if_true] at hb ⊢
    rw [if_neg (by omega)]

/-! ### Different sectors are far from each other in the middle chambers -/

/-- In the middle chambers the inward coordinate is small, and the sites lie near the main square. -/
theorem middle_bounds (h₁ : 1 ≤ T.ch j x) (h₂ : T.ch j x < T.K₁) : |T.centerLine.v j x| ≤ 2 * T.r₁ ∧
    T.S.rho x ≤ T.S.r + 2 * T.r₁ ∧ T.S.r ≤ T.S.rho x + 3 * T.r₁ + T.Nt * T.V := by
  have h₀ := T.lengths
  obtain ⟨hv₁, hv₂⟩ := v_of_middle h₁ h₂
  have hrk : ((T.k₁ * T.u₁ : ℕ) : ℝ) + 1 ≤ T.r₁ := by exact_mod_cast (by omega : T.k₁ * T.u₁ + 1 ≤ T.r₁)
  have hr : (0 : ℝ) ≤ T.r₁ := Nat.cast_nonneg _
  have hv : |T.centerLine.v j x| ≤ 2 * T.r₁ := by
    have : (0 : ℝ) ≤ (T.k₁ * T.u₁ : ℕ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have e₁ : T.centerLine.rho x = T.S.rho x := rfl
  have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
  have h₃ := T.centerLine.h_nonneg j x
  have h₄ : T.centerLine.h j x ≤ T.Nt * T.V := by
    have := T.centerLine.h_le j x
    exact_mod_cast this
  have hv' := abs_le.mp hv
  rw [v, e₁, e₂, Nat.cast_sub (by omega)] at hv'
  have h₅ : (T.S.rho x : ℝ) ≤ T.S.r + 2 * T.r₁ := by linarith [hv'.1]
  have h₆ : (T.S.r : ℝ) ≤ T.S.rho x + 3 * T.r₁ + T.Nt * T.V := by linarith [hv'.2]
  exact ⟨hv, by exact_mod_cast h₅, by exact_mod_cast h₆⟩

/-- The sites in use of the middle chambers are not close to the lines of the main marks. There lie the
insides of the first squares. -/
theorem far_from_line (hx : x ∈ T.dom j) (h₁ : 1 ≤ T.ch j x) (h₂ : T.ch j x < T.K₁)
    (hf : T.S.nrm μ.1 x = T.S.rho x) : T.u₁ ≤ T.S.off μ x := by
  have h₀ := T.lengths
  obtain ⟨hv, h₃, h₄⟩ := middle_bounds h₁ h₂
  by_contra h₅
  rw [off] at h₅
  have h₆ := near_of_line (j := j) (μ := μ) hf hv (by omega)
  obtain ⟨hv₁, hv₂⟩ := v_of_middle h₁ h₂
  have h₇ := (T.first_coords (μ := μ) (i := j μ) (p := x) (by omega)).2
  have h₈ := (mem_filter.mp hx).2 μ
  have h₉ := (T.first μ (j μ)).rho_eq μ.1 x
  rw [(near_first h₆).2.2.2] at hv₁ hv₂
  have h₁₀ : (T.first μ (j μ)).nrm μ.1 x ≤ (T.k₁ * T.u₁ : ℕ) := by
    have : ((T.first μ (j μ)).nrm μ.1 x : ℝ) ≤ (T.k₁ * T.u₁ : ℕ) := by linarith
    exact_mod_cast this
  have h₁₁ : -((T.k₁ * T.u₁ : ℕ) : ℤ) - 1 ≤ (T.first μ (j μ)).nrm μ.1 x := by
    have : -((T.k₁ * T.u₁ : ℕ) : ℝ) - 1 ≤ (T.first μ (j μ)).nrm μ.1 x := by linarith
    exact_mod_cast this
  omega

/-- **The sectors in the middle chambers.** Two close sites lie in the same sector, if one of them is a site
in use of a middle chamber. Between the sectors lie the insides of the first squares. -/
theorem sec_eq_of_middle (hx : x ∈ T.dom j) (h₁ : 1 ≤ T.ch j x) (h₂ : T.ch j x < T.K₁)
    (hd : supDist x y < T.u₁) : T.S.sec x = T.S.sec y := by
  have h₀ := T.lengths
  obtain ⟨-, h₅, h₆⟩ := middle_bounds h₁ h₂
  -- the coordinates of the two sites on the face of the first one
  have h₇ := T.S.nrm_face x
  have h₈ := T.S.rho_le_add' x y
  have h₉ := hd
  rw [T.S.supDist_eq_face (T.S.face x) (by omega)] at h₉
  by_contra hne
  rw [sec_eq (p := x) (f := T.S.face x) (by omega), sec_eq (p := y) (f := T.S.face x) (by omega)] at hne
  obtain ⟨i, hi⟩ : ∃ i, ¬(T.S.pos (T.S.face x) i ≤ T.S.tan (T.S.face x) x ↔
      T.S.pos (T.S.face x) i ≤ T.S.tan (T.S.face x) y) := by
    by_contra h₁₀
    push Not at h₁₀
    exact hne (congrArg _ (congrArg card (filter_congr fun i _ => h₁₀ i)))
  have h₁₁ := natAbs_sub_le_of_cross hi
  have h₁₂ := far_from_line (μ := (T.S.face x, i)) hx h₁ h₂ h₇
  rw [off] at h₁₂
  dsimp only at h₁₂
  omega

/-! ### The clearance at the lines -/

/-- The mark on the lateral faces for the line between the chambers `c` and `c + 1`. -/
def lineMark (T : TwoRings G) (f : Fin 4) (c : ℕ) : Fin T.K₁ :=
  ⟨if Pos f then 2 * T.k₁ - c else min c (2 * T.k₁), by unfold K₁; split_ifs <;> omega⟩

/-- The successful first ring at the main mark `μ`. -/
local notation "R₁" => TwoRings.first T μ (j μ)

/-- **The terms that cross a line near the core.** A term outside of a first square crosses the line between
two middle chambers, and it is close to a field of this first square. Then it lies above the lateral opening
on this line, in the set `lineBox` of the first ring. -/
theorem subset_lineBox {σ : (R₁).Choice} {a : (R₁).Arc} {Z : Finset (Site L)}
    (hZ : DiamLE Z ρ₀) (ho : (R₁).IsOuter σ Z) {c l : ℕ} (hc : 1 ≤ c) (hc' : c + 1 < T.K₁)
    (hp : p ∈ Z) (hq : q ∈ Z) (ep : T.ch j p = c) (eq : T.ch j q = c + 1) (hx : x ∈ Z)
    (hy : y ∈ (R₁).fld σ a) (hxy : Site.dist x y ≤ l) (hl : 2 * l < T.u₁) :
    ∃ b, Z ⊆ (R₁).lineBox σ (lat μ.1 b, T.lineMark μ.1 c) l ∧
      ∀ z ∈ Z, T.S.sec z = if b then T.S.arcOf μ.1 (μ.2 + 1) else T.S.arcOf μ.1 μ.2 := by
  have h₀ := T.lengths
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have hr₀ : T.S.r₀ = ρ₀ := T.S.range_eq
  have hrw := T.S.range_le
  have eK : (R₁).K = T.K₁ := rfl
  have er : (R₁).r = T.r₁ := rfl
  have eu : (R₁).u = T.u₁ := rfl
  have eN : (R₁).N * (R₁).g = T.N₁ * T.S.g := rfl
  have e₀ : (R₁).r₀ = T.S.r₀ := rfl
  have ew : (R₁).w = T.S.w := rfl
  have hZ' : DiamLE Z (R₁).r₀ := by rw [e₀, hr₀]; exact hZ
  -- all sites are close to the first square
  have h₁ : (R₁).rho y ≤ T.r₁ + 30 * T.h₁ := (fld_near hy).2
  have hρ : ∀ z ∈ Z, (R₁).rho z ≤ T.r₁ + 30 * T.h₁ + l + ρ₀ := fun z hz => by
    have h₂ := (R₁).rho_le_add z x
    have h₃ := (supDist_le_dist z x).trans (hZ z hz x hx)
    have h₄ := (R₁).rho_le_add x y
    have h₅ := (supDist_le_dist x y).trans hxy
    omega
  have hV : ∀ z ∈ Z, (R₁).rho z ≤ T.V := fun z hz => by have := hρ z hz; omega
  have hdiff : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ f, ((R₁).nrm f z - (R₁).nrm f z').natAbs ≤ ρ₀ ∧
      ((R₁).tan f z - (R₁).tan f z').natAbs ≤ ρ₀ := fun z hz z' hz' f => by
    have h₂ := (supDist_le_dist z z').trans (hZ z hz z' hz')
    have h₃ := hρ z hz
    have h₄ := hρ z' hz'
    rw [(R₁).supDist_eq_face f (by omega)] at h₂
    exact max_le_iff.mp h₂
  -- the normal coordinates are small
  have hn : ∀ z ∈ Z, ((R₁).nrm μ.1 z).natAbs ≤ T.k₁ * T.u₁ + 1 + ρ₀ := fun z hz => by
    obtain ⟨h₂, h₃⟩ := v_of_middle (T := T) (j := j) (p := p) (by omega) (by omega)
    rw [(near_first (hV p hp)).2.2.2] at h₂ h₃
    have h₄ : (R₁).nrm μ.1 p ≤ (T.k₁ * T.u₁ : ℕ) := by
      have : ((R₁).nrm μ.1 p : ℝ) ≤ (T.k₁ * T.u₁ : ℕ) := by linarith
      exact_mod_cast this
    have h₅ : -((T.k₁ * T.u₁ : ℕ) : ℤ) - 1 ≤ (R₁).nrm μ.1 p := by
      have : -((T.k₁ * T.u₁ : ℕ) : ℝ) - 1 ≤ (R₁).nrm μ.1 p := by linarith
      exact_mod_cast this
    have h₆ := (hdiff z hz p hp μ.1).1
    omega
  -- so the sites lie on one lateral face
  have hout : ∀ z ∈ Z, T.r₁ ≤ (R₁).rho z + T.N₁ * T.S.g + ρ₀ := fun z hz => by
    have h₂ := le_rho_of_outer hZ' ho hz
    omega
  have htan : ∀ z ∈ Z, ((R₁).tan μ.1 z).natAbs = (R₁).rho z := fun z hz => by
    have h₂ := (R₁).rho_eq μ.1 z
    have h₃ := hn z hz
    have h₄ := hout z hz
    omega
  obtain ⟨b, hb⟩ : ∃ b, ∀ z ∈ Z, (R₁).nrm (lat μ.1 b) z = (R₁).rho z := by
    refine ⟨decide (0 < (R₁).tan μ.1 p), fun z hz => ?_⟩
    have h₂ := (hdiff z hz p hp μ.1).2
    have h₃ := htan z hz
    have h₄ := htan p hp
    have h₅ := hout z hz
    have h₆ := hout p hp
    rw [nrm_lat]
    by_cases h₇ : 0 < (R₁).tan μ.1 p
    · rw [if_pos (by simpa using h₇)]; omega
    · rw [if_neg (by simpa using h₇)]; omega
  -- the term crosses the line of a mark
  have hcr : (R₁).Crosses (lat μ.1 b, T.lineMark μ.1 c) Z := by
    have h₂ : T.ch j p = if Pos μ.1 then T.K₁ - (R₁).cnt (lat μ.1 b) ((R₁).tan (lat μ.1 b) p)
      else (R₁).cnt (lat μ.1 b) ((R₁).tan (lat μ.1 b) p) := ch_near (hV p hp) b
    have h₃ : T.ch j q = if Pos μ.1 then T.K₁ - (R₁).cnt (lat μ.1 b) ((R₁).tan (lat μ.1 b) q)
      else (R₁).cnt (lat μ.1 b) ((R₁).tan (lat μ.1 b) q) := ch_near (hV q hq) b
    have h₄ := (R₁).cnt_le (lat μ.1 b) ((R₁).tan (lat μ.1 b) p)
    have h₅ := (R₁).cnt_le (lat μ.1 b) ((R₁).tan (lat μ.1 b) q)
    have h₆ : ∀ z, (R₁).pos (lat μ.1 b) (T.lineMark μ.1 c) ≤ (R₁).tan (lat μ.1 b) z ↔
        (T.lineMark μ.1 c : ℕ) < (R₁).cnt (lat μ.1 b) ((R₁).tan (lat μ.1 b) z) := fun z =>
      pos_le_iff (R := R₁) (f := lat μ.1 b) (T.lineMark μ.1 c)
    have h₇ : ∀ z ∈ Z, 0 < (R₁).nrm (lat μ.1 b) z := fun z hz => by
      have h₈ := hb z hz
      have h₉ := hout z hz
      omega
    have h₈ : (T.lineMark μ.1 c : ℕ) = if Pos μ.1 then 2 * T.k₁ - c else min c (2 * T.k₁) := rfl
    by_cases hP : Pos μ.1
    · rw [if_pos hP] at h₂ h₃ h₈
      exact ⟨⟨q, hq, h₇ q hq, not_le.mp (mt (h₆ q).mp (by omega))⟩, p, hp, h₇ p hp, (h₆ p).mpr (by omega)⟩
    · rw [if_neg hP] at h₂ h₃ h₈
      exact ⟨⟨p, hp, h₇ p hp, not_le.mp (mt (h₆ p).mp (by omega))⟩, q, hq, h₇ q hq, (h₆ q).mpr (by omega)⟩
  have hel : ∀ z ∈ Z, (R₁).nrm (lat μ.1 b) z = (R₁).rho z ∧
      (R₁).off (lat μ.1 b, T.lineMark μ.1 c) z ≤ (R₁).r₀ ∧
      ((R₁).w : ℤ) < (R₁).elev σ (lat μ.1 b, T.lineMark μ.1 c) z := fun z hz =>
    elev_of_crosses (by omega) hZ' ho (fun z hz => by have := hρ z hz; omega) hcr hz
  refine ⟨b, fun z hz => ?_, fun z hz => sec_lat (hV z hz) (by have := hout z hz; omega) (hb z hz)⟩
  obtain ⟨-, h₂, h₃⟩ := hel z hz
  obtain ⟨-, h₄, h₅⟩ := hel x hx
  have h₆ := elev_le_dist (σ := σ) (μ := (lat μ.1 b, T.lineMark μ.1 c)) (x := x) h₅.le (by omega) hy
  have h₇ := (hdiff z hz x hx (lat μ.1 b)).1
  refine (mem_filter_univ z).mpr ⟨h₂, h₃, ?_⟩
  have h₈ : (Site.dist x y : ℤ) ≤ l := by exact_mod_cast hxy
  rw [elev] at h₆ ⊢
  dsimp only at h₆ ⊢
  omega

end TwoRings

end GibbsDepth
