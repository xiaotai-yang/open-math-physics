import GibbsDepth.TwoRings
import GibbsDepth.DiskOrder

/-!
# Absorption of the two rings into one opened disk (Section 15.4)

After the trials, a disk with two rings has the outside part `T.outHam τ H`: the kept terms and the fields
of the first squares that meet the levels of the main ring below `-1`. This file shows that this operator,
with arbitrary separate fields for the main ring, is the Hamiltonian `T.S.openedHam` of the opened virtual
disk `T.S`. The openings are those in the middle of the outward faces of the first squares. So a comparison
of pressures for all opened disks `T.S` gives one for the outside part after the trials, and the mesh does
not have to be changed.

**One first square.** `RingData.FirstAt S R₁ σ σ₁ f k m a` says that the first ring `R₁` lies at the mark
`(f, k)` of the ring `S`, that its outward face has the depth `a`, and that the opening in the middle of
this face is the selected opening of `S`. In the region `R₁.rho p ≤ 4 R₁.r` the levels of the two rings are
compared:
* `FirstAt.v_eq`, `FirstAt.z_eq`: near the first square the coordinates of `S` are `v = r₁ - nrm f p - dep`
  and `z = ` the distance to the middle opening.
* `FirstAt.lev_ge`: a site with level at least `-30` in the first ring has level at least `-30` in `S`. The
  reason is that the half height of `S` is at least the total displacement `N₁ g₁` of the openings of the
  first ring, except close to the middle opening. There the two depths agree.
* `FirstAt.fld_subset`: the support of every field of the first ring lies in the support of one field of
  `S`.
* `FirstAt.outer_iff_of_crosses`: a term across the mark line is an outer term for both rings or for none.
  This holds above the inward half of the first square. It is false below the inward face, where the terms
  are outside of the first ring but deep inside of `S`.
* `FirstAt.subset_fld`: a term near the first square that is an outer term for exactly one of the two rings
  lies in the support of one field of `S`.

**Between the first squares.** The ring of the virtual disk lies outside of the center line of the main
ring, by almost the radius `r₁` of the first squares, see `TwoRingAbsorb.v_centerLine_le`. So all sites with
levels of the main ring at least `-10` have a positive level in `S`. A term across a mark line that meets
the levels below `-1` of the main ring lies high above the opening.

**Main results.**
* `DiskData.exists_openedHam_eq`: terms and fields that lie in the supports of single fields can be
  absorbed.
* `TwoRings.exists_openedHam_eq`: the outside part after the trials is the Hamiltonian of an opened disk
  `S`. The norms of its fields are at most `100 r² (b + cap + cap')`.
* `TwoRings.comparison_of_openedHam`: the consequence for comparisons of pressures.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth


/-! ### A first ring behind an opening of an outer ring -/

namespace RingData
open RingGeometry
variable {L : ℕ}

/-- The site with the coordinates of `p` is `p`. -/
theorem site_nrm_tan (R : RingData L) (f : Fin 4) (p : Site L) : R.site f (R.nrm f p) (R.tan f p) = p := by
  have h₁ : ((R.X p : ℤ) : ZMod L) = p.1 - R.c.1 := ZMod.coe_valMinAbs _
  have h₂ : ((R.Y p : ℤ) : ZMod L) = p.2 - R.c.2 := ZMod.coe_valMinAbs _
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [site, nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three,
      Matrix.cons_val, Int.cast_neg, h₁, h₂] <;>
    ext <;> simp

/-- **The first ring `R₁` at an opening of the outer ring `S`.** The center of the first square lies below
the mark `(f, k)` of `S`, and its outward face, which is the face `f` as for `S`, has the depth `a` below
the square of radius `S.r`. The mark `m` in the middle of every face is at position `0`. The selected
opening in the middle of the outward face is the selected opening of `S` at the mark `(f, k)`: it has the
same radius and the same center. The half height of `S` is the total displacement `N₁ g₁` of the candidates
of the first ring. -/
structure FirstAt (S R₁ : RingData L) (σ : S.Choice) (σ₁ : R₁.Choice) (f : Fin 4) (k : Fin S.K)
    (m : Fin R₁.K) (a : ℕ) : Prop where
  center : R₁.c = S.site f ((S.r : ℤ) - a - R₁.r) (S.pos f k)
  middle : ∀ f', R₁.pos f' m = 0
  depth : S.dep (σ (f, k)) = a + R₁.dep (σ₁ (f, m))
  width : R₁.w = S.w
  height : S.hmax = R₁.N * R₁.g
  /-- The first square is small compared with the distance of the marks of `S`. -/
  small : 100 * (a + R₁.r) ≤ S.u
  /-- The first square lies in the region where the fields of `S` can act. -/
  deep : a + 5 * R₁.r ≤ 4 * (S.N * S.g)

namespace FirstAt
variable {S R₁ : RingData L} {σ : S.Choice} {σ₁ : R₁.Choice} {f : Fin 4} {k : Fin S.K} {m : Fin R₁.K} {a : ℕ}
  {p q : Site L}

/-- The coordinates for the two rings differ by a translation. -/
theorem site_eq (h : FirstAt S R₁ σ σ₁ f k m a) (x y : ℤ) :
    R₁.site f x y = S.site f ((S.r : ℤ) - a - R₁.r + x) (S.pos f k + y) := by
  have hc := h.center
  obtain rfl | rfl | rfl | rfl := fin4 f <;>
    simp only [site, Matrix.cons_val] at hc ⊢ <;> rw [hc] <;> ext <;> push_cast <;> ring

theorem coords (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.nrm f p = (S.r : ℤ) - a - R₁.r + R₁.nrm f p ∧ S.tan f p = S.pos f k + R₁.tan f p := by
  haveI := S.neZero
  have h₀ := S.scales
  have h₁ := h.small
  have h₂ := R₁.rho_eq f p
  have h₃ := S.pos_le f k
  have e : S.site f ((S.r : ℤ) - a - R₁.r + R₁.nrm f p) (S.pos f k + R₁.tan f p) = p := by
    rw [← h.site_eq, site_nrm_tan]
  constructor
  · conv_lhs => rw [← e]
    exact nrm_site f (by omega)
  · conv_lhs => rw [← e]
    exact tan_site f (by omega)

/-- Near the first square the distance from the center of `S` is the coordinate in the normal direction. -/
theorem rho_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    (S.rho p : ℤ) = (S.r : ℤ) - a - R₁.r + R₁.nrm f p := by
  have h₀ := S.scales
  have h₁ := h.small
  have h₂ := R₁.rho_eq f p
  have h₃ := S.pos_le f k
  obtain ⟨h₄, h₅⟩ := h.coords hp
  have h₆ := S.rho_eq f p
  omega

theorem mark_dist (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    supDist p (S.mark (f, k)) ≤ a + 5 * R₁.r := by
  have h₂ := R₁.rho_eq f p
  obtain ⟨h₄, h₅⟩ := h.coords hp
  have h₆ : supDist p (S.mark (f, k)) ≤ max (S.nrm f p - S.r).natAbs (S.tan f p - S.pos f k).natAbs := by
    have h₇ := S.supDist_le_face f p (S.mark (f, k))
    rwa [nrm_mark (f, k), tan_mark (f, k)] at h₇
  omega

/-- **The openings agree.** -/
theorem ctr_eq (h : FirstAt S R₁ σ σ₁ f k m a) :
    S.ctr (f, k) (σ (f, k)) = R₁.ctr (f, m) (σ₁ (f, m)) := by
  have h₁ := h.depth
  rw [ctr, ctr, h.site_eq, h.middle f]
  congr 1
  · push_cast [h₁]
    ring
  · ring

/-- The interpolated depth of `S` is constant near the first square. -/
theorem h_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.h σ p = S.dep (σ (f, k)) := by
  have h₁ := h.mark_dist hp
  have h₂ := h.small
  exact h_eq_dep (by omega)

/-- **The coordinate `v` of the outer ring near the first square.** -/
theorem v_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.v σ p = R₁.r - (R₁.nrm f p : ℝ) - R₁.dep (σ₁ (f, m)) := by
  have h₁ : (S.rho p : ℝ) = S.r - a - R₁.r + (R₁.nrm f p : ℝ) := by exact_mod_cast h.rho_eq hp
  rw [v, h.h_eq hp, h.depth, h₁]
  push_cast
  ring

/-- **The nearest opening of the outer ring is the one in the middle of the outward face.** -/
theorem z_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.z σ p = supDist p (R₁.ctr (f, m) (σ₁ (f, m))) := by
  have h₀ := S.scales
  have h₁ := h.mark_dist hp
  have h₂ := h.small
  rw [← h.ctr_eq]
  refine le_antisymm (z_le (f, k)) ?_
  obtain ⟨μ, hμ⟩ := S.exists_z σ p
  rw [hμ]
  by_cases hk : μ = (f, k)
  · rw [hk]
  · have h₃ := S.le_supDist_mark (Ne.symm hk)
    have h₄ := dep_add_le (σ μ)
    have h₅ := dep_add_le (σ (f, k))
    have h₆ := supDist_ctr_mark μ (σ μ)
    have h₇ := supDist_ctr_mark (f, k) (σ (f, k))
    have h₈ := SeparatedSigns.supDist_triangle p (S.mark (f, k)) (S.ctr (f, k) (σ (f, k)))
    have h₉ := SeparatedSigns.supDist_triangle (S.mark (f, k)) p (S.mark μ)
    have h₁₀ := SeparatedSigns.supDist_triangle p (S.ctr μ (σ μ)) (S.mark μ)
    rw [SeparatedSigns.supDist_comm (S.mark (f, k)) (S.ctr (f, k) (σ (f, k)))] at h₈
    rw [SeparatedSigns.supDist_comm (S.mark (f, k)) p] at h₉
    omega

theorem z_le_z (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) : R₁.z σ₁ p ≤ S.z σ p := by
  rw [h.z_eq hp]
  exact z_le (f, m)

/-- A site that is not in an opening of the first ring is not in an opening of the outer ring. -/
theorem occ (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) (ho : R₁.Occ σ₁ p) : S.Occ σ p := by
  have h₁ := h.z_le_z hp
  have h₂ := h.width
  unfold Occ at ho ⊢
  omega

/-- The half height of the first ring is smaller. -/
theorem H_le_H (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) : R₁.H σ₁ p ≤ S.H σ p := by
  have h₁ : (R₁.z σ₁ p : ℝ) ≤ S.z σ p := by exact_mod_cast h.z_le_z hp
  have h₂ : (R₁.w : ℝ) = S.w := by exact_mod_cast h.width
  have h₃ : (R₁.hmax : ℝ) ≤ S.hmax := by
    have h₄ := R₁.scales
    have h₅ := h.height
    exact_mod_cast (by omega : R₁.hmax ≤ S.hmax)
  exact min_le_min h₃ (by linarith)

/-- **Near the middle opening the depths agree. Farther away the half height of the outer ring is maximal.**
-/
theorem near_or_far (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    R₁.h σ₁ p = R₁.dep (σ₁ (f, m)) ∨ (800 * (R₁.N * R₁.g) ≤ S.z σ p ∧ S.H σ p = R₁.N * R₁.g) := by
  by_cases h₁ : 8 * supDist p (R₁.mark (f, m)) ≤ R₁.u
  · exact .inl (h_eq_dep h₁)
  · right
    have h₂ := R₁.scales
    have h₃ := dep_add_le (σ₁ (f, m))
    have h₄ := supDist_ctr_mark (f, m) (σ₁ (f, m))
    have h₅ := SeparatedSigns.supDist_triangle p (R₁.ctr (f, m) (σ₁ (f, m))) (R₁.mark (f, m))
    rw [← h.z_eq hp] at h₅
    have h₆ := h.height
    have h₇ : 800 * (R₁.N * R₁.g) ≤ S.z σ p := by omega
    refine ⟨h₇, ?_⟩
    rw [H_eq_hmax (by omega), h₆]
    push_cast
    ring

/-- **Comparison of the two coordinates.** -/
theorem v_ge (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) : R₁.v σ₁ p ≤ S.v σ p ∨
    (S.H σ p = R₁.N * R₁.g ∧ R₁.v σ₁ p - R₁.N * R₁.g ≤ S.v σ p) := by
  have h₁ : (R₁.nrm f p : ℝ) ≤ R₁.rho p := by exact_mod_cast R₁.nrm_le_rho f p
  rw [h.v_eq hp, v]
  rcases h.near_or_far hp with h₂ | ⟨-, h₂⟩
  · left
    rw [h₂]
    linarith
  · right
    have h₃ := R₁.h_nonneg σ₁ p
    have h₄ : (R₁.dep (σ₁ (f, m)) : ℝ) + R₁.g ≤ R₁.N * R₁.g := by exact_mod_cast dep_add_le (σ₁ (f, m))
    have h₅ : (0 : ℝ) ≤ R₁.g := Nat.cast_nonneg _
    exact ⟨h₂, by linarith⟩

/-- **The levels.** A site of the first ring with level at least `-30` has level at least `-30` in the outer
ring. -/
theorem lev_ge (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) (ho : R₁.Occ σ₁ p)
    (hl : -30 ≤ R₁.lev σ₁ p) : -30 ≤ S.lev σ p := by
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇, s₈⟩ := R₁.scales_real
  have h₁ : -30 * R₁.H σ₁ p ≤ R₁.v σ₁ p := by
    rw [v_eq_lev_mul ho]
    exact mul_le_mul_of_nonneg_right hl (R₁.H_pos σ₁ p).le
  have h₂ := h.H_le_H hp
  have h₃ := R₁.H_le_hmax σ₁ p
  rw [lev_of_occ (h.occ hp ho), le_div_iff₀ (S.H_pos σ p)]
  rcases h.v_ge hp with h₄ | ⟨h₄, h₅⟩
  · linarith
  · rw [h₄]
    linarith

end FirstAt

end RingData


namespace RingData
open RingGeometry
variable {L : ℕ}

namespace FirstAt
variable {S R₁ : RingData L} {σ : S.Choice} {σ₁ : R₁.Choice} {f : Fin 4} {k : Fin S.K} {m : Fin R₁.K} {a : ℕ}
  {p q : Site L} {Z : Finset (Site L)}

/-! ### Terms that are outer terms for one ring only -/

/-- A site close to an opening of the first ring that is not an opening of the outer ring. The outer ring
has the maximal half height there, and the level is not much smaller than `-1`. -/
theorem lev_ge_of_opening (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r)
    (hd : Site.dist p q ≤ R₁.r₀) (ho : ¬ R₁.Occ σ₁ p) (hS : S.Occ σ p) (hSq : S.Occ σ q) :
    -2 ≤ S.lev σ q := by
  have h₀ := R₁.scales
  obtain ⟨s₁, s₂, s₃, s₄, -, -, s₇, s₈⟩ := R₁.scales_real
  have h₁ := h.height
  have h₂ := h.width
  obtain ⟨ν, hν⟩ := R₁.exists_z σ₁ p
  have hz : supDist p (R₁.ctr ν (σ₁ ν)) ≤ R₁.w := hν ▸ not_lt.mp ho
  -- it is another opening
  have hne : ν ≠ (f, m) := fun hne => by
    have h₃ := h.z_eq hp
    unfold Occ at hS
    rw [hne] at hz
    omega
  have h₃ := R₁.le_supDist_mark hne
  have h₄ := dep_add_le (σ₁ ν)
  have h₅ := dep_add_le (σ₁ (f, m))
  have h₆ := supDist_ctr_mark ν (σ₁ ν)
  have h₇ := supDist_ctr_mark (f, m) (σ₁ (f, m))
  have h₈ := SeparatedSigns.supDist_triangle (R₁.mark ν) (R₁.ctr ν (σ₁ ν)) (R₁.mark (f, m))
  have h₉ := SeparatedSigns.supDist_triangle (R₁.ctr ν (σ₁ ν)) p (R₁.mark (f, m))
  have h₁₀ := SeparatedSigns.supDist_triangle p (R₁.ctr (f, m) (σ₁ (f, m))) (R₁.mark (f, m))
  rw [SeparatedSigns.supDist_comm (R₁.mark ν) (R₁.ctr ν (σ₁ ν))] at h₈
  rw [SeparatedSigns.supDist_comm (R₁.ctr ν (σ₁ ν)) p] at h₉
  rw [← h.z_eq hp] at h₁₀
  have h₁₁ := S.z_le_add σ p q
  have h₁₂ := supDist_le_dist p q
  have hH : S.H σ q = R₁.N * R₁.g := by
    rw [H_eq_hmax (by omega), h₁]
    push_cast
    ring
  -- the coordinate `v`
  have h₁₃ := R₁.rho_le_add p (R₁.ctr ν (σ₁ ν))
  have h₁₄ := rho_ctr ν (σ₁ ν)
  have h₁₅ : (R₁.nrm f p : ℝ) ≤ R₁.r + R₁.w := by
    have := R₁.nrm_le_rho f p
    exact_mod_cast (by omega : R₁.nrm f p ≤ R₁.r + R₁.w)
  have h₁₆ : (R₁.dep (σ₁ (f, m)) : ℝ) ≤ R₁.N * R₁.g := by
    exact_mod_cast (by omega : R₁.dep (σ₁ (f, m)) ≤ R₁.N * R₁.g)
  have h₁₇ := (abs_le.mp (S.abs_v_sub_le σ p q)).2
  have h₁₈ : (supDist p q : ℝ) ≤ R₁.r₀ := by exact_mod_cast h₁₂.trans hd
  rw [h.v_eq hp] at h₁₇
  rw [lev_of_occ hSq, le_div_iff₀ (S.H_pos σ q), hH]
  linarith

/-- **Outer terms of the outer ring that are not outer terms of the first ring** have levels at least `-30`
in the outer ring. -/
theorem lev_ge_of_outer (h : FirstAt S R₁ σ σ₁ f k m a) (hZ : DiamLE Z R₁.r₀)
    (hr : ∀ p ∈ Z, R₁.rho p ≤ 4 * R₁.r) (h₁ : S.IsOuter σ Z) (h₂ : ¬ R₁.IsOuter σ₁ Z) (hp : p ∈ Z) :
    S.Occ σ p ∧ -30 ≤ S.lev σ p := by
  refine ⟨h₁.1 p hp, ?_⟩
  by_cases ho : ∀ q ∈ Z, R₁.Occ σ₁ q
  · refine h.lev_ge (hr p hp) (ho p hp) ?_
    by_contra h₃
    exact h₂ ⟨ho, p, hp, by linarith [not_le.mp h₃]⟩
  · obtain ⟨q, hq, h₃⟩ : ∃ q ∈ Z, ¬ R₁.Occ σ₁ q := by
      by_contra h₃
      exact ho fun q hq => by_contra fun h₄ => h₃ ⟨q, hq, h₄⟩
    have := h.lev_ge_of_opening (hr q hq) (hZ q hq p hp) h₃ (h₁.1 q hq) (h₁.1 p hp)
    linarith

/-- **Outer terms of the first ring that are not outer terms of the outer ring** have levels at least `-1`
in the outer ring. -/
theorem lev_ge_of_outer_first (h : FirstAt S R₁ σ σ₁ f k m a) (hr : ∀ p ∈ Z, R₁.rho p ≤ 4 * R₁.r)
    (h₁ : R₁.IsOuter σ₁ Z) (h₂ : ¬ S.IsOuter σ Z) (hp : p ∈ Z) : S.Occ σ p ∧ -1 ≤ S.lev σ p := by
  have h₃ : ∀ q ∈ Z, S.Occ σ q := fun q hq => h.occ (hr q hq) (h₁.1 q hq)
  refine ⟨h₃ p hp, ?_⟩
  by_contra h₄
  exact h₂ ⟨h₃, p, hp, not_le.mp h₄⟩

/-! ### Terms across the mark line -/

theorem elev_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.elev σ (f, k) p = R₁.elev σ₁ (f, m) p := by
  have h₁ := (h.coords hp).1
  have h₂ := h.depth
  simp only [elev]
  omega

theorem off_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.off (f, k) p = (R₁.tan f p).natAbs := by
  have h₁ := (h.coords hp).2
  simp only [off]
  omega

theorem off_eq_first (h : FirstAt S R₁ σ σ₁ f k m a) : R₁.off (f, m) p = (R₁.tan f p).natAbs := by
  have h₁ := h.middle f
  simp only [off]
  omega

/-- **Near the mark line, above the inward half of the first square**, a site is in an opening of the outer
ring if and only if it is in an opening of the first ring. -/
theorem occ_iff_of_off (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r)
    (ht : (R₁.tan f p).natAbs ≤ S.w) (hn : -(R₁.r : ℤ) ≤ 2 * R₁.nrm f p) : S.Occ σ p ↔ R₁.Occ σ₁ p := by
  refine ⟨fun hS => ?_, h.occ hp⟩
  by_contra ho
  have h₀ := R₁.scales
  have h₂ := h.width
  obtain ⟨ν, hν⟩ := R₁.exists_z σ₁ p
  have hz : supDist p (R₁.ctr ν (σ₁ ν)) ≤ R₁.w := hν ▸ not_lt.mp ho
  have hne : ν ≠ (f, m) := fun hne => by
    have h₃ := h.z_eq hp
    unfold Occ at hS
    rw [hne] at hz
    omega
  haveI := R₁.neZero
  have h₃ := dep_add_le (σ₁ ν)
  have h₄ := rho_ctr ν (σ₁ ν)
  have hLL : 2 * (R₁.rho p + R₁.rho (R₁.ctr ν (σ₁ ν))) < L := by
    have := h.small
    have := S.scales
    omega
  rw [R₁.supDist_eq_face ν.1 hLL, nrm_ctr, tan_ctr] at hz
  by_cases hf : ν.1 = f
  · have hi : ν.2 ≠ m := fun hi => hne (Prod.ext hf hi)
    have h₅ := h.middle f
    rw [hf] at hz
    rcases lt_or_gt_of_ne hi with hi | hi
    · have := R₁.gap f _ _ hi
      omega
    · have := R₁.gap f _ _ hi
      omega
  · have h₅ := R₁.nrm_le_of_ne hf p
    omega

/-- **The levels near the mark line.** Above the inward half of the first square both levels are smaller
than `-1`, or both are positive. -/
theorem lev_lt_iff_of_off (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r)
    (ht : (R₁.tan f p).natAbs ≤ S.w) (hn : -(R₁.r : ℤ) ≤ 2 * R₁.nrm f p) (ho : R₁.Occ σ₁ p) :
    S.lev σ p < -1 ↔ R₁.lev σ₁ p < -1 := by
  have hS := h.occ hp ho
  have h₀ := R₁.scales
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ := R₁.scales_real
  have h₁ := h.elev_eq hp
  have h₂ := h.width
  have h₃ := h.off_eq hp
  have h₄ := h.off_eq_first (p := p)
  -- the site is above or below the opening
  have h₅ : (S.w : ℤ) < S.elev σ (f, k) p ∨ S.elev σ (f, k) p < -S.w := by
    have h₆ : R₁.w < R₁.z σ₁ p := ho
    have h₇ : R₁.z σ₁ p ≤ _ := z_le (f, m)
    have h₈ : supDist p (R₁.ctr (f, m) (σ₁ (f, m))) ≤
        max (R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m)))).natAbs (R₁.tan f p - R₁.pos f m).natAbs := by
      have h₉ := R₁.supDist_le_face f p (R₁.ctr (f, m) (σ₁ (f, m)))
      rwa [nrm_ctr (f, m), tan_ctr (f, m)] at h₉
    have h₉ := h.middle f
    have h₁₀ : R₁.elev σ₁ (f, m) p = R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m))) := rfl
    omega
  rcases h₅ with h₅ | h₅
  · -- above the opening
    have h₆ := (lev_le_of_elev h₅ (by omega)).2
    have h₇ := (lev_le_of_elev (R := R₁) (σ := σ₁) (μ := (f, m)) (x := p) (by omega) (by omega)).2
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · -- below the opening
    have h₆ : 0 ≤ S.v σ p := by
      have h₇ : R₁.elev σ₁ (f, m) p = R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m))) := rfl
      have h₈ : (R₁.nrm f p : ℝ) + R₁.dep (σ₁ (f, m)) ≤ R₁.r := by
        exact_mod_cast (by omega : R₁.nrm f p + R₁.dep (σ₁ (f, m)) ≤ R₁.r)
      rw [h.v_eq hp]
      linarith
    have h₇ : 0 ≤ R₁.v σ₁ p := by
      have h₈ : R₁.elev σ₁ (f, m) p = R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m))) := rfl
      have h₉ := R₁.rho_eq f p
      have h₁₀ := R₁.h_le σ₁ p
      rw [v]
      rcases le_or_gt (2 * R₁.rho p) (R₁.r + 2 * R₁.w) with h₁₁ | h₁₁
      · have h₁₂ : 2 * (R₁.rho p : ℝ) ≤ R₁.r + 2 * R₁.w := by exact_mod_cast h₁₁
        linarith
      · have h₁₂ : (R₁.rho p : ℤ) = R₁.nrm f p := by omega
        have h₁₃ : (R₁.rho p : ℝ) = R₁.nrm f p := by exact_mod_cast h₁₂
        rcases h.near_or_far hp with h₁₄ | ⟨h₁₄, -⟩
        · have h₁₅ : (R₁.nrm f p : ℝ) + R₁.dep (σ₁ (f, m)) ≤ R₁.r := by
            exact_mod_cast (by omega : R₁.nrm f p + R₁.dep (σ₁ (f, m)) ≤ R₁.r)
          rw [h₁₄, h₁₃]
          linarith
        · have h₁₅ : supDist p (R₁.ctr (f, m) (σ₁ (f, m))) ≤
              max (R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m)))).natAbs (R₁.tan f p - R₁.pos f m).natAbs := by
            have h₁₆ := R₁.supDist_le_face f p (R₁.ctr (f, m) (σ₁ (f, m)))
            rwa [nrm_ctr (f, m), tan_ctr (f, m)] at h₁₆
          rw [h.z_eq hp] at h₁₄
          have h₁₆ := h.middle f
          have h₁₇ : R₁.nrm f p + 700 * (R₁.N * R₁.g : ℕ) ≤ R₁.r := by omega
          have h₁₈ : (R₁.nrm f p : ℝ) + 700 * (R₁.N * R₁.g) ≤ R₁.r := by exact_mod_cast h₁₇
          rw [h₁₃]
          linarith
    rw [v_eq_lev_mul hS] at h₆
    rw [v_eq_lev_mul ho] at h₇
    have h₈ := (mul_nonneg_iff_of_pos_right (S.H_pos σ p)).mp h₆
    have h₉ := (mul_nonneg_iff_of_pos_right (R₁.H_pos σ₁ p)).mp h₇
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- **Terms across the mark line** above the inward half of the first square are outer terms for both rings
or for none of them. This is false below the inward face, where the terms are outside of the first ring but
deep inside of the outer ring. -/
theorem outer_iff_of_crosses (h : FirstAt S R₁ σ σ₁ f k m a) (hw : R₁.r₀ ≤ S.w) (hZ : DiamLE Z R₁.r₀)
    (hr : ∀ p ∈ Z, R₁.rho p ≤ 4 * R₁.r) (hn : ∀ p ∈ Z, -(R₁.r : ℤ) ≤ 2 * R₁.nrm f p)
    (hc : S.Crosses (f, k) Z) : S.IsOuter σ Z ↔ R₁.IsOuter σ₁ Z := by
  haveI := R₁.neZero
  obtain ⟨⟨p, hp, -, h₁⟩, q, hq, -, h₂⟩ := hc
  simp only at h₁ h₂
  have h₃ := (h.coords (hr p hp)).2
  have h₄ := (h.coords (hr q hq)).2
  -- all sites are close to the line
  have hdiff : ∀ x ∈ Z, ∀ y ∈ Z, (R₁.tan f x - R₁.tan f y).natAbs ≤ R₁.r₀ := fun x hx y hy => by
    have h₅ := (supDist_le_dist x y).trans (hZ x hx y hy)
    have h₆ := hr x hx
    have h₇ := hr y hy
    rw [R₁.supDist_eq_face f (by have := h.small; have := S.scales; have := R₁.scales; omega)] at h₅
    exact (max_le_iff.mp h₅).2
  have ht : ∀ x ∈ Z, (R₁.tan f x).natAbs ≤ S.w := fun x hx => by
    have h₅ := hdiff x hx p hp
    have h₆ := hdiff x hx q hq
    omega
  have hocc : (∀ x ∈ Z, S.Occ σ x) ↔ ∀ x ∈ Z, R₁.Occ σ₁ x :=
    forall₂_congr fun x hx => h.occ_iff_of_off (hr x hx) (ht x hx) (hn x hx)
  constructor
  · rintro ⟨h₅, x, hx, h₆⟩
    have h₇ := hocc.mp h₅
    exact ⟨h₇, x, hx, (h.lev_lt_iff_of_off (hr x hx) (ht x hx) (hn x hx) (h₇ x hx)).mp h₆⟩
  · rintro ⟨h₅, x, hx, h₆⟩
    exact ⟨hocc.mpr h₅, x, hx, (h.lev_lt_iff_of_off (hr x hx) (ht x hx) (hn x hx) (h₅ x hx)).mpr h₆⟩

end FirstAt

end RingData


namespace RingData
open RingGeometry
variable {L : ℕ}

/-- **An arc does not cross the lines through the center**, if every face has a mark in the middle. So the
tangential coordinate of a face has the same sign for all sites of the arc near the square. -/
theorem tan_sign (R : RingData L) {m : Fin R.K} (hm : ∀ f, R.pos f m = 0) (a : R.Arc) (f : Fin 4) :
    (∀ p, R.r < R.rho p + 10 * R.u → R.sec p = a → R.tan f p < 0) ∨
      ∀ p, R.r < R.rho p + 10 * R.u → R.sec p = a → 0 ≤ R.tan f p := by
  have h₀ := R.scales
  rcases a with ⟨f', i⟩ | j
  · have h₁ := hm f'
    -- the arc lies on one side of the middle mark of its face
    have h₂ : (∀ p, R.r < R.rho p + 10 * R.u → R.sec p = .inl (f', i) →
          R.nrm f' p = R.rho p ∧ R.tan f' p < 0) ∨
        ∀ p, R.r < R.rho p + 10 * R.u → R.sec p = .inl (f', i) → R.nrm f' p = R.rho p ∧ 0 ≤ R.tan f' p := by
      rcases le_or_gt (R.hi i) m with h₃ | h₃
      · have h₄ := R.pos_mono f' h₃
        left
        intro p hp hs
        obtain ⟨h₅, h₆, h₇⟩ := (sec_eq_inl_iff hp).mp hs
        exact ⟨h₅, by omega⟩
      · have h₄ : m ≤ R.lo i := by
          rw [Fin.lt_def] at h₃
          rw [Fin.le_def]
          simp only [hi] at h₃
          simp only [lo]
          omega
        have h₅ := R.pos_mono f' h₄
        right
        intro p hp hs
        obtain ⟨h₆, h₇, h₈⟩ := (sec_eq_inl_iff hp).mp hs
        exact ⟨h₆, by omega⟩
    rcases h₂ with h₂ | h₂ <;> obtain rfl | rfl | rfl | rfl := fin4 f <;>
      obtain rfl | rfl | rfl | rfl := fin4 f' <;>
      first
        | (left; intro p hp hs; have h₃ := h₂ p hp hs; have h₄ := R.nrm_le_rho 0 p
           simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at *
           omega)
        | (right; intro p hp hs; have h₃ := h₂ p hp hs; have h₄ := R.nrm_le_rho 0 p
           simp only [nrm_zero, nrm_one, nrm_two, nrm_three, tan_zero, tan_one, tan_two, tan_three] at *
           omega)
  · obtain rfl | rfl | rfl | rfl := fin4 f <;> obtain rfl | rfl | rfl | rfl := fin4 j <;>
      first
        | (left; intro p hp hs; obtain ⟨h₁, h₂, h₃, h₄⟩ := corner_coords hp hs
           simp only [tan_zero, tan_one, tan_two, tan_three, Fin.isValue, forall_const] at *
           omega)
        | (right; intro p hp hs; obtain ⟨h₁, h₂, h₃, h₄⟩ := corner_coords hp hs
           simp only [tan_zero, tan_one, tan_two, tan_three, Fin.isValue, forall_const] at *
           omega)

namespace FirstAt
variable {S R₁ : RingData L} {σ : S.Choice} {σ₁ : R₁.Choice} {f : Fin 4} {k : Fin S.K} {m : Fin R₁.K} {a : ℕ}
  {p q : Site L} {Z : Finset (Site L)}

/-- **The arcs of the outer ring near the first square**: the mark line of `S` is the middle line of the first
square. -/
theorem sec_eq (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.sec p = if R₁.tan f p < 0 then S.arcOf f k else S.arcOf f (k + 1) := by
  have h₀ := S.scales
  have h₁ := h.small
  obtain ⟨h₂, h₃⟩ := h.coords hp
  have h₄ := R₁.rho_eq f p
  have h₅ := sec_of_off_lt (R := S) (μ := (f, k)) (x := p) (by dsimp only; omega)
    (by rw [off]; dsimp only; omega)
  rw [h₅]
  dsimp only
  exact if_congr (by omega) rfl rfl

/-- Near the first square all sites are in the region of the fields. -/
theorem le_rho (h : FirstAt S R₁ σ σ₁ f k m a) (hp : R₁.rho p ≤ 4 * R₁.r) :
    S.r ≤ S.rho p + 4 * (S.N * S.g) := by
  have h₁ := h.rho_eq hp
  have h₂ := h.deep
  have h₃ := R₁.rho_eq f p
  omega

/-- **The fields of the first ring** can be absorbed: the support of every one of them lies in the support
of one field of the outer ring. -/
theorem fld_subset [NeZero L] (h : FirstAt S R₁ σ σ₁ f k m a) (a₁ : R₁.Arc) :
    ∃ a', R₁.fld σ₁ a₁ ⊆ S.fld σ a' := by
  have h₀ := R₁.scales
  have key : ∀ p ∈ R₁.fld σ₁ a₁, R₁.rho p ≤ 4 * R₁.r ∧ R₁.r < R₁.rho p + 10 * R₁.u ∧ R₁.sec p = a₁ ∧
      ∀ a', S.sec p = a' → p ∈ S.fld σ a' := fun p hp => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_fld.mp hp
    have h₅ := rho_le_of_le_lev h₁ h₂
    have h₆ : R₁.rho p ≤ 4 * R₁.r := by omega
    exact ⟨h₆, by omega, h₄, fun a' ha => mem_fld.mpr ⟨h.occ h₆ h₁, h.lev_ge h₆ h₁ h₂, h.le_rho h₆, ha⟩⟩
  rcases R₁.tan_sign h.middle a₁ f with h₁ | h₁
  · refine ⟨S.arcOf f k, fun p hp => ?_⟩
    obtain ⟨h₂, h₃, h₄, h₅⟩ := key p hp
    exact h₅ _ (by rw [h.sec_eq h₂, if_pos (h₁ p h₃ h₄)])
  · refine ⟨S.arcOf f (k + 1), fun p hp => ?_⟩
    obtain ⟨h₂, h₃, h₄, h₅⟩ := key p hp
    exact h₅ _ (by rw [h.sec_eq h₂, if_neg (not_lt.mpr (h₁ p h₃ h₄))])

/-- **The terms near the first square that are outer terms for exactly one of the two rings** can be
absorbed: every one of them lies in the support of one field of the outer ring. For outer terms of the first
ring the statement needs that they do not lie below the inward face. -/
theorem subset_fld [NeZero L] (h : FirstAt S R₁ σ σ₁ f k m a) (hw : R₁.r₀ ≤ S.w) (hr₀ : S.r₀ = R₁.r₀)
    (hZ : DiamLE Z R₁.r₀) (hr : ∀ p ∈ Z, R₁.rho p ≤ 4 * R₁.r) (h₁ : ¬ (S.IsOuter σ Z ↔ R₁.IsOuter σ₁ Z))
    (hn : R₁.IsOuter σ₁ Z → ∀ p ∈ Z, -(R₁.r : ℤ) ≤ 2 * R₁.nrm f p) : ∃ a', Z ⊆ S.fld σ a' := by
  have h₀ := S.scales
  have hs := h.small
  -- the levels
  have hlev : ∀ p ∈ Z, S.Occ σ p ∧ -30 ≤ S.lev σ p := fun p hp => by
    by_cases h₂ : S.IsOuter σ Z
    · exact h.lev_ge_of_outer hZ hr h₂ (fun h₃ => h₁ ⟨fun _ => h₃, fun _ => h₂⟩) hp
    · have h₃ : R₁.IsOuter σ₁ Z := by
        by_contra h₃
        exact h₁ ⟨fun h₄ => absurd h₄ h₂, fun h₄ => absurd h₄ h₃⟩
      obtain ⟨h₄, h₅⟩ := h.lev_ge_of_outer_first hr h₃ h₂ hp
      exact ⟨h₄, by linarith⟩
  -- the term does not cross the mark line
  have hcross : ¬ S.Crosses (f, k) Z := fun hc => by
    refine h₁ (h.outer_iff_of_crosses hw hZ hr (fun p hp => ?_) hc)
    by_cases h₂ : S.IsOuter σ Z
    · have h₃ : ∀ x ∈ Z, S.rho x ≤ 2 * S.r := fun x hx => by
        have h₄ := h.rho_eq (hr x hx)
        have h₅ := R₁.rho_eq f x
        have h₆ := hr x hx
        omega
      have h₄ := (elev_of_crosses (hr₀ ▸ hw) (hr₀ ▸ hZ) h₂ h₃ hc hp).2.2
      rw [h.elev_eq (hr p hp)] at h₄
      have h₅ : R₁.elev σ₁ (f, m) p = R₁.nrm f p - (R₁.r - R₁.dep (σ₁ (f, m))) := rfl
      have h₆ := dep_add_le (σ₁ (f, m))
      have h₇ := R₁.scales
      omega
    · exact hn (by
        by_contra h₃
        exact h₁ ⟨fun h₄ => absurd h₄ h₂, fun h₄ => absurd h₄ h₃⟩) p hp
  have hpos : ∀ p ∈ Z, 0 < S.nrm f p := fun p hp => by
    have h₂ := (h.coords (hr p hp)).1
    have h₃ := R₁.rho_eq f p
    have h₄ := hr p hp
    omega
  by_cases h₂ : ∃ p ∈ Z, R₁.tan f p < 0
  · obtain ⟨p, hp, h₂⟩ := h₂
    refine ⟨S.arcOf f k, fun q hq => ?_⟩
    have h₃ : R₁.tan f q < 0 := by
      by_contra h₃
      refine hcross ⟨⟨p, hp, hpos p hp, ?_⟩, q, hq, hpos q hq, ?_⟩
      · have := (h.coords (hr p hp)).2; dsimp only; omega
      · have := (h.coords (hr q hq)).2; dsimp only; omega
    exact mem_fld.mpr ⟨(hlev q hq).1, (hlev q hq).2, h.le_rho (hr q hq),
      by rw [h.sec_eq (hr q hq), if_pos h₃]⟩
  · refine ⟨S.arcOf f (k + 1), fun q hq => ?_⟩
    have h₃ : ¬ R₁.tan f q < 0 := fun h₃ => h₂ ⟨q, hq, h₃⟩
    exact mem_fld.mpr ⟨(hlev q hq).1, (hlev q hq).2, h.le_rho (hr q hq),
      by rw [h.sec_eq (hr q hq), if_neg h₃]⟩

end FirstAt

end RingData

/-! ### Absorption into the separate fields -/

namespace DiskData
variable {L ρ₀ q : ℕ} [NeZero L] {G : Scales L ρ₀} {b cap cap' : ℝ}

/-- The norms of the terms in the disk. -/
theorem sum_norm_term_le_card (S : DiskData G) (H : Interaction L q ρ₀ b) {E : Finset (Finset (Site L))}
    (hE : ∀ Z ∈ E, Z.Nonempty ∧ Z ⊆ S.disk) : ∑ Z ∈ E, ‖H.term Z‖ ≤ #S.disk * b := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
    (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id) (X := S.disk) (b := b)
      (fun Z _ => norm_nonneg _) fun x _ => H.strength x)
  obtain ⟨⟨p, hp⟩, h⟩ := hE Z hZ
  exact (mem_filter_univ Z).mpr ⟨p, mem_inter.mpr ⟨hp, h hp⟩⟩

/-- **Absorption.** Let `K` be a sum of terms of the disk minus fields. Suppose that every term which
belongs to only one of `K` and the opened Hamiltonian of `S`, and every field, lies in the support of one
separate field of `S`. Then `K` is the opened Hamiltonian of `S` with suitable separate fields. -/
theorem exists_openedHam_eq (S : DiskData G) (H : Interaction L q ρ₀ b) (σ : S.Choice)
    {𝒵 : Finset (Finset (Site L))} (h𝒵 : ∀ Z ∈ 𝒵, Z.Nonempty ∧ Z ⊆ S.disk)
    (h₁ : ∀ Z ∈ 𝒵, H.term Z ≠ 0 → ¬ S.IsOuter σ Z → ∃ a, Z ⊆ S.fld σ a)
    (h₂ : ∀ Z, Z ⊆ S.disk → H.term Z ≠ 0 → S.IsOuter σ Z → Z ∉ 𝒵 → ∃ a, Z ⊆ S.fld σ a)
    {ι : Type*} (I : Finset ι) (F : ι → Op (Site L) q)
    (hF : ∀ i ∈ I, (F i).IsHermitian ∧ (∃ a, SupportedOn (S.fld σ a) (F i)) ∧ ‖F i‖ ≤ cap)
    {F' : S.Arc → Op (Site L) q} (hF' : S.AdmFields cap' σ F') :
    ∃ P, S.AdmFields (#S.disk * b + #I * cap + cap') σ P ∧
      ∑ Z ∈ 𝒵, H.term Z - ∑ i ∈ I, F i - ∑ a, F' a = S.openedHam H σ P := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = ({Z | Z ⊆ S.disk ∧ S.IsOuter σ Z} : Finset (Finset (Site L))) := ⟨_, rfl⟩
  have mem_A : ∀ {Z}, Z ∈ A ↔ Z ⊆ S.disk ∧ S.IsOuter σ Z := fun {Z} => by rw [hA, mem_filter_univ]
  -- the arcs of the terms and of the fields
  have hα : ∀ Z, ∃ a, Z ∈ A \ 𝒵 ∪ 𝒵 \ A → SupportedOn (S.fld σ a) (H.term Z) := fun Z => by
    by_cases h₀ : H.term Z = 0
    · exact ⟨.inr 0, fun _ => h₀ ▸ supportedOn_zero _⟩
    by_cases hZ : Z ∈ A \ 𝒵 ∪ 𝒵 \ A
    · rcases mem_union.mp hZ with hZ | hZ
      · obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hZ
        obtain ⟨h₅, h₆⟩ := mem_A.mp h₃
        obtain ⟨a, ha⟩ := h₂ Z h₅ h₀ h₆ h₄
        exact ⟨a, fun _ => (H.support Z).mono ha⟩
      · obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hZ
        obtain ⟨a, ha⟩ := h₁ Z h₃ h₀ fun h => h₄ (mem_A.mpr ⟨(h𝒵 Z h₃).2, h⟩)
        exact ⟨a, fun _ => (H.support Z).mono ha⟩
    · exact ⟨.inr 0, fun h => absurd h hZ⟩
  choose α hα using hα
  have hβ : ∀ i, ∃ a, i ∈ I → SupportedOn (S.fld σ a) (F i) := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨a, ha⟩ := (hF i hi).2.1
      exact ⟨a, fun _ => ha⟩
    · exact ⟨.inr 0, fun h => absurd h hi⟩
  choose β hβ using hβ
  refine ⟨fun a => ∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z - ∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z +
    ∑ i ∈ I with β i = a, F i + F' a, fun a => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (((EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).sub
      (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z)).add
      (EvoAux.isHermitian_sum fun i hi => (hF i (mem_filter.mp hi).1).1)).add (hF' a).1
  · refine (((SupportedOn.sum fun Z hZ => ?_).sub (SupportedOn.sum fun Z hZ => ?_)).add
      (SupportedOn.sum fun i hi => ?_)).add (hF' a).2.1
    · obtain ⟨h₃, rfl⟩ := mem_filter.mp hZ
      exact hα Z (mem_union_left _ h₃)
    · obtain ⟨h₃, rfl⟩ := mem_filter.mp hZ
      exact hα Z (mem_union_right _ h₃)
    · obtain ⟨h₃, rfl⟩ := mem_filter.mp hi
      exact hβ i h₃
  · have e₁ : ‖∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z‖ ≤ ∑ Z ∈ A \ 𝒵, ‖H.term Z‖ :=
      (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)
    have e₂ : ‖∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z‖ ≤ ∑ Z ∈ 𝒵 \ A, ‖H.term Z‖ :=
      (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)
    have e₃ : ‖∑ i ∈ I with β i = a, F i‖ ≤ #I * cap := by
      refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => norm_nonneg _).trans ((sum_le_card_nsmul I _ cap fun i hi => (hF i hi).2.2).trans_eq ?_))
      rw [nsmul_eq_mul]
    have e₄ : ∑ Z ∈ A \ 𝒵, ‖H.term Z‖ + ∑ Z ∈ 𝒵 \ A, ‖H.term Z‖ ≤ #S.disk * b := by
      rw [← sum_union (disjoint_sdiff_sdiff)]
      refine S.sum_norm_term_le_card H fun Z hZ => ?_
      rcases mem_union.mp hZ with hZ | hZ
      · obtain ⟨h₅, h₆⟩ := mem_A.mp (mem_sdiff.mp hZ).1
        obtain ⟨p, hp, -⟩ := h₆.2
        exact ⟨⟨p, hp⟩, h₅⟩
      · exact h𝒵 Z (mem_sdiff.mp hZ).1
    have e₅ := norm_add_le (∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z - ∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z +
      ∑ i ∈ I with β i = a, F i) (F' a)
    have e₆ := norm_add_le (∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z - ∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z)
      (∑ i ∈ I with β i = a, F i)
    have e₇ := norm_sub_le (∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z) (∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z)
    have e₈ := (hF' a).2.2
    linarith
  · have e₁ : ∑ a, (∑ Z ∈ A \ 𝒵 with α Z = a, H.term Z - ∑ Z ∈ 𝒵 \ A with α Z = a, H.term Z +
        ∑ i ∈ I with β i = a, F i + F' a) = ∑ Z ∈ A \ 𝒵, H.term Z - ∑ Z ∈ 𝒵 \ A, H.term Z +
          ∑ i ∈ I, F i + ∑ a, F' a := by
      rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_fiberwise, sum_fiberwise, sum_fiberwise]
    have e₂ := sum_sdiff_sub_sum_sdiff (s₁ := 𝒵) (s₂ := A) (f := H.term)
    rw [openedHam, e₁, e₂, ← hA]
    abel

end DiskData

namespace RingData
open RingGeometry
variable {L : ℕ}

/-- **A term near the square lies in one arc or crosses a mark line.** This is `sec_eq_or_crosses` for terms
that need not be outer terms. -/
theorem sec_eq_or_crosses_of_rho {R : RingData L} {Z : Finset (Site L)} (hZ : DiamLE Z R.r₀)
    (hl : ∀ p ∈ Z, R.r < R.rho p + 9 * R.u) (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) :
    (∀ p ∈ Z, ∀ q ∈ Z, R.sec p = R.sec q) ∨ ∃ μ, R.Crosses μ Z := by
  haveI := R.neZero
  have h₀ := R.scales
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.mp hcon
  refine h₁ fun p hp q hq => ?_
  have h₃ := hl p hp
  have h₄ := R.nrm_face p
  have h₅ := (supDist_le_dist p q).trans (hZ p hp q hq)
  have h₆ := hr p hp
  have h₇ := hr q hq
  rw [R.supDist_eq_face (R.face p) (by omega)] at h₅
  rw [RingData.sec_eq (p := p) (f := R.face p) (by omega),
    RingData.sec_eq (p := q) (f := R.face p) (by omega)]
  congr 1
  refine congrArg card (filter_congr fun i _ => ?_)
  by_contra h₈
  refine h₂ ⟨(R.face p, i), ?_⟩
  rcases not_iff.mp h₈ with h₉
  by_cases h₁₀ : R.pos (R.face p) i ≤ R.tan (R.face p) q
  · exact ⟨⟨p, hp, by dsimp only; omega, not_le.mp (h₉.mpr h₁₀)⟩, q, hq, by dsimp only; omega, h₁₀⟩
  · exact ⟨⟨q, hq, by dsimp only; omega, not_le.mp h₁₀⟩, p, hp, by dsimp only; omega,
      not_not.mp fun h₁₁ => h₁₀ (h₉.mp h₁₁)⟩

/-- A term near the square that crosses the line of a mark lies on the face of the mark, within `r₀` of the
line. This is a part of `elev_of_crosses` for terms that need not be outer terms. -/
theorem face_of_crosses {R : RingData L} {Z : Finset (Site L)} {μ : R.Mark} {x : Site L} (hZ : DiamLE Z R.r₀)
    (hl : ∀ p ∈ Z, R.r < R.rho p + 9 * R.u) (hr : ∀ x ∈ Z, R.rho x ≤ 2 * R.r) (hμ : R.Crosses μ Z)
    (hx : x ∈ Z) : R.nrm μ.1 x = R.rho x ∧ R.off μ x ≤ R.r₀ := by
  haveI := R.neZero
  have h₀ := R.scales
  have hpos := R.pos_le μ.1 μ.2
  obtain ⟨⟨p, hp, hp₁, hp₂⟩, q, hq, hq₁, hq₂⟩ := hμ
  have h₁ := (supDist_le_dist x p).trans (hZ x hx p hp)
  have h₂ := (supDist_le_dist x q).trans (hZ x hx q hq)
  have h₃ := hr x hx
  rw [R.supDist_eq_face μ.1 (by have := hr p hp; omega)] at h₁
  rw [R.supDist_eq_face μ.1 (by have := hr q hq; omega)] at h₂
  have h₄ : (R.tan μ.1 x - R.pos μ.1 μ.2).natAbs ≤ R.r₀ := by omega
  have h₅ := R.rho_eq μ.1 x
  have h₆ := hl x hx
  exact ⟨by omega, h₄⟩

/-- The coordinates for the first ring in terms of those for the outer ring. -/
theorem FirstAt.coords_of_near {S R₁ : RingData L} {σ : S.Choice} {σ₁ : R₁.Choice} {f : Fin 4} {k : Fin S.K}
    {m : Fin R₁.K} {a : ℕ} {p : Site L} (h : FirstAt S R₁ σ σ₁ f k m a) (h₁ : (S.nrm f p - S.r).natAbs ≤ S.u)
    (h₂ : S.off (f, k) p ≤ S.u) : R₁.nrm f p = S.nrm f p - ((S.r : ℤ) - a - R₁.r) ∧
      R₁.tan f p = S.tan f p - S.pos f k := by
  haveI := S.neZero
  have h₀ := S.scales
  have h₃ := h.small
  have h₄ : (S.tan f p - S.pos f k).natAbs ≤ S.u := h₂
  have e : R₁.site f (S.nrm f p - ((S.r : ℤ) - a - R₁.r)) (S.tan f p - S.pos f k) = p := by
    rw [h.site_eq, add_sub_cancel, add_sub_cancel, site_nrm_tan]
  constructor
  · conv_lhs => rw [← e]
    exact nrm_site f (by omega)
  · conv_lhs => rw [← e]
    exact tan_site f (by omega)

end RingData

namespace TwoRingAbsorb
open RingData RingGeometry TwoRings
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (T : TwoRings G)

/-! ### The chambers and the inward coordinate of the center line -/

section Levels
variable {j : T.centerLine.Choice} {p : Site L}

theorem tie_nonneg (p : Site L) : 0 ≤ T.tie p := by unfold tie; split_ifs <;> norm_num

theorem tie_le (p : Site L) : T.tie p ≤ 1 / 2 := by unfold tie; split_ifs <;> norm_num

theorem u₁_pos : (0 : ℝ) < T.u₁ := by
  have h₀ := T.lengths
  exact_mod_cast (by omega : 0 < T.u₁)

theorem pos₁_cast (i : Fin T.K₁) : (T.pos₁ i : ℝ) = ((i : ℝ) - T.k₁) * T.u₁ := by simp [pos₁]

/-- The number of the chamber is small if `v` is small. -/
theorem ch_le {c : ℕ} (h : T.centerLine.v j p < ((c : ℝ) - T.k₁) * T.u₁) : T.ch j p ≤ c := by
  have h₁ : ∀ i ∈ ({i : Fin T.K₁ | (T.pos₁ i : ℝ) + T.tie p ≤ T.centerLine.v j p} : Finset (Fin T.K₁)),
      (i : ℕ) ∈ range c := fun i hi => by
    have h₂ := (mem_filter_univ i).mp hi
    have h₃ := tie_nonneg T p
    rw [pos₁_cast T] at h₂
    have h₄ : ((i : ℝ) - T.k₁) * T.u₁ < ((c : ℝ) - T.k₁) * T.u₁ := by linarith
    have h₅ := lt_of_mul_lt_mul_right h₄ (u₁_pos T).le
    exact mem_range.mpr (by exact_mod_cast (by linarith : (i : ℝ) < c))
  exact (card_le_card_of_injOn _ h₁ fun _ _ _ _ h => Fin.ext h).trans_eq (card_range c)

/-- The number of the chamber is large if `v` is large. -/
theorem le_ch {c : ℕ} (hc : c ≤ T.K₁) (h : ((c : ℝ) - 1 - T.k₁) * T.u₁ + 1 / 2 ≤ T.centerLine.v j p) :
    c ≤ T.ch j p := by
  rw [← card_range c]
  refine (card_le_card fun n hn => ?_).trans (card_image_le (f := fun i : Fin T.K₁ => (i : ℕ)))
  have h₁ := mem_range.mp hn
  refine mem_image.mpr ⟨⟨n, by omega⟩, (mem_filter_univ _).mpr ?_, rfl⟩
  have h₂ := tie_le T p
  have h₃ : ((n : ℝ) - T.k₁) * T.u₁ ≤ ((c : ℝ) - 1 - T.k₁) * T.u₁ := by
    have h₄ : (n : ℝ) + 1 ≤ c := by exact_mod_cast h₁
    exact mul_le_mul_of_nonneg_right (by linarith) (u₁_pos T).le
  rw [pos₁_cast T]
  dsimp only
  linarith

theorem numCh_cast : (T.numCh : ℝ) = 2 * T.k₁ + 2 := by
  unfold numCh K₁
  push_cast
  ring

theorem lev_lt {x : ℝ} (h : (T.ch j p : ℝ) + 1 / 2 < (1 / 2 + x / 100) * (2 * T.k₁ + 2)) : T.lev j p < x := by
  have h₁ : (0 : ℝ) < T.numCh := by rw [numCh_cast T]; positivity
  have h₂ : ((T.ch j p : ℝ) + 1 / 2) / T.numCh < 1 / 2 + x / 100 := by
    rw [div_lt_iff₀ h₁, numCh_cast T]
    exact h
  rw [TwoRings.lev]
  linarith

theorem lt_lev {x : ℝ} (h : (1 / 2 + x / 100) * (2 * T.k₁ + 2) < (T.ch j p : ℝ) + 1 / 2) : x < T.lev j p := by
  have h₁ : (0 : ℝ) < T.numCh := by rw [numCh_cast T]; positivity
  have h₂ : 1 / 2 + x / 100 < ((T.ch j p : ℝ) + 1 / 2) / T.numCh := by
    rw [lt_div_iff₀ h₁, numCh_cast T]
    exact h
  rw [TwoRings.lev]
  linarith

/-- The levels below `-1` lie outside of the center line. -/
theorem v_lt_of_lev_lt (h : T.lev j p < -1) : T.centerLine.v j p < 1 / 2 := by
  by_contra h₁
  have h₂ : T.k₁ + 1 ≤ T.ch j p := le_ch T (by unfold K₁; omega) (by
    push_cast
    rw [add_sub_cancel_right, sub_self, zero_mul, zero_add]
    exact not_lt.mp h₁)
  have h₃ : (T.k₁ : ℝ) + 1 ≤ T.ch j p := by exact_mod_cast h₂
  exact absurd h (not_lt.mpr (lt_lev T (by linarith)).le)

/-- The levels above `-1` lie at most a small part of the first radius outside of the center line. -/
theorem v_ge_of_lev_ge (h : -1 ≤ T.lev j p) : -(3 / 100 * (T.r₁ : ℝ)) ≤ T.centerLine.v j p := by
  by_contra h₁
  have hk := T.le_k₁
  have hu := u₁_pos T
  have hr : (T.r₁ : ℝ) = (T.k₁ + 20) * T.u₁ := by unfold r₁; push_cast; ring
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℕ, 40 * n ≤ T.k₁ ∧ T.k₁ < 40 * n + 40 := ⟨T.k₁ / 40, by omega, by omega⟩
  have e₁ : 40 * (n : ℝ) ≤ T.k₁ := by exact_mod_cast hn₁
  have e₂ : (T.k₁ : ℝ) < 40 * n + 40 := by exact_mod_cast hn₂
  have e₃ : (1000 : ℝ) ≤ T.k₁ := by exact_mod_cast hk
  have e₄ : ((T.k₁ - n : ℕ) : ℝ) = T.k₁ - n := Nat.cast_sub (by omega)
  have h₂ : T.ch j p ≤ T.k₁ - n := ch_le T (by
    rw [e₄]
    have h₃ : (n : ℝ) * T.u₁ ≤ 3 / 100 * T.r₁ := by
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hu.le
    linarith [not_le.mp h₁])
  have h₃ : (T.ch j p : ℝ) ≤ T.k₁ - n := by rw [← e₄]; exact_mod_cast h₂
  exact absurd h (not_le.mpr (lev_lt T (by linarith)))

/-- The levels above `-10` lie at most a quarter of the first radius outside of the center line. -/
theorem v_ge_of_lev_ge_ten (h : -10 ≤ T.lev j p) : -(1 / 4 * (T.r₁ : ℝ)) ≤ T.centerLine.v j p := by
  by_contra h₁
  have hk := T.le_k₁
  have hu := u₁_pos T
  have hr : (T.r₁ : ℝ) = (T.k₁ + 20) * T.u₁ := by unfold r₁; push_cast; ring
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℕ, 40 * n ≤ 9 * T.k₁ ∧ 9 * T.k₁ < 40 * n + 40 :=
    ⟨9 * T.k₁ / 40, by omega, by omega⟩
  have e₁ : 40 * (n : ℝ) ≤ 9 * T.k₁ := by exact_mod_cast hn₁
  have e₂ : 9 * (T.k₁ : ℝ) < 40 * n + 40 := by exact_mod_cast hn₂
  have e₃ : (1000 : ℝ) ≤ T.k₁ := by exact_mod_cast hk
  have e₄ : ((T.k₁ - n : ℕ) : ℝ) = T.k₁ - n := Nat.cast_sub (by omega)
  have h₂ : T.ch j p ≤ T.k₁ - n := ch_le T (by
    rw [e₄]
    have h₃ : (n : ℝ) * T.u₁ ≤ 1 / 4 * T.r₁ := by
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hu.le
    linarith [not_le.mp h₁])
  have h₃ : (T.ch j p : ℝ) ≤ T.k₁ - n := by rw [← e₄]; exact_mod_cast h₂
  exact absurd h (not_le.mpr (lev_lt T (by linarith)))

/-- The levels up to `10` lie at most `r₁` inside of the center line. -/
theorem v_le_of_lev_le (h : T.lev j p ≤ 10) : T.centerLine.v j p ≤ T.r₁ := by
  by_contra h₁
  have hu := u₁_pos T
  have hr : (T.r₁ : ℝ) = (T.k₁ + 20) * T.u₁ := by unfold r₁; push_cast; ring
  have e₁ : (1 : ℝ) ≤ T.u₁ := by
    have h₀ := T.lengths
    exact_mod_cast (by omega : 1 ≤ T.u₁)
  have e₂ : (0 : ℝ) ≤ T.k₁ := Nat.cast_nonneg _
  have h₂ : T.K₁ ≤ T.ch j p := le_ch T le_rfl (by
    have h₃ : (T.K₁ : ℝ) - 1 - T.k₁ = T.k₁ := by unfold K₁; push_cast; ring
    rw [h₃]
    nlinarith [not_le.mp h₁])
  have h₃ : 2 * (T.k₁ : ℝ) + 1 ≤ T.ch j p := by
    unfold K₁ at h₂
    exact_mod_cast h₂
  exact absurd h (not_le.mpr (lt_lev T (by linarith)))

end Levels

/-! ### The virtual disk and the first squares -/

section Success
variable [NeZero L] {q : ℕ} {cap : ℝ} (τ : T.Success q cap) {p : Site L} {Z : Finset (Site L)}

/-- The depth of the outward face of a first square. -/
theorem depth_add_le (i : Fin T.Nt) : (T.Nt - 1 - i) * T.V + T.V ≤ T.Nt * T.V := by
  have h₁ : T.Nt - 1 - i + 1 ≤ T.Nt := by omega
  calc (T.Nt - 1 - i) * T.V + T.V = (T.Nt - 1 - i + 1) * T.V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

/-- **The first squares, as seen from the virtual disk.** -/
theorem firstAt (μ : T.S.Mark) : FirstAt T.S.toRingData (τ.hole μ) τ.choice (τ.opn μ) μ.1 μ.2 T.mid
    ((T.Nt - 1 - τ.idx μ) * T.V) where
  center := T.first_center μ (τ.idx μ)
  middle _ := T.pos₁_mid
  depth := T.dep_cand μ (τ.idx μ) (τ.opn μ (μ.1, T.mid))
  width := rfl
  height := T.hmax_eq
  small := by
    have h₀ := T.lengths
    have h₁ := depth_add_le T (τ.idx μ)
    change 100 * ((T.Nt - 1 - τ.idx μ) * T.V + T.r₁) ≤ T.S.u
    omega
  deep := by
    have h₀ := T.lengths
    have h₁ := depth_add_le T (τ.idx μ)
    change (T.Nt - 1 - τ.idx μ) * T.V + 5 * T.r₁ ≤ 4 * (T.S.N * T.S.g)
    omega

/-- The lengths as real numbers. -/
theorem lengths_real : (1 : ℝ) ≤ T.S.w ∧ (T.S.w : ℝ) ≤ T.h₁ ∧
    10000 * ((T.S.w : ℝ) + T.h₁ + T.S.r₀ + T.S.s) ≤ T.S.g ∧ (T.S.g : ℝ) ≤ T.N₁ * T.S.g ∧
    10 ^ 5 * ((T.N₁ : ℝ) * T.S.g) ≤ T.u₁ ∧ 1000 * (T.u₁ : ℝ) ≤ T.r₁ ∧ 10 ^ 5 * (T.r₁ : ℝ) ≤ T.V ∧
    10 * (T.V : ℝ) ≤ T.Nt * T.V ∧ 10 ^ 4 * ((T.Nt : ℝ) * T.V) ≤ T.S.u ∧ 1000 * (T.S.u : ℝ) ≤ T.S.r ∧
    (T.S.N : ℝ) * T.S.g + T.V = T.Nt * T.V + T.N₁ * T.S.g ∧ (0 : ℝ) ≤ T.S.r₀ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, h₇, h₈, h₉, h₁₀, -, h₁₁, -⟩ := T.lengths
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃, by exact_mod_cast h₄,
    by exact_mod_cast h₅, by exact_mod_cast h₆, by exact_mod_cast h₇, by exact_mod_cast h₈,
    by exact_mod_cast h₉, by exact_mod_cast h₁₀, by exact_mod_cast h₁₁, Nat.cast_nonneg _⟩

/-- The marks of the center line lie `r₁` below those of the virtual disk. -/
theorem supDist_mark_le (μ : T.S.Mark) : supDist (T.centerLine.mark μ) (T.S.mark μ) ≤ T.r₁ := by
  have h₀ := T.lengths
  have h₁ : T.S.nrm μ.1 (T.centerLine.mark μ) = (T.S.r - T.r₁ : ℕ) := nrm_mark (R := T.centerLine) μ
  have h₂ : T.S.tan μ.1 (T.centerLine.mark μ) = T.S.pos μ.1 μ.2 := tan_mark (R := T.centerLine) μ
  have h₃ := T.S.supDist_le_face μ.1 (T.centerLine.mark μ) (T.S.mark μ)
  rw [h₁, h₂, nrm_mark, tan_mark] at h₃
  omega

/-- **The two depth functions.** The virtual disk is at most a small part of `r₁` deeper than the center
line. -/
theorem h_le_centerLine (p : Site L) : T.S.h τ.choice p ≤ T.centerLine.h τ.idx p + 2 / 100 * T.r₁ := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂⟩ := lengths_real T
  haveI := T.centerLine.nonempty_mark
  rw [← sub_le_iff_le_add]
  refine le_min ?_ (le_ciInf fun μ => ?_)
  · have h₁ := T.S.h_le τ.choice p
    change _ ≤ (T.Nt : ℝ) * T.V
    linarith
  · have h₁ := h_le_mark (R := T.S.toRingData) (σ := τ.choice) (p := p) μ
    have h₂ : (T.S.dep (τ.choice μ) : ℝ) ≤ T.centerLine.dep (τ.idx μ) + T.N₁ * T.S.g := by
      have h₃ := T.dep_cand μ (τ.idx μ) (τ.opn μ (μ.1, T.mid))
      have h₄ := dep_add_le (R := T.first μ (τ.idx μ)) (τ.opn μ (μ.1, T.mid))
      have h₅ : (T.first μ (τ.idx μ)).dep (τ.opn μ (μ.1, T.mid)) ≤ T.N₁ * T.S.g :=
        (Nat.le_add_right _ _).trans h₄
      have h₆ : T.S.dep (τ.choice μ) ≤ T.centerLine.dep (τ.idx μ) + T.N₁ * T.S.g := by
        change T.S.dep (T.cand (τ.idx μ) (τ.opn μ (μ.1, T.mid))) ≤ (T.Nt - 1 - τ.idx μ) * T.V + T.N₁ * T.S.g
        omega
      exact_mod_cast h₆
    have h₃ : (supDist p (T.S.mark μ) : ℝ) ≤ supDist p (T.centerLine.mark μ) + T.r₁ := by
      have h₄ := SeparatedSigns.supDist_triangle p (T.centerLine.mark μ) (T.S.mark μ)
      have h₅ := supDist_mark_le T μ
      exact_mod_cast (by omega : supDist p (T.S.mark μ) ≤ supDist p (T.centerLine.mark μ) + T.r₁)
    have h₄ : max 0 ((supDist p (T.S.mark μ) : ℝ) - T.S.u / 8) ≤
        max 0 ((supDist p (T.centerLine.mark μ) : ℝ) - T.S.u / 8) + T.r₁ :=
      max_le (add_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
        (by linarith [le_max_right 0 ((supDist p (T.centerLine.mark μ) : ℝ) - T.S.u / 8)])
    change _ ≤ (T.centerLine.dep (τ.idx μ) : ℝ) +
      max 0 ((supDist p (T.centerLine.mark μ) : ℝ) - T.S.u / 8) / 100
    linarith

/-- **The two inward coordinates.** The ring of the virtual disk lies outside of the center line, by almost
`r₁`. -/
theorem v_centerLine_le (p : Site L) : T.centerLine.v τ.idx p + 98 / 100 * T.r₁ ≤ T.S.v τ.choice p := by
  have h₀ := T.lengths
  have h₁ := h_le_centerLine T τ p
  have h₂ : ((T.S.r - T.r₁ : ℕ) : ℝ) = T.S.r - T.r₁ := Nat.cast_sub (by omega)
  have h₃ : T.centerLine.v τ.idx p = ((T.S.r - T.r₁ : ℕ) : ℝ) - T.S.rho p - T.centerLine.h τ.idx p := rfl
  rw [h₃, h₂, RingData.v]
  linarith

/-- **The levels of the main ring that are not below `-10`** lie deep inside of the virtual ring. -/
theorem lev_ge_of_main (h : -(1 / 4 * (T.r₁ : ℝ)) ≤ T.centerLine.v τ.idx p) :
    T.S.Occ τ.choice p ∧ 0 ≤ T.S.lev τ.choice p := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂⟩ := lengths_real T
  have h₁ := v_centerLine_le T τ p
  have h₂ : (0 : ℝ) ≤ T.S.s := Nat.cast_nonneg _
  have h₃ : (T.S.w : ℝ) < T.S.v τ.choice p := by linarith
  have h₄ : T.S.Occ τ.choice p := occ_of_lt_abs_v (h₃.trans_le (le_abs_self _))
  refine ⟨h₄, ?_⟩
  rw [lev_of_occ h₄]
  exact div_nonneg (by linarith) (T.S.H_pos _ _).le

/-- **The separate fields of the main ring** act on the supports of the fields of the virtual disk. -/
theorem mainFld_subset (a : T.S.Arc) : T.mainFld τ.idx a ⊆ T.S.fld τ.choice a := fun p hp => by
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃, h₄⟩ := abs_le.mp h₂
    obtain ⟨h₅, h₆⟩ := lev_ge_of_main T τ (v_ge_of_lev_ge_ten T h₃)
    have h₇ := v_le_of_lev_le T h₄
    refine mem_fld.mpr ⟨h₅, by linarith, ?_, h₁⟩
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂⟩ := lengths_real T
    have h₀ := T.lengths
    have h₈ : T.centerLine.v τ.idx p = ((T.S.r - T.r₁ : ℕ) : ℝ) - T.S.rho p - T.centerLine.h τ.idx p := rfl
    have h₉ : T.centerLine.h τ.idx p ≤ T.Nt * T.V := T.centerLine.h_le τ.idx p
    rw [h₈, Nat.cast_sub (by omega)] at h₇
    have h₁₀ : (T.S.r : ℝ) ≤ T.S.rho p + 4 * (T.S.N * T.S.g) := by linarith
    exact_mod_cast h₁₀
  · exact band_union_room_subset_fld _ _ (mem_union_right _ hp)

end Success

end TwoRingAbsorb

namespace TwoRingAbsorb
open RingData RingGeometry TwoRings
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (T : TwoRings G)

/-! ### Terms that belong to only one of the two Hamiltonians -/

section Terms
variable [NeZero L] {q : ℕ} {cap : ℝ} (τ : T.Success q cap) {p : Site L} {Z : Finset (Site L)}

/-- An outer term of the virtual disk meets the levels of the main ring below `-1`. -/
theorem out_of_outer (h : T.S.IsOuter τ.choice Z) : T.Out τ.idx Z := by
  obtain ⟨p, hp, h₁⟩ := h.2
  refine ⟨p, hp, ?_⟩
  by_contra h₂
  have h₃ := v_ge_of_lev_ge T (not_lt.mp h₂)
  have h₄ : (0 : ℝ) ≤ T.r₁ := Nat.cast_nonneg _
  have h₅ := (lev_ge_of_main T τ (p := p) (by linarith)).2
  linarith

/-- The unsuccessful trials lie deep inside of the virtual ring: they do not meet its outer terms. -/
theorem disjoint_trialDisk_of_outer (hZ : DiamLE Z T.S.r₀) (h : T.S.IsOuter τ.choice Z) (μ : T.S.Mark)
    {i : Fin T.Nt} (hi : i < τ.idx μ) : Disjoint Z (T.trialDisk μ i) := by
  rw [disjoint_left]
  intro p hp hp'
  have h₀ := T.lengths
  have h₁ : supDist p (T.centerLine.ctr μ i) ≤ T.r₁ + T.D₂ := (mem_filter_univ p).mp hp'
  obtain ⟨q, hq, h₂⟩ := h.2
  have h₃ := SeparatedSigns.supDist_triangle q p (T.centerLine.ctr μ i)
  have h₄ := (supDist_le_dist q p).trans (hZ q hq p hp)
  have h₅ : T.S.rho (T.centerLine.ctr μ i) + (T.Nt - 1 - i) * T.V = T.S.r - T.r₁ :=
    rho_ctr (R := T.centerLine) μ i
  have h₆ := T.S.rho_le_add q (T.centerLine.ctr μ i)
  have h₇ : supDist (T.centerLine.ctr μ i) (T.centerLine.mark μ) = (T.Nt - 1 - i) * T.V :=
    supDist_ctr_mark (R := T.centerLine) μ i
  have h₈ := supDist_mark_le T μ
  have h₉ := SeparatedSigns.supDist_triangle q (T.centerLine.ctr μ i) (T.centerLine.mark μ)
  have h₁₀ := SeparatedSigns.supDist_triangle q (T.centerLine.mark μ) (T.S.mark μ)
  have h₁₁ := depth_add_le T i
  have h₁₂ : T.S.h τ.choice q = T.S.dep (τ.choice μ) := h_eq_dep (by omega)
  have h₁₃ : T.S.dep (τ.choice μ) = (T.Nt - 1 - τ.idx μ) * T.V + (τ.hole μ).dep (τ.opn μ (μ.1, T.mid)) :=
    T.dep_cand μ (τ.idx μ) (τ.opn μ (μ.1, T.mid))
  have h₁₄ : (τ.hole μ).dep (τ.opn μ (μ.1, T.mid)) + T.S.g ≤ T.N₁ * T.S.g :=
    dep_add_le (R := τ.hole μ) (τ.opn μ (μ.1, T.mid))
  have h₁₅ : (T.Nt - 1 - τ.idx μ) * T.V + T.V ≤ (T.Nt - 1 - i) * T.V := by
    have h₁₆ : T.Nt - 1 - τ.idx μ + 1 ≤ T.Nt - 1 - i := by
      have h₁₇ : (i : ℕ) < τ.idx μ := hi
      have h₁₈ := (τ.idx μ).isLt
      change ((τ.idx μ : Fin T.Nt) : ℕ) < T.Nt at h₁₈
      omega
    calc (T.Nt - 1 - τ.idx μ) * T.V + T.V = (T.Nt - 1 - τ.idx μ + 1) * T.V := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₁₆
  have h₁₆ : 0 ≤ T.S.v τ.choice q := by
    have h₁₇ : (T.S.rho q : ℝ) + T.S.dep (τ.choice μ) ≤ T.S.r := by
      exact_mod_cast (by omega : T.S.rho q + T.S.dep (τ.choice μ) ≤ T.S.r)
    rw [RingData.v, h₁₂]
    linarith
  rw [v_eq_lev_mul (h.1 q hq)] at h₁₆
  have := (mul_nonneg_iff_of_pos_right (T.S.H_pos τ.choice q)).mp h₁₆
  linarith

/-- A term far from a first square is an outer term of its ring. -/
theorem outer_of_far (hZ : DiamLE Z T.S.r₀) (μ : T.S.Mark) (h : ∃ p ∈ Z, 4 * T.r₁ < (τ.hole μ).rho p) :
    (∀ p ∈ Z, 3 * T.r₁ < (τ.hole μ).rho p) ∧ (τ.hole μ).IsOuter (τ.opn μ) Z := by
  obtain ⟨p, hp, h⟩ := h
  have h₀ := T.lengths
  have h₁ : ∀ q ∈ Z, 3 * T.r₁ < (τ.hole μ).rho q := fun q hq => by
    have h₂ := (supDist_le_dist p q).trans (hZ p hp q hq)
    have h₃ := (τ.hole μ).rho_le_add p q
    omega
  have h₂ : ∀ q ∈ Z, (τ.hole μ).Occ (τ.opn μ) q ∧ (τ.hole μ).lev (τ.opn μ) q ≤ -40 := fun q hq =>
    lev_le_of_exterior (by
      have h₃ := h₁ q hq
      change 5 * T.r₁ ≤ _
      omega)
  exact ⟨h₁, fun q hq => (h₂ q hq).1, p, hp, by linarith [(h₂ p hp).2]⟩

/-- **The outer terms of the virtual disk that are not in the outside part after the trials** lie in the
support of one field. -/
theorem outer_subset_fld (hZ : DiamLE Z T.S.r₀) (hd : Z ⊆ T.S.disk) (h : T.S.IsOuter τ.choice Z)
    (hn : ¬ (T.Kept τ Z ∧ T.Out τ.idx Z)) : ∃ a, Z ⊆ T.S.fld τ.choice a := by
  obtain ⟨μ, h₁⟩ : ∃ μ, ¬ (τ.hole μ).IsOuter (τ.opn μ) Z := by
    by_contra h₁
    exact hn ⟨⟨hd, fun μ => by_contra fun h₂ => h₁ ⟨μ, h₂⟩,
      fun μ i hi => disjoint_trialDisk_of_outer T τ hZ h μ hi⟩, out_of_outer T τ h⟩
  by_cases h₂ : ∀ p ∈ Z, (τ.hole μ).rho p ≤ 4 * (τ.hole μ).r
  · exact (firstAt T τ μ).subset_fld T.S.range_le rfl hZ h₂ (fun h₃ => h₁ (h₃.mp h)) fun h₃ => absurd h₃ h₁
  · refine absurd (outer_of_far T τ hZ μ ?_).2 h₁
    by_contra h₃
    exact h₂ fun p hp => not_lt.mp fun h₄ => h₃ ⟨p, hp, h₄⟩

/-- The depth function of the center line near a mark. -/
theorem centerLine_h_eq (μ : T.S.Mark) (h : 10 * supDist p (T.S.mark μ) ≤ T.S.u) :
    T.centerLine.h τ.idx p = ((T.Nt - 1 - τ.idx μ) * T.V : ℕ) := by
  have h₀ := T.lengths
  have h₁ := SeparatedSigns.supDist_triangle p (T.S.mark μ) (T.centerLine.mark μ)
  have h₂ := supDist_mark_le T μ
  rw [SeparatedSigns.supDist_comm] at h₂
  exact h_eq_dep (R := T.centerLine) (μ := μ) (by change 8 * _ ≤ T.S.u; omega)

/-- Near a mark, the sites outside of the center line lie above the center of the first square. -/
theorem le_rho_of_v_lt (μ : T.S.Mark) (h : 10 * supDist p (T.S.mark μ) ≤ T.S.u)
    (hv : T.centerLine.v τ.idx p < 1 / 2) : T.S.r ≤ T.S.rho p + (T.Nt - 1 - τ.idx μ) * T.V + T.r₁ := by
  have h₀ := T.lengths
  by_contra h₁
  have h₂ : T.centerLine.v τ.idx p = ((T.S.r - T.r₁ : ℕ) : ℝ) - T.S.rho p - T.centerLine.h τ.idx p := rfl
  rw [h₂, centerLine_h_eq T τ μ h, Nat.cast_sub (by omega)] at hv
  have h₃ : (T.S.rho p : ℝ) + ((T.Nt - 1 - τ.idx μ) * T.V : ℕ) + T.r₁ + 1 ≤ T.S.r := by
    exact_mod_cast (by omega : T.S.rho p + (T.Nt - 1 - τ.idx μ) * T.V + T.r₁ + 1 ≤ T.S.r)
  linarith

/-- The sites far from the first squares are not in the openings of the virtual disk. -/
theorem occ_of_far (h : ∀ μ, 3 * T.r₁ < (τ.hole μ).rho p) : T.S.Occ τ.choice p := by
  have h₀ := T.lengths
  by_contra ho
  obtain ⟨μ, hμ⟩ := not_occ_iff.mp ho
  have h₄ : supDist p (T.S.ctr μ (τ.choice μ)) ≤ T.S.w := (mem_filter_univ p).mp hμ
  have h₅ : T.S.ctr μ (τ.choice μ) = (τ.hole μ).ctr (μ.1, T.mid) (τ.opn μ (μ.1, T.mid)) :=
    (firstAt T τ μ).ctr_eq
  have h₆ := (τ.hole μ).rho_le_add p ((τ.hole μ).ctr (μ.1, T.mid) (τ.opn μ (μ.1, T.mid)))
  have h₇ : (τ.hole μ).rho ((τ.hole μ).ctr (μ.1, T.mid) (τ.opn μ (μ.1, T.mid))) +
    (τ.hole μ).dep (τ.opn μ (μ.1, T.mid)) = T.r₁ := rho_ctr (R := τ.hole μ) (μ.1, T.mid) _
  have h₈ := h μ
  rw [h₅] at h₄
  omega

/-- The sites outside of the center line lie in the region where the fields can act. -/
theorem le_rho_of_v_lt_half (hv : T.centerLine.v τ.idx p < 1 / 2) :
    T.S.r ≤ T.S.rho p + T.Nt * T.V + T.r₁ := by
  have h₀ := T.lengths
  have h₄ : T.centerLine.v τ.idx p = ((T.S.r - T.r₁ : ℕ) : ℝ) - T.S.rho p - T.centerLine.h τ.idx p := rfl
  have h₅ : T.centerLine.h τ.idx p ≤ T.Nt * T.V := T.centerLine.h_le τ.idx p
  by_contra h₆
  rw [h₄, Nat.cast_sub (by omega)] at hv
  have h₇ : (T.S.rho p : ℝ) + T.Nt * T.V + T.r₁ + 1 ≤ T.S.r := by
    exact_mod_cast (by omega : T.S.rho p + T.Nt * T.V + T.r₁ + 1 ≤ T.S.r)
  linarith

/-- Near a first square, the sites outside of the center line lie above the center of the square. -/
theorem nrm_nonneg_of_v_lt (μ : T.S.Mark) (hp : (τ.hole μ).rho p ≤ 4 * (τ.hole μ).r)
    (hv : T.centerLine.v τ.idx p < 1 / 2) : 0 ≤ (τ.hole μ).nrm μ.1 p := by
  have h₀ := T.lengths
  have hF := firstAt T τ μ
  have h₄ : supDist p (T.S.mark μ) ≤ (T.Nt - 1 - τ.idx μ) * T.V + 5 * T.r₁ := hF.mark_dist hp
  have h₅ := depth_add_le T (τ.idx μ)
  have h₆ := le_rho_of_v_lt T τ μ (by omega) hv
  have h₇ : (T.S.rho p : ℤ) = (T.S.r : ℤ) - ((T.Nt - 1 - τ.idx μ) * T.V : ℕ) - T.r₁ + (τ.hole μ).nrm μ.1 p :=
    hF.rho_eq hp
  omega

/-- **A site at the line of a mark, outside of the center line and far from the first square, lies high
above the opening.** -/
theorem lev_le_of_far (μ : T.S.Mark) (hv : T.centerLine.v τ.idx p < 1 / 2) (h : 3 * T.r₁ < (τ.hole μ).rho p)
    (h₁ : T.S.r ≤ T.S.rho p + 2 * (T.S.N * T.S.g)) (h₂ : T.S.rho p ≤ T.S.r + 30 * T.S.hmax)
    (hoff : T.S.off μ p ≤ T.S.r₀) (hnrm : T.S.nrm μ.1 p = T.S.rho p) : T.S.lev τ.choice p ≤ -100 := by
  have h₀ := T.lengths
  have hh := T.hmax_eq
  have hw := T.S.range_le
  have hoff' : (T.S.tan μ.1 p - T.S.pos μ.1 μ.2).natAbs ≤ T.S.r₀ := hoff
  have hmark : supDist p (T.S.mark μ) ≤ 2 * (T.S.N * T.S.g) := by
    have h₁₀ := T.S.supDist_le_face μ.1 p (T.S.mark μ)
    rw [nrm_mark, tan_mark] at h₁₀
    omega
  have h₁₀ := le_rho_of_v_lt T τ μ (by omega) hv
  obtain ⟨h₁₁, h₁₂⟩ := (firstAt T τ μ).coords_of_near (p := p) (by omega) (by change T.S.off μ p ≤ _; omega)
  change _ = T.S.nrm μ.1 p - ((T.S.r : ℤ) - ((T.Nt - 1 - τ.idx μ) * T.V : ℕ) - T.r₁) at h₁₁
  have h₁₄ := (τ.hole μ).rho_eq μ.1 p
  have h₁₅ : T.S.dep (τ.choice μ) = (T.Nt - 1 - τ.idx μ) * T.V + (τ.hole μ).dep (τ.opn μ (μ.1, T.mid)) :=
    T.dep_cand μ (τ.idx μ) (τ.opn μ (μ.1, T.mid))
  have h₁₆ : T.S.elev τ.choice μ p = T.S.nrm μ.1 p - (T.S.r - T.S.dep (τ.choice μ)) := rfl
  exact (lev_le_of_elev (R := T.S.toRingData) (σ := τ.choice) (μ := μ) (x := p) (by omega) (by omega)).2

/-- Terms of the outside part that are far from all first squares. -/
theorem far_subset_fld (hZ : DiamLE Z T.S.r₀) (h₂ : T.Out τ.idx Z)
    (hn : ¬ T.S.IsOuter τ.choice Z) (far : ∀ μ, ∀ p ∈ Z, 3 * T.r₁ < (τ.hole μ).rho p) :
    ∃ a, Z ⊆ T.S.fld τ.choice a := by
  have h₀ := T.lengths
  have hh := T.hmax_eq
  have hw := T.S.range_le
  obtain ⟨p₀, hp₀, hl⟩ := h₂
  have hv := v_lt_of_lev_lt T hl
  have occ : ∀ p ∈ Z, T.S.Occ τ.choice p := fun p hp => occ_of_far T τ fun μ => far μ p hp
  have lev : ∀ p ∈ Z, -1 ≤ T.S.lev τ.choice p := fun p hp => not_lt.mp fun h => hn ⟨occ, p, hp, h⟩
  have low₀ := le_rho_of_v_lt_half T τ hv
  have low : ∀ p ∈ Z, T.S.r ≤ T.S.rho p + 2 * (T.S.N * T.S.g) := fun p hp => by
    have h₄ := T.S.rho_le_add p₀ p
    have h₅ := (supDist_le_dist p₀ p).trans (hZ p₀ hp₀ p hp)
    omega
  have high : ∀ p ∈ Z, T.S.rho p ≤ T.S.r + 30 * T.S.hmax := fun p hp =>
    rho_le_of_le_lev (occ p hp) (by linarith [lev p hp])
  have low' : ∀ p ∈ Z, T.S.r < T.S.rho p + 9 * T.S.u := fun p hp => by have := low p hp; omega
  have high' : ∀ p ∈ Z, T.S.rho p ≤ 2 * T.S.r := fun p hp => by have := high p hp; omega
  rcases sec_eq_or_crosses_of_rho hZ low' high' with h₄ | ⟨μ, hμ⟩
  · exact ⟨T.S.sec p₀, fun p hp =>
      mem_fld.mpr ⟨occ p hp, by linarith [lev p hp], by have := low p hp; omega, h₄ p hp p₀ hp₀⟩⟩
  · -- a term across a mark line would lie above the opening
    exfalso
    obtain ⟨h₄, h₅⟩ := face_of_crosses hZ low' high' hμ hp₀
    have h₆ := lev_le_of_far T τ μ hv (far μ p₀ hp₀) (low p₀ hp₀) (high p₀ hp₀) h₅ h₄
    linarith [lev p₀ hp₀]

/-- **The terms of the outside part after the trials that are not outer terms of the virtual disk** lie in
the support of one field. -/
theorem kept_subset_fld (hZ : DiamLE Z T.S.r₀) (h₁ : T.Kept τ Z) (h₂ : T.Out τ.idx Z)
    (hn : ¬ T.S.IsOuter τ.choice Z) : ∃ a, Z ⊆ T.S.fld τ.choice a := by
  by_cases h₃ : ∃ μ, ∀ p ∈ Z, (τ.hole μ).rho p ≤ 4 * (τ.hole μ).r
  · -- the term is close to one of the first squares
    have h₀ := T.lengths
    have hw := T.S.range_le
    obtain ⟨μ, h₃⟩ := h₃
    obtain ⟨p₀, hp₀, hl⟩ := h₂
    refine (firstAt T τ μ).subset_fld T.S.range_le rfl hZ h₃ (fun h₄ => hn (h₄.mpr (h₁.2.1 μ)))
      fun _ p hp => ?_
    have h₄ := nrm_nonneg_of_v_lt T τ μ (h₃ p₀ hp₀) (v_lt_of_lev_lt T hl)
    have h₈ := (supDist_le_dist p p₀).trans (hZ p hp p₀ hp₀)
    have h₉ := h₃ p hp
    have h₁₀ := h₃ p₀ hp₀
    change _ ≤ 4 * T.r₁ at h₉ h₁₀
    rw [(τ.hole μ).supDist_eq_face μ.1 (by omega)] at h₈
    change -(T.r₁ : ℤ) ≤ _
    omega
  · -- the term is far from all first squares
    refine far_subset_fld T τ hZ h₂ hn fun μ => (outer_of_far T τ hZ μ ?_).1
    by_contra h₄
    exact h₃ ⟨μ, fun p hp => not_lt.mp fun h₅ => h₄ ⟨p, hp, h₅⟩⟩

end Terms

/-! ### The absorption -/

section Absorption
variable [NeZero L] {q : ℕ} {cap cap' b : ℝ}

/-- The number of fields of all first squares. -/
theorem card_fields_le (τ : T.Success q cap) (I : ∀ μ : T.S.Mark, Finset (τ.hole μ).Arc) :
    #(univ.sigma I) ≤ 48 * T.S.r ^ 2 := by
  have h₀ := T.lengths
  have h₁ : ∀ μ ∈ (univ : Finset T.S.Mark), #(I μ) ≤ 4 * T.S.r := fun μ _ => by
    refine (card_le_univ _).trans ?_
    have h₂ : Fintype.card (τ.hole μ).Arc = 4 * (T.K₁ - 1) + 4 := by
      change Fintype.card ((Fin 4 × Fin (T.K₁ - 1)) ⊕ Fin 4) = _
      simp
    have h₃ : T.k₁ ≤ T.k₁ * T.u₁ := Nat.le_mul_of_pos_right _ (by omega)
    rw [h₂]
    unfold K₁
    omega
  have h₂ : #(univ : Finset T.S.Mark) = 4 * T.S.K := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [card_sigma]
  refine (sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [h₂, smul_eq_mul]
  calc 4 * T.S.K * (4 * T.S.r) ≤ 4 * (3 * T.S.r) * (4 * T.S.r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (DiskOrder.K_le T.S))
    _ = 48 * T.S.r ^ 2 := by ring

end Absorption

end TwoRingAbsorb

namespace TwoRings
open RingData RingGeometry TwoRingAbsorb
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (T : TwoRings G)

section Absorption
variable [NeZero L] {q : ℕ} {cap cap' b : ℝ}

/-- **Absorption into the virtual disk (Section 15.4).** The outside part of the Hamiltonian after the
trials, with separate fields for the main ring, is the Hamiltonian of the opened virtual disk: the openings
are those in the middle of the outward faces of the first squares. All other terms, the fields of the first
squares and the fields of the main ring are contained in the separate fields of the virtual disk. -/
theorem exists_openedHam_eq (H : Interaction L q ρ₀ b) (τ : T.Success q cap) (F : T.MainFields τ.idx q cap') :
    ∃ P, T.S.AdmFields (100 * T.S.r ^ 2 * (b + cap + cap')) τ.choice P ∧
      T.outHam τ H - ∑ a, F.1 a = T.S.openedHam H τ.choice P := by
  classical
  have h₀ := T.lengths
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hcap : 0 ≤ cap := by
    obtain ⟨μ⟩ := T.S.nonempty_mark
    exact (norm_nonneg _).trans ((τ μ).2.2 (.inr 0)).2.2
  have hcap' : 0 ≤ cap' := (norm_nonneg _).trans (F.2 (.inr 0)).2.2
  have diam : ∀ Z, H.term Z ≠ 0 → DiamLE Z T.S.r₀ := fun Z hZ => by rw [T.S.range_eq]; exact H.range Z hZ
  obtain ⟨P, hP, h⟩ := T.S.exists_openedHam_eq H τ.choice (cap := cap) (cap' := cap')
    (𝒵 := {Z | T.Kept τ Z ∧ T.Out τ.idx Z})
    (fun Z hZ => by
      obtain ⟨h₁, h₂⟩ := (mem_filter_univ Z).mp hZ
      obtain ⟨p, hp, -⟩ := h₂
      exact ⟨⟨p, hp⟩, h₁.1⟩)
    (fun Z hZ h₁ h₂ => by
      obtain ⟨h₃, h₄⟩ := (mem_filter_univ Z).mp hZ
      exact kept_subset_fld T τ (diam Z h₁) h₃ h₄ h₂)
    (fun Z hd h₁ h₂ h₃ => outer_subset_fld T τ (diam Z h₁) hd h₂ fun h₄ => h₃ ((mem_filter_univ Z).mpr h₄))
    (univ.sigma fun μ => ({a | T.Out τ.idx ((τ.hole μ).fld (τ.opn μ) a)} : Finset (τ.hole μ).Arc))
    (fun x => τ.field x.1 x.2)
    (fun x _ => by
      obtain ⟨h₁, h₂, h₃⟩ := (τ x.1).2.2 x.2
      obtain ⟨a, ha⟩ := (firstAt T τ x.1).fld_subset x.2
      exact ⟨h₁, ⟨a, h₂.mono ha⟩, h₃⟩)
    (F' := F.1) (fun a => ⟨(F.2 a).1, (F.2 a).2.1.mono (mainFld_subset T τ a), (F.2 a).2.2⟩)
  refine ⟨P, fun a => ⟨(hP a).1, (hP a).2.1, (hP a).2.2.trans ?_⟩, ?_⟩
  · have h₁ : (#T.S.disk : ℝ) ≤ 100 * (T.S.r : ℝ) ^ 2 := by exact_mod_cast T.S.card_disk_le
    have h₂ : ((#(univ.sigma fun μ => ({a | T.Out τ.idx ((τ.hole μ).fld (τ.opn μ) a)} :
        Finset (τ.hole μ).Arc)) : ℕ) : ℝ) ≤ 48 * (T.S.r : ℝ) ^ 2 := by
      exact_mod_cast card_fields_le T τ _
    have h₃ : (1 : ℝ) ≤ (T.S.r : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow 2 T.S.r (by omega)
    have h₄ := mul_le_mul_of_nonneg_right h₁ hb
    have h₅ := mul_le_mul_of_nonneg_right h₂ hcap
    have h₆ := mul_le_mul_of_nonneg_right h₃ hcap'
    have h₇ : 0 ≤ (T.S.r : ℝ) ^ 2 * cap := by positivity
    have h₈ : 0 ≤ (T.S.r : ℝ) ^ 2 * cap' := by positivity
    linarith
  · rw [← h, outHam, sum_sigma]

end Absorption

end TwoRings

namespace TwoRings
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} (T : TwoRings G) [NeZero L] {q : ℕ} {cap cap' b : ℝ}

/-- **A comparison for all opened virtual disks gives a comparison for the outside part after the trials**,
with all separate fields of the main ring. Here `f` is the pressure, or any other function of the
Hamiltonian. This is the hypothesis of `sector_pressure_le`. -/
theorem comparison_of_openedHam (H : Interaction L q ρ₀ b) (τ : T.Success q cap) {cap'' η₀ : ℝ}
    (hcap : 100 * T.S.r ^ 2 * (b + cap + cap') ≤ cap'') (f : Op (Site L) q → ℝ) {B₁ B₂ : Op (Site L) q}
    (h : ∀ ξ : T.S.Repl q cap'', f (T.S.openedHam H ξ.1.1 ξ.1.2 + B₂) - η₀ ≤
      f (T.S.openedHam H ξ.1.1 ξ.1.2 + B₁)) (F : T.MainFields τ.idx q cap') :
    f (T.outHam τ H - ∑ a, F.1 a + B₂) - η₀ ≤ f (T.outHam τ H - ∑ a, F.1 a + B₁) := by
  obtain ⟨P, hP, e⟩ := T.exists_openedHam_eq H τ F
  rw [e]
  exact h ⟨(τ.choice, P), fun a => ⟨(hP a).1, (hP a).2.1, (hP a).2.2.trans hcap⟩⟩

end TwoRings

end GibbsDepth
