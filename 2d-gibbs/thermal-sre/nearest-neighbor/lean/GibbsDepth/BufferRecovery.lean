import GibbsDepth.BufferRecoveryAux
import GibbsDepth.OrdinaryReference

/-!
# Recovery and pressure across a wide buffer (Section 12.4)

This file proves **Lemma 19** (uniform recovery across a wide buffer) and **Corollary 2** (compatible pressure
across a wide buffer). The Hamiltonian `P : CoreHam` consists of ordinary terms of strength `b` and of large
terms of arbitrary range. A line, or a fixed collection of lines, runs through the buffer.

**The hypotheses.**
* `WideBuffer P G n h Λ tip region A Q`: the lines separate the end `A` from the other end `C = Qᶜ`, with
  margins on both sides. The buffer is `B = Q \ A`. The structure `AvailableCut` contains the properties of
  the lines from Section 12.1. The lines can end at large terms, for instance at the removed side of a chart,
  if the dividing lines there give enough walls, see `CoreHam.WalledRegion`. The structure `ProtectedEnd` is
  the margin at `A`.
* `ClosedLines P s n Λ Γ A C`: closed ordinary lines `Γ`, without ends. This version does not refer to cells.
  By `ClosedLines.exists_wideBuffer` it is a special case. `ClosedLines.strip` is the example of two vertical
  lines.

**The conclusion** of Lemma 19 is the structure `UniformRecovery K A Q ε`: a faithful density with the log
bound (276), whose isometry (204) is close in operator norm to an isometry that acts identically on `A`, and
Eq. (277) for the Gibbs state. The conclusion of Corollary 2 is `Reg.CompatiblePressure`.

**Main results.** The constant `C₀` in the condition `log s ≥ C₀ (1 + b)` depends only on the range `r₀`, on
the fixed numbers that describe the lines, and on the exponent.
* `exists_uniform_recovery`: Lemma 19 with the error `exp (-r s^{1/3})`, for every `r`.
* `exists_compatible_pressure`: Corollary 2 with the error `exp (-r s^{1/3})`.
* `exists_uniform_recovery_closed`, `exists_compatible_pressure_closed`: the versions for closed lines.
* `exists_uniform_recovery_poly`, `exists_compatible_pressure_poly`: the statements of the paper, with the
  scales of Eq. (244) and the errors `C_p m^{-p}` for every `p`.

**The proof** follows the paper. The terms that cross the lines are restored with exact Gibbs roots on both
sides, Eq. (278). The left unitary misses both ends, and the similarity by the right factor hardly moves the
evolution of the operators on `A`, by Lemma 17. Lemma 18 for the amplitude and for the row of its partial
matrix elements shows that the isometry nearly intertwines all unitaries on `A`. Corollary 2 is Lemma 19 for
the terms on `B ∪ C` with `B₀` protected, together with data processing. The sites outside of `B ∪ C` carry no
term. The isometry acts on them identically, so their position does not matter.

**The size of the errors.** The error of the log bound is `exp (-s)`. The error of the isometry comes from the
time `T` in Lemma 18, which is at most a multiple of `√s / (1 + b)` in Lemma 17. Here `T = (r + 4) s^{1/3}`.
-/

noncomputable section
open Matrix hiding row
open Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth
open Reg

/-! ### Lines in a Hamiltonian with large terms -/

namespace CoreHam

section Line
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} (P : CoreHam L q r₀ b I)

open Classical in
/-- The ordinary terms that cross the boundary of `Λ`. -/
def crossing (Λ : Finset (Site L)) : Finset (Finset (Site L)) :=
  {Z ∈ P.F | P.H.term Z ≠ 0 ∧ ¬ Z ⊆ Λ ∧ ¬ Z ⊆ Λᶜ}

/-- The sites of the terms that cross the boundary of `Λ`. -/
def line (Λ : Finset (Site L)) : Finset (Site L) := (P.crossing Λ).biUnion id

variable {P} {Λ Z : Finset (Site L)} {x : Site L}

theorem mem_crossing : Z ∈ P.crossing Λ ↔ Z ∈ P.F ∧ P.H.term Z ≠ 0 ∧ ¬ Z ⊆ Λ ∧ ¬ Z ⊆ Λᶜ := by
  rw [crossing, mem_filter]

theorem subset_line (h : Z ∈ P.crossing Λ) : Z ⊆ P.line Λ := subset_biUnion_of_mem id h

theorem nonempty_of_crossing (h : Z ∈ P.crossing Λ) : Z.Nonempty := by
  obtain ⟨x, hx, -⟩ := not_subset.mp (mem_crossing.mp h).2.2.1
  exact ⟨x, hx⟩

/-- **A region cut at sufficiently many walls.** The region `E` contains all sites within `h s` of the start
`S` or of a large term that can be reached from `S` through at most `k` walls. The number of the walls is a
level function, see `CoreHam.Walls`. The terms in each wall are ordinary with total strength `O((1 + b) s)`,
and there are at least `s³` walls. In Section 12.1 the walls are the dividing lines at the removed side, and
`k = ⌈s⁴⌉`. -/
def WalledRegion [Fintype I] (P : CoreHam L q r₀ b I) (s h : ℕ) (S E : Finset (Site L)) : Prop :=
  ∃ (τ : Site L → ℕ) (k : ℕ) (g : ℝ), P.Walls S E (h * s) τ k g ∧ g ≤ h * (1 + b) * s ∧ s ^ 3 ≤ k

/-- Without walls the region is the whole neighborhood. -/
theorem walledRegion_near [Fintype I] (P : CoreHam L q r₀ b I) (s h : ℕ) (S : Finset (Site L)) :
    P.WalledRegion s h S (P.near S (h * s)) := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  refine ⟨fun _ => 0, s ^ 3, 0, ⟨le_rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ =>
    Nat.zero_le _, fun j _ => ?_, fun _ hx _ => hx⟩, by positivity, le_rfl⟩
  rw [filter_false_of_mem, sum_empty]
  rintro Z - ⟨-, -, y, -, hy⟩
  exact absurd hy (by omega)

end Line

end CoreHam

/-- The margin on both sides of the lines, a fixed multiple of `s`. -/
def cutMargin {L r₀ : ℕ} (G : Scales L r₀) (h : ℕ) : ℕ := (3 * h + 388 * G.M + 10) * G.s

/-- **The available cuts of Section 12.1.** One side of a line, or of a fixed collection of lines, is the
region `Λ`, a union of cells of side `O(s)`. The numbers `n` and `h` are fixed.
* `core`: no large term crosses the lines.
* `few`: the lines have length `O(d)` in every set of diameter `d ≥ s`.
* `ordinary`: a term that crosses a line has distance at least `3 s` from all large terms, or it lies in the
  tip `tip j` of a line, a set of diameter `O(s)`.
* `balls`: the lines are close to large terms only in boundedly many balls of radius `O(s)`.
* `walls`, `near`: the evolution from the tip `tip j` is restricted to the region `region j`. It has height
  `O(s)` above the large terms, and it is cut at many walls.
* `apart`: different ends are far from each other.

For closed ordinary lines the index type `J` of the ends is empty. -/
structure AvailableCut {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
    (P : CoreHam L q r₀ b I) (G : Scales L r₀) (n h : ℕ) (Λ : Finset (Site L))
    (tip region : J → Finset (Site L)) : Prop where
  cells : ∀ x y, G.idx 0 x = G.idx 0 y → x ∈ Λ → y ∈ Λ
  core : ∀ i, P.core i ⊆ Λ ∨ P.core i ⊆ Λᶜ
  few : G.FewCells (P.line Λ) n
  ordinary : ∀ Z ∈ P.crossing Λ, (∃ j, Z ⊆ tip j) ∨ ∀ x ∈ Z, ∀ y ∈ P.cores, 3 * G.s < Site.dist x y
  balls : InBalls (P.line Λ ∩ thicken P.cores (cutMargin G h)) n (h * G.s)
  card : #{j | (region j).Nonempty} ≤ n
  small : ∀ j, DiamLE (tip j) (h * G.s)
  walls : ∀ j, P.WalledRegion G.s h (tip j) (region j)
  near : ∀ j, region j ⊆ P.near (tip j) (h * G.s)
  apart : EndsApart region (cutMargin G h)
  size : h * G.s ≤ L

/-- **A protected end** `A` for a cut.
* `far`: the lines are farther than the margin from `A`.
* `walls`: the evolution from `A` can be restricted to a region `E₀` that does not meet the regions of the
  anchors on the lines. If all large terms are far from the lines, one can take the `h s`-neighborhood of `A`
  and of the large terms, see `CoreHam.walledRegion_near`. Near the ends of the lines the region `E₀` is cut
  at walls between `A` and the end. -/
structure ProtectedEnd {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*}
    (P : CoreHam L q r₀ b I) (G : Scales L r₀) (h : ℕ) (Λ : Finset (Site L)) (region : J → Finset (Site L))
    (A : Finset (Site L)) : Prop where
  far : ∀ x ∈ P.line Λ, ∀ y ∈ A, cutMargin G h < Site.dist x y
  walls : ∃ E₀ : Finset (Site L), P.WalledRegion G.s h A E₀ ∧
    (∀ x ∈ P.line Λ, ∀ y ∈ E₀, G.s < Site.dist x y) ∧ ∀ j, Disjoint (region j) E₀

/-- **A wide buffer**, the hypothesis of Lemma 19. A line, or a fixed collection of lines, runs through the
buffer `B = Q \ A` and separates the end `A` from the other end `C`, the complement of `Q`. No large term
crosses the lines, and there are margins on both sides. See `AvailableCut` for the lines and `ProtectedEnd`
for the margin at `A`. At the end `C` it is sufficient that the regions of the anchors miss `C`. -/
structure WideBuffer {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
    (P : CoreHam L q r₀ b I) (G : Scales L r₀) (n h : ℕ) (Λ : Finset (Site L))
    (tip region : J → Finset (Site L)) (A Q : Finset (Site L)) : Prop where
  cut : AvailableCut P G n h Λ tip region
  left : ProtectedEnd P G h Λ region A
  subset_left : A ⊆ Λ
  subset_right : Λ ⊆ Q
  right : ∀ x ∈ P.line Λ, ∀ y ∈ Qᶜ, G.s < Site.dist x y
  right_region : ∀ j, Disjoint (region j) Qᶜ

/-- The margin at closed lines, in units of `s`. -/
def closedMargin : ℕ := 10 ^ 7

/-- **Closed ordinary lines through a buffer.** The set `Γ` stands for a line or for a fixed collection of
lines, and `Λ` is one side.
* `core`: no large term crosses the lines, and the large terms are otherwise arbitrary.
* `separates`: `Γ` separates `Λ` from its complement.
* `length`: the lines have length `O(d)` in every set of diameter `d ≥ s`.
* `left`, `right`, `margin`: the ends `A` and `C` lie on different sides, and the lines are farther than a
  fixed multiple of `s` from both ends and from all large terms. -/
structure ClosedLines {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] (P : CoreHam L q r₀ b I)
    (s n : ℕ) (Λ Γ A C : Finset (Site L)) : Prop where
  core : ∀ i, P.core i ⊆ Λ ∨ P.core i ⊆ Λᶜ
  separates : ∀ x ∈ Λ, ∀ y ∈ Λᶜ, ∃ z ∈ Γ, Site.dist x z ≤ Site.dist x y
  length : ∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d → InBalls (Γ ∩ W) (n * (1 + d / s)) s
  left : A ⊆ Λ
  right : C ⊆ Λᶜ
  margin : ∀ z ∈ Γ, ∀ y ∈ A ∪ C ∪ P.cores, closedMargin * s < Site.dist z y

/-! ### The conclusion of Lemma 19 -/

/-- **The conclusion of Lemma 19** for a Hamiltonian `K`, a protected end `A` and the memory `Q = A ∪ B`. The
other end is the complement `C` of `Q`, and the buffer is `B = Q \ A`.
* `reference`: a faithful density `τ` with the log bound (276). Its isometry (204) is close in operator norm
  to an isometry `V` that acts identically on `A`.
* `stationary`: Eq. (277) for the Gibbs state. The first summand is the stationary error `e_A`, for some
  isometry `V` that acts identically on `A`, see `hs_emission_sub_le`. The second one is the information
  between the paired ends `A` and `C` in the canonical vector, given the original registers in `B`. -/
structure UniformRecovery {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} (K : Op W q) (A Q : Finset W)
    (ε : ℝ) : Prop where
  reference : ∃ (τ : Op W q) (hτ : τ.PosDef), τ.trace = 1 ∧
    ‖hermFn hτ.1 Real.log + K + (Reg.pressure K : ℂ) • 1‖ ≤ ε ∧
    ∃ V : EmissionMap q Q (Q \ A), Vᴴ * V = 1 ∧
      ∀ w, ‖emission (splitAt (R := fun _ : W => Fin q) Q τ) w - idOn sdiff_subset V‖ ≤ ε
  stationary : ∃ V : EmissionMap q Q (Q \ A), Vᴴ * V = 1 ∧
    matHsNorm (memoryForm (splitAt (R := fun _ : W => Fin q) Q (rootOf (gibbsState K))) -
        idOn sdiff_subset V * rootOf (marg (R := fun _ : W => Fin q) Q (gibbsState K))) +
      cmi (ket (vecJoint (R := fun _ : W => Fin q) (rootOf (gibbsState K)))) (both A) (both Qᶜ)
        (orig (Q \ A)) ≤ ε

theorem UniformRecovery.mono {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {K : Op W q} {A Q : Finset W}
    {ε ε' : ℝ} (h : UniformRecovery K A Q ε) (hε : ε ≤ ε') : UniformRecovery K A Q ε' where
  reference := by
    obtain ⟨τ, hτ, h1, h2, V, hV, h3⟩ := h.reference
    exact ⟨τ, hτ, h1, h2.trans hε, V, hV, fun w => (h3 w).trans hε⟩
  stationary := by
    obtain ⟨V, hV, h1⟩ := h.stationary
    exact ⟨V, hV, h1.trans hε⟩

theorem CoreHam.supportedOn_total {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I]
    {P : CoreHam L q r₀ b I} {X : Finset (Site L)} (hX : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ X)
    (hX' : ∀ i, P.big i ≠ 0 → P.core i ⊆ X) : SupportedOn X P.total := by
  refine (SupportedOn.sum fun Z hZ => ?_).add (SupportedOn.sum fun i _ => ?_)
  · by_cases h : P.H.term Z = 0
    · rw [h]; exact supportedOn_zero X
    · exact (P.H.support Z).mono (hX Z hZ h)
  · by_cases h : P.big i = 0
    · rw [h]; exact supportedOn_zero X
    · exact (P.supp i).mono (hX' i h)

namespace BufferRecovery
open OrdinaryReference PolarLog LinkedOperations Schedule LineLists OrientedBase

/-! ### The anchors on the lines -/

section Anchors
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} {J : Type*} {P : CoreHam L q r₀ b I} {G : Scales L r₀}
  {Λ : Finset (Site L)} {tip region : J → Finset (Site L)}

/-! #### The list of the anchors -/

open Classical in
/-- The region of the restricted evolution at an anchor: a ball of radius `s / 100`, or the region of the
end. -/
def anchorRegion (G : Scales L r₀) (tip region : J → Finset (Site L)) (Z : Finset (Site L)) :
    Finset (Site L) :=
  if h : ∃ j, Z ⊆ tip j then region h.choose else G.region 0 Z

open Classical in
/-- The anchors at ordinary points of the lines. -/
def ordinaryAnchors (P : CoreHam L q r₀ b I) (G : Scales L r₀) (Λ : Finset (Site L))
    (tip : J → Finset (Site L)) : List (Finset (Site L)) :=
  G.order.filter fun Z => decide (Z ∈ P.crossing Λ ∧ ¬ ∃ j, Z ⊆ tip j)

open Classical in
/-- The anchors at the ends of the lines. They are restored in a final round. -/
def endAnchors (P : CoreHam L q r₀ b I) (G : Scales L r₀) (Λ : Finset (Site L))
    (tip : J → Finset (Site L)) : List (Finset (Site L)) :=
  G.order.filter fun Z => decide (Z ∈ P.crossing Λ ∧ ∃ j, Z ⊆ tip j)

theorem mem_ordinaryAnchors_iff {Z : Finset (Site L)} : Z ∈ ordinaryAnchors P G Λ tip ↔
    Z ∈ G.order ∧ Z ∈ P.crossing Λ ∧ ¬ ∃ j, Z ⊆ tip j := by
  simp only [ordinaryAnchors, List.mem_filter, decide_eq_true_eq]

theorem mem_endAnchors_iff {Z : Finset (Site L)} : Z ∈ endAnchors P G Λ tip ↔
    Z ∈ G.order ∧ Z ∈ P.crossing Λ ∧ ∃ j, Z ⊆ tip j := by
  simp only [endAnchors, List.mem_filter, decide_eq_true_eq]

theorem mem_ordinaryAnchors {Z : Finset (Site L)} (h : Z ∈ ordinaryAnchors P G Λ tip) :
    Z ∈ G.order ∧ Z ∈ P.crossing Λ ∧ ¬ ∃ j, Z ⊆ tip j := mem_ordinaryAnchors_iff.mp h

theorem mem_endAnchors {Z : Finset (Site L)} (h : Z ∈ endAnchors P G Λ tip) :
    Z ∈ G.order ∧ Z ∈ P.crossing Λ ∧ ∃ j, Z ⊆ tip j := mem_endAnchors_iff.mp h

end Anchors

section Geometry
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
  {P : CoreHam L q r₀ b I} {G : Scales L r₀} {n h : ℕ} {Λ : Finset (Site L)}
  {tip region : J → Finset (Site L)}

/-- A term that crosses the boundary of a union of cells belongs to the order of the restoration. -/
theorem _root_.GibbsDepth.AvailableCut.mem_order (hc : AvailableCut P G n h Λ tip region)
    {Z : Finset (Site L)} (hZ : Z ∈ P.crossing Λ) : Z ∈ G.order := by
  obtain ⟨-, h0, h1, h2⟩ := CoreHam.mem_crossing.mp hZ
  refine G.mem_order.mpr ⟨?_, P.H.range Z h0⟩
  by_contra h3
  have h4 : G.Inside 0 Z := G.lev_le_iff.mp (not_lt.mp h3)
  obtain ⟨x, hx, hxΛ⟩ := not_subset.mp h2
  rw [mem_compl, not_not] at hxΛ
  exact h1 fun y hy => hc.cells x y (h4 x hx y hy) hxΛ

/-- The neighborhood of the lines that contains the balls around the anchors. -/
def tube (P : CoreHam L q r₀ b I) (G : Scales L r₀) (Λ : Finset (Site L)) : Finset (Site L) :=
  thicken (P.line Λ) G.s

omit [Fintype I] [Fintype J] in
theorem region_subset_tube {Z : Finset (Site L)} (hZ : Z ∈ P.crossing Λ) (ho : Z ∈ G.order) :
    G.region 0 Z ⊆ tube P G Λ := by
  rw [G.region_of_lt (G.mem_order.mp ho).1, Scales.len_zero]
  exact thicken_mono (singleton_subset_iff.mpr (CoreHam.subset_line hZ (Scales.anchor_mem
    (CoreHam.nonempty_of_crossing hZ)))) (Nat.div_le_self _ _)

/-- The lines near the large terms. -/
theorem _root_.GibbsDepth.AvailableCut.tube_cores (hc : AvailableCut P G n h Λ tip region) {l : ℕ}
    (hl : l + G.s ≤ cutMargin G h) : InBalls (tube P G Λ ∩ thicken P.cores l) n ((h + 1) * G.s) := by
  refine (hc.balls.thicken G.s).mono (fun x hx => ?_) le_rfl (le_of_eq (by ring))
  obtain ⟨h1, h2⟩ := mem_inter.mp hx
  obtain ⟨z, hz, h3⟩ := mem_thicken.mp h1
  obtain ⟨y, hy, h4⟩ := mem_thicken.mp h2
  refine mem_thicken.mpr ⟨z, mem_inter.mpr ⟨hz, mem_thicken.mpr ⟨y, hy, ?_⟩⟩, h3⟩
  have h5 := Site.dist_triangle z x y
  rw [Site.dist_comm z x] at h5
  omega

theorem _root_.GibbsDepth.AvailableCut.fewBalls_cores (hc : AvailableCut P G n h Λ tip region)
    {l₀ l₁ C : ℕ} (hl₀ : G.s ≤ l₀) (hl₁ : l₁ + G.s ≤ cutMargin G h) (hC : h + 1 ≤ C) :
    FewBalls (tube P G Λ) P.cores n C l₀ l₁ :=
  fun l h1 h2 => (hc.tube_cores (l := l) (by omega)).mono Subset.rfl le_rfl
    (Nat.mul_le_mul hC (hl₀.trans h1))

/-- The strength of the anchors per unit length. -/
def unitCost (r₀ M n : ℕ) (b : ℝ) : ℝ := n * 3 * (flowConst * (324 * r₀ * M * b))

/-- The strength of all anchors per unit length, with the ends. -/
def lineCost (r₀ M n h : ℕ) (b : ℝ) : ℝ :=
  (1 + ((n + 1 : ℕ) : ℝ) * (2 * ((3 * h + 776 * M + 1 : ℕ) : ℝ) + 1)) * unitCost r₀ M n b +
    (1 + n) * (unitCost r₀ M n b * (h + 1))

theorem _root_.GibbsDepth.AvailableCut.tame_ordinary (hc : AvailableCut P G n h Λ tip region) :
    Tame (tube P G Λ) region (388 * G.M * G.s) G.s (anchorRegion G tip region)
      (fun Z => flowConst * ‖P.H.term Z‖) (ordinaryAnchors P G Λ tip) (388 * G.M * G.s)
      ((1 + ((n + 1 : ℕ) : ℝ) * (2 * ((3 * h + 776 * G.M + 1 : ℕ) : ℝ) + 1)) * unitCost r₀ G.M n b) := by
  have h1 := G.tame_steps (l := ordinaryAnchors P G Λ tip) List.filter_sublist hc.few
    (fun Z hZ => CoreHam.subset_line (mem_ordinaryAnchors hZ).2.1
      (Scales.anchor_mem (CoreHam.nonempty_of_crossing (mem_ordinaryAnchors hZ).2.1))) P.H (γ := tube P G Λ)
    (fun Z hZ => region_subset_tube (mem_ordinaryAnchors hZ).2.1 (mem_ordinaryAnchors hZ).1) (388 * G.M * G.s)
  -- the lines near an end
  have hE : ∀ j, InBalls (tube P G Λ ∩ thicken (region j) (388 * G.M * G.s)) (n + 1)
      ((3 * h + 776 * G.M + 1) * G.s) := fun j => by
    have h3 : tube P G Λ ∩ thicken (region j) (388 * G.M * G.s) ⊆
        thicken (tip j) (388 * G.M * G.s + h * G.s) ∪
          (tube P G Λ ∩ thicken P.cores (388 * G.M * G.s + h * G.s)) := by
      intro x hx
      obtain ⟨h4, h5⟩ := mem_inter.mp hx
      obtain ⟨e, he, h6⟩ := mem_thicken.mp h5
      rcases mem_union.mp (hc.near j he) with h7 | h7
      · obtain ⟨t, ht, h8⟩ := mem_thicken.mp h7
        have := Site.dist_triangle x e t
        exact mem_union_left _ (mem_thicken.mpr ⟨t, ht, by omega⟩)
      · obtain ⟨t, ht, h8⟩ := mem_thicken.mp h7
        have := Site.dist_triangle x e t
        exact mem_union_right _ (mem_inter.mpr ⟨h4, mem_thicken.mpr ⟨t, ht, by omega⟩⟩)
    have h4 : InBalls (thicken (tip j) (388 * G.M * G.s + h * G.s)) 1 ((3 * h + 776 * G.M + 1) * G.s) :=
      (InBalls.of_diamLE ((hc.small j).thicken _)).mono Subset.rfl le_rfl (by nlinarith [Nat.zero_le G.s])
    have h5 := hc.tube_cores (l := 388 * G.M * G.s + h * G.s)
      (by rw [cutMargin]; nlinarith [Nat.zero_le (h * G.s)])
    have h6 : (h + 1) * G.s ≤ (3 * h + 776 * G.M + 1) * G.s := Nat.mul_le_mul_right _ (by omega)
    exact (h4.union (h5.mono Subset.rfl le_rfl h6)).mono h3 (by omega) le_rfl
  have h2 := h1.withEnds (E' := region) (T := 388 * G.M * G.s) (n := n + 1) (a := 3 * h + 776 * G.M + 1)
    le_rfl hE
  refine h2.anti (fun Z hZ => ?_) (fun _ _ => le_rfl) fun Z _ => mul_nonneg flowConst_nonneg (norm_nonneg _)
  rw [anchorRegion, dif_neg (mem_ordinaryAnchors hZ).2.2]

theorem _root_.GibbsDepth.AvailableCut.tame_end (hc : AvailableCut P G n h Λ tip region) :
    Tame (tube P G Λ) region (388 * G.M * G.s) G.s (anchorRegion G tip region)
      (fun Z => flowConst * ‖P.H.term Z‖) (endAnchors P G Λ tip) 0
      ((1 + n) * (unitCost r₀ G.M n b * (h + 1))) := by
  classical
  have hb := WeightedEvolution.strength_nonneg P.H
  have hf := flowConst_nonneg
  have hK : 0 ≤ unitCost r₀ G.M n b * (h + 1) := by unfold unitCost; positivity
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have h1 : endAnchors P G Λ tip = [] := List.eq_nil_iff_forall_not_mem.mpr fun Z hZ => by
      obtain ⟨j, -⟩ := (mem_endAnchors hZ).2.2
      exact hJ.false j
    rw [h1]
    exact Tame.nil _ _ _ _ _ _ _ (by positivity)
  let e : Finset (Site L) → J := fun Z => if hZ : ∃ j, Z ⊆ tip j then hZ.choose else Classical.arbitrary J
  have he : ∀ Z ∈ endAnchors P G Λ tip, Z ⊆ tip (e Z) ∧ anchorRegion G tip region Z = region (e Z) := by
    intro Z hZ
    have h1 := (mem_endAnchors hZ).2.2
    simp only [e, anchorRegion, dif_pos h1]
    exact ⟨h1.choose_spec, trivial⟩
  have h1 := G.tame_steps (l := endAnchors P G Λ tip) List.filter_sublist hc.few
    (fun Z hZ => CoreHam.subset_line (mem_endAnchors hZ).2.1
      (Scales.anchor_mem (CoreHam.nonempty_of_crossing (mem_endAnchors hZ).2.1))) P.H (γ := tube P G Λ)
    (fun Z hZ => region_subset_tube (mem_endAnchors hZ).2.1 (mem_endAnchors hZ).1) (388 * G.M * G.s)
  refine Tame.of_ends (tube P G Λ) e hK (fun Z hZ => (he Z hZ).2.subset)
    (hc.apart.mono (by rw [cutMargin]; nlinarith [Nat.zero_le (h * G.s)])) (EndsLE.of_card hc.card 0 G.s univ)
    (fun Z _ => mul_nonneg hf (norm_nonneg _)) fun j => ?_
  have h2 := h1.cost (tip j) (h * G.s) (hc.small j)
  refine le_trans ?_ (h2.trans (le_of_eq (by rw [unitCost]; push_cast; ring)))
  rw [costOn]
  refine List.Sublist.sum_le_sum (List.Sublist.map _ ?_) fun x hx => ?_
  · have h3 : ((endAnchors P G Λ tip).filter fun Z => decide (e Z = j)) =
        ((endAnchors P G Λ tip).filter fun Z => decide (¬ Disjoint (G.region 0 Z) (tip j))).filter
          fun Z => decide (e Z = j) := by
      rw [List.filter_filter]
      refine List.filter_congr fun Z hZ => ?_
      have h4 := he Z hZ
      have h5 : e Z = j → ¬ Disjoint (G.region 0 Z) (tip j) := fun h6 h7 => by
        obtain ⟨x, hx⟩ := CoreHam.nonempty_of_crossing (mem_endAnchors hZ).2.1
        exact disjoint_left.mp h7 (G.subset_region 0 (G.mem_order.mp (mem_endAnchors hZ).1).2 hx)
          (h6 ▸ h4.1 hx)
      by_cases h6 : e Z = j
      · simp [h6, h5 h6]
      · simp [h6]
    rw [h3]
    exact List.filter_sublist
  · obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg hf (norm_nonneg _)

/-- **The anchors along the lines**, with the ends in a final round. -/
theorem _root_.GibbsDepth.AvailableCut.tame (hc : AvailableCut P G n h Λ tip region) :
    Tame (tube P G Λ) region (388 * G.M * G.s) G.s (anchorRegion G tip region)
      (fun Z => flowConst * ‖P.H.term Z‖) (ordinaryAnchors P G Λ tip ++ endAnchors P G Λ tip)
      (388 * G.M * G.s) (lineCost r₀ G.M n h b) := by
  have h1 := hc.tame_ordinary.append hc.tame_end
    (hc.apart.mono (by rw [cutMargin]; nlinarith [Nat.zero_le (h * G.s)]))
  rw [add_zero] at h1
  exact h1

end Geometry

/-! ### The data of the lines -/

section Build

/-- The factor between the strength of the anchors and the costs in `ConeCost`. -/
def coneFactor (M n h : ℕ) : ℝ :=
  ((1 + n : ℕ) : ℝ) * (2 * ((h + 2 : ℕ) : ℝ) * (((155200 * M : ℕ) : ℝ) + 1) + ((155200 * M : ℕ) : ℝ)) +
    ((n : ℝ) + 3) * (18 * ((155200 * M : ℕ) : ℝ) + 2)

theorem lineCost_eq (r₀ M n h : ℕ) (b : ℝ) : lineCost r₀ M n h b = lineCost r₀ M n h 1 * b := by
  rw [lineCost, lineCost, unitCost, unitCost]; ring

variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
  {P : CoreHam L q r₀ b I} {G : Scales L r₀} {n h : ℕ} {Λ : Finset (Site L)}
  {tip region : J → Finset (Site L)}

/-- **The costs near a start.** The start has few balls near the lines, as a small set or as a set far from
the lines. -/
theorem _root_.GibbsDepth.AvailableCut.coneCost (hc : AvailableCut P G n h Λ tip region)
    {S₀ : Finset (Site L)} {l₀ l₁ : ℕ}
    (hl₀ : G.s ≤ 400 * l₀) (hl : l₀ ≤ l₁) (hl₁ : l₁ ≤ h * G.s + G.s) (h5 : 5 ≤ l₁) (hL : l₁ ≤ L)
    (hS : FewBalls (tube P G Λ) S₀ 1 (h + 2) (l₀ + 388 * G.M * G.s) (l₁ + 388 * G.M * G.s))
    {N : List (Gate (Site L) q)}
    (hN : TameList (tube P G Λ) region (388 * G.M * G.s) G.s N (388 * G.M * G.s) (lineCost r₀ G.M n h b)) :
    ConeCost (P.near S₀) univ N logCost (coneFactor G.M n h * lineCost r₀ G.M n h 1 * b) l₀ l₁ := by
  have hM := G.M_pos
  have hsR : G.s ≤ 388 * G.M * G.s := Nat.le_mul_of_pos_left _ (by omega)
  have hb := hc.fewBalls_cores (l₀ := l₀ + 388 * G.M * G.s) (l₁ := l₁ + 388 * G.M * G.s) (C := h + 2)
    (by omega) (by rw [cutMargin]; nlinarith [Nat.zero_le (h * G.s)]) (by omega)
  have h1 := hN.coneCost le_rfl P (S₀ := S₀) univ (n₀ := 1 + n) (n₁ := n) (C := h + 2) (a := 155200 * G.M)
    (l₀ := l₀) (l₁ := l₁) (by nlinarith [Nat.zero_le l₀]) (by nlinarith [Nat.zero_le l₀]) hl h5 hL
    (hS.union_right hb) hc.card
  refine h1.mono_const (le_of_eq ?_)
  rw [lineCost_eq, coneFactor, ← mul_assoc]

/-- Two conditions on the scale. -/
theorem split_const {C₁ C₂ b w : ℝ} (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (hb : 0 ≤ b) (h : (C₁ + C₂) * (1 + b) ≤ w) :
    C₁ * (1 + b) ≤ w ∧ C₂ * (1 + b) ≤ w ∧ C₁ ≤ w ∧ C₂ ≤ w := by
  have h3 : 0 ≤ C₁ * b := by positivity
  have h4 : 0 ≤ C₂ * b := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The data of a line from an available cut.** -/
theorem exists_lineData (r₀ M n h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J] {P : CoreHam L q r₀ b I}
      {G : Scales L r₀} {Λ : Finset (Site L)} {tip region : J → Finset (Site L)} {A : Finset (Site L)},
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s →
      (Fintype.card (Site L) : ℝ) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) → AvailableCut P G n h Λ tip region →
      ProtectedEnd P G h Λ region A →
      LineData P ((r + 4) * (G.s : ℝ) ^ (1 / 3 : ℝ)) (coneFactor M n h * lineCost r₀ M n h 1 * b) (G.s / 200)
        Λ A (ordinaryAnchors P G Λ tip ++ endAnchors P G Λ tip) (anchorRegion G tip region) (tube P G Λ)
        region (388 * M * G.s) G.s (388 * M * G.s) (lineCost r₀ M n h b) := by
  have hf := flowConst_nonneg
  have hκ : 0 ≤ coneFactor M n h * lineCost r₀ M n h 1 := by
    unfold coneFactor lineCost unitCost; positivity
  obtain ⟨C₁, hC₁, k₁⟩ := exists_lineScale r₀ hκ hr
  obtain ⟨C₂, hC₂, k₂⟩ := exists_walls_enough r₀ h hr
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro L q _ b I _ J _ P G Λ tip region A hM hlog hv hc hA
  obtain ⟨E₀, hE₁, hE₂, hE₃⟩ := hA.walls
  subst hM
  classical
  have hb := WeightedEvolution.strength_nonneg P.H
  have hs0 := G.s_pos
  have hs := G.hs
  have hM := G.M_pos
  have hsR : G.s ≤ 388 * G.M * G.s := Nat.le_mul_of_pos_left _ (by omega)
  have hhs : G.s ≤ h * G.s := Nat.le_mul_of_pos_left _ hh
  have hLs : G.s ≤ L := hhs.trans hc.size
  have hcard : #(univ : Finset (Site L)) = Fintype.card (Site L) := card_univ
  obtain ⟨hl1, hl2, -, -⟩ := split_const hC₁ hC₂ hb hlog
  have hscale : ∀ {l₀ : ℕ}, G.s ≤ 400 * l₀ → LineScale (lineConst r₀) b ((r + 4) * (G.s : ℝ) ^ (1 / 3 : ℝ))
      (coneFactor G.M n h * lineCost r₀ G.M n h 1 * b) l₀ #(univ : Finset (Site L)) := fun h1 =>
    k₁ hb hs0 hl1 h1 (by rw [hcard]; exact hv)
  have hwalls : ∀ {S E : Finset (Site L)}, P.WalledRegion G.s h S E →
      P.IsCut (lineConst r₀) ((r + 4) * (G.s : ℝ) ^ (1 / 3 : ℝ)) S (h * G.s) E := by
    rintro S E ⟨τ, k, g, h1, h2, h3⟩
    exact ⟨τ, k, g, h1, k₂ hb hs0 hl2 h1.nonneg h2 h3⟩
  have hle : ∀ x, x ≤ (h + 1) * x := fun x => Nat.le_mul_of_pos_left _ (by omega)
  -- the two kinds of anchors
  have hord : ∀ {Z : Finset (Site L)}, Z ∈ ordinaryAnchors P G Λ tip →
      anchorRegion G tip region Z = thicken {Scales.anchor Z} (G.s / 100) := fun {Z} hZ => by
    rw [anchorRegion, dif_neg (mem_ordinaryAnchors hZ).2.2,
      G.region_of_lt (G.mem_order.mp (mem_ordinaryAnchors hZ).1).1, Scales.len_zero]
  have hanch : ∀ {Z : Finset (Site L)}, Z ∈ P.crossing Λ → Scales.anchor Z ∈ Z := fun {Z} hZ =>
    Scales.anchor_mem (CoreHam.nonempty_of_crossing hZ)
  have hend : ∀ {Z : Finset (Site L)}, Z ∈ endAnchors P G Λ tip →
      ∃ j, Z ⊆ tip j ∧ anchorRegion G tip region Z = region j := fun {Z} hZ => by
    have h1 := (mem_endAnchors hZ).2.2
    exact ⟨h1.choose, h1.choose_spec, by rw [anchorRegion, dif_pos h1]⟩
  have hball : ∀ {Z : Finset (Site L)}, Z ∈ ordinaryAnchors P G Λ tip →
      thicken Z (G.s / 200) ⊆ thicken {Scales.anchor Z} (G.s / 100) := fun {Z} hZ x hx => by
    obtain ⟨z, hz, h1⟩ := mem_thicken.mp hx
    have h2 := (G.mem_order.mp (mem_ordinaryAnchors hZ).1).2 z hz _ (hanch (mem_ordinaryAnchors hZ).2.1)
    have h3 := Site.dist_triangle x z (Scales.anchor Z)
    exact Scales.mem_ball.mpr (by omega)
  exact
  { nodup := List.nodup_append.mpr ⟨G.nodup_order.filter _, G.nodup_order.filter _, fun Z hZ Z' hZ' he =>
      (mem_ordinaryAnchors hZ).2.2 (he ▸ (mem_endAnchors hZ').2.2)⟩
    mem := fun Z hZ => (CoreHam.mem_crossing.mp ((List.mem_append.mp hZ).elim
      (fun h1 => (mem_ordinaryAnchors h1).2.1) fun h1 => (mem_endAnchors h1).2.1)).1
    subset := fun Z hZ => by
      rcases List.mem_append.mp hZ with h1 | h1
      · rw [hord h1]
        exact (subset_thicken Z _).trans (hball h1)
      · obtain ⟨j, h2, h3⟩ := hend h1
        rw [h3]
        exact h2.trans (hwalls (hc.walls j)).start_subset
    cross := fun Z hZ hZl h0 => by
      by_contra h1
      rw [not_or] at h1
      have h2 : Z ∈ P.crossing Λ := CoreHam.mem_crossing.mpr ⟨hZ, h0, h1.1, h1.2⟩
      refine hZl (List.mem_append.mpr ?_)
      by_cases h3 : ∃ j, Z ⊆ tip j
      · exact Or.inr (mem_endAnchors_iff.mpr ⟨hc.mem_order h2, h2, h3⟩)
      · exact Or.inl (mem_ordinaryAnchors_iff.mpr ⟨hc.mem_order h2, h2, h3⟩)
    core := hc.core
    tame := hc.tame
    start := fun Z hZ => by
      rcases List.mem_append.mp hZ with h1 | h1
      · obtain ⟨-, h2, h3⟩ := mem_ordinaryAnchors h1
        have hd : DiamLE Z r₀ := (G.mem_order.mp (mem_ordinaryAnchors h1).1).2
        have hb1 : FewBalls (tube P G Λ) Z 1 (h + 2) (G.s / 200 + 388 * G.M * G.s) (G.s + 388 * G.M * G.s) :=
          FewBalls.of_diamLE (C := h + 1) (hd.mono (le_trans (by omega) (hle _))) _ _
        refine ⟨Z, G.s / 200, G.s, le_rfl, Subset.rfl, hscale (by omega), ?_, ?_, fun N hN =>
          hc.coneCost (by omega) (by omega) (by omega) (by omega) hLs hb1 hN⟩
        · rw [hord h1]
          refine (P.isCut_thicken _ _ (by omega) fun x hx y hy => ?_).mono (hball h1)
          have h5 := (hc.ordinary Z h2).resolve_left h3 x hx y hy
          omega
        · rw [hord h1]
          exact (thicken_mono (singleton_subset_iff.mpr (hanch h2)) (le_min (by omega) (by omega))).trans
            subset_union_left
      · obtain ⟨j, h2, h3⟩ := hend h1
        have hb1 : FewBalls (tube P G Λ) (tip j) 1 (h + 2) (h * G.s + 388 * G.M * G.s)
            (h * G.s + 388 * G.M * G.s) :=
          FewBalls.of_diamLE (C := h + 1) ((hc.small j).mono (le_trans (by omega) (hle _))) _ _
        refine ⟨tip j, h * G.s, h * G.s, by omega, h2, hscale (by omega), ?_, ?_, fun N hN =>
          hc.coneCost (by omega) le_rfl (by omega) (by omega) hc.size hb1 hN⟩
        · rw [h3]; exact hwalls (hc.walls j)
        · rw [h3]
          exact (hc.near j).trans (P.near_mono (le_min (by omega) le_rfl))
    protect := by
      have hb1 : FewBalls (tube P G Λ) A 1 (h + 2) (h * G.s + 388 * G.M * G.s)
          (h * G.s + 388 * G.M * G.s) := by
        refine FewBalls.of_far (fun x hx y hy => ?_) _ _ _
        obtain ⟨z, hz, h1⟩ := mem_thicken.mp hx
        have h2 := hA.far z hz y hy
        have h3 := Site.dist_triangle z x y
        rw [Site.dist_comm z x] at h3
        rw [cutMargin] at h2
        nlinarith [Nat.zero_le (h * G.s)]
      refine ⟨E₀, h * G.s, h * G.s, by omega, hscale (by omega), hwalls hE₁, fun Z hZ => ?_, fun N hN =>
        hc.coneCost (by omega) le_rfl (by omega) (by omega) hc.size hb1 hN⟩
      rcases List.mem_append.mp hZ with h1 | h1
      · rw [hord h1]
        refine disjoint_left.mpr fun x hx hxE => ?_
        have h2 := Scales.mem_ball.mp hx
        have h3 := hE₂ _ (CoreHam.subset_line (mem_ordinaryAnchors h1).2.1
          (hanch (mem_ordinaryAnchors h1).2.1)) x hxE
        rw [Site.dist_comm] at h3
        omega
      · obtain ⟨j, -, h3⟩ := hend h1
        rw [h3]; exact hE₃ j }

end Build

/-! ### From the reference density to the Gibbs state -/

/-- From the reference density to the Gibbs state. -/
theorem uniformRecovery_of_reference {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {K : Op W q}
    {A Q : Finset W} (hA : A ⊆ Q) (hK : K.IsHermitian) {τ : Op W q} (hτ : τ.PosDef) (htr : τ.trace = 1)
    {ε₀ ε₁ ε : ℝ} (hlog : ‖hermFn hτ.1 Real.log + K + (Reg.pressure K : ℂ) • 1‖ ≤ ε₀)
    {V : EmissionMap q Q (Q \ A)}
    (hV : Vᴴ * V = 1) (hε : ‖memo Q (emissionOp Q τ) - idOn sdiff_subset V‖ ≤ ε₁) (h₀ : ε₀ ≤ ε) (h₁ : ε₁ ≤ ε)
    (h₂ : (2 * √√(2 * ε₀) + ε₁) + 4 * (1 + 2 * #A * Real.log q) * √(2 * √√(2 * ε₀) + ε₁) ≤ ε) :
    UniformRecovery K A Q ε := by
  refine ⟨⟨τ, hτ, htr, hlog.trans h₀, V, hV, fun w => ?_⟩, V, hV, ?_⟩
  · rw [emission_eq_memo hτ Q w]; exact hε.trans h₁
  · have hσ : IsDensity (gibbsState K) := isDensity_gibbsState hK
    have h1 := stationary_le hτ ⟨hτ.posSemidef, htr⟩ hσ hV hε
      (Real.sqrt_le_sqrt (trNorm_gibbs_sub_le hK hτ htr hlog))
    exact (add_le_add h1 (cmi_le_of_stationary hA hσ hV h1)).trans h₂

/-- The size of the errors in Eq. (277). -/
theorem exists_stationary_scalars {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {s : ℕ} {a : ℝ}, 0 < s →
    C₀ ≤ Real.log s → 0 ≤ a → a ≤ 2 * Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      (2 * √√(2 * Real.exp (-(s : ℝ))) + Real.exp (-((2 * r + 2 + 2) * (s : ℝ) ^ (1 / 3 : ℝ)))) +
        4 * a * √(2 * √√(2 * Real.exp (-(s : ℝ))) + Real.exp (-((2 * r + 2 + 2) * (s : ℝ) ^ (1 / 3 : ℝ)))) ≤
          Real.exp (-(r * (s : ℝ) ^ (1 / 3 : ℝ))) ∧
      Real.exp (-(s : ℝ)) ≤ Real.exp (-(r * (s : ℝ) ^ (1 / 3 : ℝ))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_scale (40 + 8 * r) (by linarith)
  refine ⟨C₁, hC₁, fun {s a} hs hlog ha0 ha => ?_⟩
  obtain ⟨hy, y3, hys⟩ := k₁ hs hlog
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hydef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hy0 : 0 ≤ y := by linarith
  set u := Real.exp (-((2 * r + 2 + 2) * y)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have he32 : 40 ≤ Real.exp y := by nlinarith
  -- the density error
  have b1 : 2 * √√(2 * Real.exp (-(s : ℝ))) ≤ u := by
    have h1 : √√(2 * Real.exp (-(s : ℝ))) ≤ u / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
      have h2 : ((u / 2) ^ 2) ^ 2 = Real.exp (4 * -((2 * r + 2 + 2) * y)) / 16 := by
        rw [show (4 : ℝ) * -((2 * r + 2 + 2) * y) = ((4 : ℕ) : ℝ) * -((2 * r + 2 + 2) * y) by norm_num,
          Real.exp_nat_mul]
        ring
      have h3 : 4 * ((2 * r + 2 + 2) * y) + y ≤ s := by
        rw [← y3]
        have h4 : (4 * (2 * r + 4) + 1) ≤ y := by linarith
        have h5 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
        have h6 : (4 * (2 * r + 4) + 1) * y ≤ y * y := mul_le_mul_of_nonneg_right h4 hy0
        have h7 : y * y * 1 ≤ y * y * y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      have h8 : Real.exp (-(s : ℝ)) * Real.exp y ≤ Real.exp (4 * -((2 * r + 2 + 2) * y)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h9 : Real.exp (-(s : ℝ)) * 40 ≤ Real.exp (-(s : ℝ)) * Real.exp y :=
        mul_le_mul_of_nonneg_left he32 (Real.exp_pos _).le
      have h10 := Real.exp_pos (4 * -((2 * r + 2 + 2) * y))
      rw [h2]
      linarith
    linarith
  set e := 2 * √√(2 * Real.exp (-(s : ℝ))) + u with he
  have hele : e ≤ 2 * u := by linarith
  have b2 : √e ≤ 2 * Real.exp (-((r + 2) * y)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hele.trans ?_⟩
    have h1 : (2 * Real.exp (-((r + 2) * y))) ^ 2 = 4 * u := by
      rw [mul_pow, ← Real.exp_nat_mul, hu]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    rw [h1]; linarith
  set t := Real.exp (-(r * y)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have b3 : u ≤ t / 40 := by
    rw [le_div_iff₀ (by norm_num)]
    calc u * 40 ≤ u * Real.exp y := mul_le_mul_of_nonneg_left he32 hu0.le
      _ = Real.exp (-((2 * r + 2 + 2) * y) + y) := by rw [Real.exp_add]
      _ ≤ t := Real.exp_le_exp.mpr (by nlinarith)
  have b4 : 4 * a * √e ≤ 16 * (t / 40) := by
    have h1 : Real.exp y * Real.exp (-((r + 2) * y)) ≤ t / 40 := by
      rw [le_div_iff₀ (by norm_num)]
      calc Real.exp y * Real.exp (-((r + 2) * y)) * 40 ≤
            Real.exp y * Real.exp (-((r + 2) * y)) * Real.exp y :=
            mul_le_mul_of_nonneg_left he32 (by positivity)
        _ = Real.exp (y + -((r + 2) * y) + y) := by rw [Real.exp_add, Real.exp_add]
        _ = t := by rw [ht]; congr 1; ring
    calc 4 * a * √e ≤ 4 * (2 * Real.exp y) * (2 * Real.exp (-((r + 2) * y))) := by gcongr
      _ = 16 * (Real.exp y * Real.exp (-((r + 2) * y))) := by ring
      _ ≤ _ := by linarith
  refine ⟨by linarith, Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  rw [← y3]
  have h1 : r * y ≤ y * y := mul_le_mul_of_nonneg_right (by linarith) hy0
  have h2 : y * y * 1 ≤ y * y * y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- **The reference density for a wide buffer.** If all terms lie in `X`, the density is trivial off `X`, and
the isometry is close to one that acts identically on `A' ⊆ A ∪ Xᶜ`. -/
theorem exists_reference (r₀ M n h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
      {P : CoreHam L q r₀ b I} {G : Scales L r₀} {Λ A Q : Finset (Site L)} {tip region : J → Finset (Site L)},
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → P.normSum ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      WideBuffer P G n h Λ tip region A Q →
      ∃ (τ : Op (Site L) q) (hτ : τ.PosDef), τ.trace = 1 ∧
        ‖hermFn hτ.1 Real.log + P.total + (Reg.pressure P.total : ℂ) • 1‖ ≤ Real.exp (-(G.s : ℝ)) ∧
        ∀ X A' : Finset (Site L), (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ X) → (∀ i, P.big i ≠ 0 → P.core i ⊆ X) →
          A' ⊆ Q → A' ⊆ A ∪ Xᶜ → SupportedOn X τ ∧ ∃ V : EmissionMap q Q (Q \ A'), Vᴴ * V = 1 ∧
            ‖memo Q (emissionOp Q τ) - idOn sdiff_subset V‖ ≤
              Real.exp (-((r + 2) * (G.s : ℝ) ^ (1 / 3 : ℝ))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_lineData r₀ M n h hh hr
  obtain ⟨C₂, hC₂, k₂⟩ := exists_recovery_of_line r₀ hr
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro L q _ _ b I _ J _ P G Λ A Q tip region hM hlog hsize hvol hW
  have hb := WeightedEvolution.strength_nonneg P.H
  have hs := G.hs
  obtain ⟨hl1, -, -, hl2⟩ := split_const hC₁ hC₂ hb hlog
  have hv : (Fintype.card (Site L) : ℝ) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) := by
    refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) hvol
    have := Real.log_natCast_nonneg q
    linarith
  have hd := k₁ hM hl1 hv hW.cut hW.left
  refine k₂ hl2 (by omega) hd hW.subset_left hW.subset_right (fun Z hZ x hx => ?_) hsize
  by_contra hxQ
  rcases List.mem_append.mp hZ with h1 | h1
  · obtain ⟨h2, h3, h4⟩ := mem_ordinaryAnchors h1
    rw [anchorRegion, dif_neg h4, G.region_of_lt (G.mem_order.mp h2).1, Scales.len_zero] at hx
    have h5 := Scales.mem_ball.mp hx
    have h6 := hW.right _ (CoreHam.subset_line h3 (Scales.anchor_mem (CoreHam.nonempty_of_crossing h3))) x
      (mem_compl.mpr hxQ)
    rw [Site.dist_comm] at h6
    omega
  · have h4 := (mem_endAnchors h1).2.2
    rw [anchorRegion, dif_pos h4] at hx
    exact disjoint_left.mp (hW.right_region _) hx (mem_compl.mpr hxQ)

/-! ### Closed lines and scales -/

/-- Scales with a prescribed length of the cells. -/
theorem exists_scales {L r₀ s : ℕ} (hs : 1000 * (r₀ + 1) ≤ s) (hL : s ≤ L) :
    ∃ G : Scales L r₀, G.M = 10000 ∧ G.s = s := by
  have hs0 : 0 < s := by omega
  have h0 : L / s ≠ 0 := (Nat.div_pos hL hs0).ne'
  refine ⟨⟨10000, s, Nat.log 10000 (L / s), le_rfl, hs, ?_, ?_⟩, rfl, rfl⟩
  · exact (Nat.le_div_iff_mul_le hs0).mp (Nat.pow_log_le_self 10000 h0)
  · exact (Nat.div_lt_iff_lt_mul hs0).mp (Nat.lt_pow_succ_log_self (by norm_num) (L / s))

/-- The number of cells along closed lines. -/
def closedCells (n : ℕ) : ℕ := n * (80003 * (9 * (1 + 40002) ^ 2))

theorem closedCells_le (n k t : ℕ) : n * (1 + (t + 80002)) * k ≤ n * (80003 * k) * (1 + t) := by
  have h1 : 1 + (t + 80002) ≤ 80003 * (1 + t) := by omega
  calc n * (1 + (t + 80002)) * k ≤ n * (80003 * (1 + t)) * k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = _ := by ring

/-- **Closed lines give a wide buffer.** The lines are moved to the boundary of the union of the cells that
meet `Λ`. There are no ends. -/
theorem _root_.GibbsDepth.ClosedLines.exists_wideBuffer {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*}
    [Fintype I] {P : CoreHam L q r₀ b I} {s n : ℕ} {Λ Γ A C : Finset (Site L)} (h : ClosedLines P s n Λ Γ A C)
    (hs : 1000 * (r₀ + 1) ≤ s) (hL : s ≤ L) : ∃ G : Scales L r₀, G.M = 10000 ∧ G.s = s ∧
      WideBuffer P G (closedCells n) 1 (cellsOf G Λ) (noEnds L) (noEnds L) A Cᶜ := by
  obtain ⟨G, hM, hGs⟩ := exists_scales hs hL
  refine ⟨G, hM, hGs, ?_⟩
  subst hGs
  have hside : G.side 0 < 10000 * G.s := by
    have h1 := G.side_lt (Nat.zero_le G.p)
    rwa [Scales.len_zero, hM] at h1
  -- the new boundary is close to the lines
  have hnear : ∀ x ∈ P.line (cellsOf G Λ), ∃ z ∈ Γ, Site.dist x z ≤ 40001 * G.s := by
    intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_biUnion.mp hx
    obtain ⟨-, h0, h1, h2⟩ := CoreHam.mem_crossing.mp hZ
    obtain ⟨v, hv, hvΛ⟩ := not_subset.mp h1
    obtain ⟨u₀, hu₀, h3⟩ := not_subset.mp h2
    rw [mem_compl, not_not] at h3
    obtain ⟨u, hu, h4⟩ := mem_thicken.mp (cellsOf_subset Λ h3)
    have hvΛ' : v ∈ Λᶜ := mem_compl.mpr fun h5 => hvΛ (subset_cellsOf Λ h5)
    obtain ⟨z, hz, h5⟩ := h.separates u hu v hvΛ'
    have d1 := P.H.range Z h0 x hxZ u₀ hu₀
    have d2 := P.H.range Z h0 u₀ hu₀ v hv
    have t1 := Site.dist_triangle x u₀ z
    have t2 := Site.dist_triangle u₀ u z
    have t3 := Site.dist_triangle u u₀ v
    rw [Site.dist_comm u u₀] at t3
    exact ⟨z, hz, by omega⟩
  have hfar : ∀ x ∈ P.line (cellsOf G Λ), ∀ y ∈ A ∪ C ∪ P.cores, 9900000 * G.s < Site.dist x y := by
    intro x hx y hy
    obtain ⟨z, hz, h1⟩ := hnear x hx
    have h2 := h.margin z hz y hy
    have h3 := Site.dist_triangle z x y
    rw [Site.dist_comm z x] at h3
    rw [closedMargin] at h2
    omega
  -- a site of the other side that shares a cell with `Λ` is close to the lines
  have hcell : ∀ y ∈ A ∪ C ∪ P.cores, y ∈ Λᶜ → y ∉ cellsOf G Λ := by
    intro y hy hyΛ hyc
    obtain ⟨u, hu, h4⟩ := mem_thicken.mp (cellsOf_subset Λ hyc)
    obtain ⟨z, hz, h5⟩ := h.separates u hu y hyΛ
    have h2 := h.margin z hz y hy
    have t1 := Site.dist_triangle z u y
    rw [Site.dist_comm z u] at t1
    rw [Site.dist_comm y u] at h4
    rw [closedMargin] at h2
    omega
  have hmargin : cutMargin G 1 = 3880013 * G.s := by rw [cutMargin, hM]
  refine
  { cut :=
    { cells := fun x y hxy hx => ?_
      core := fun i => ?_
      few := fun W d hd => ?_
      ordinary := fun Z hZ => Or.inr fun x hx y hy => ?_
      balls := ?_
      card := by simp
      small := fun j => j.elim
      walls := fun j => j.elim
      near := fun j => j.elim
      apart := EndsApart.of_isEmpty _ _
      size := by rw [one_mul]; exact hL }
    left :=
    { far := fun x hx y hy => ?_
      walls := ⟨P.near A (1 * G.s), P.walledRegion_near G.s 1 A, fun x hx y hy => ?_, fun j => j.elim⟩ }
    subset_left := h.left.trans (subset_cellsOf Λ)
    subset_right := fun x hx => ?_
    right := fun x hx y hy => ?_
    right_region := fun j => j.elim }
  · obtain ⟨z, hz, h1⟩ := mem_cellsOf.mp hx
    exact mem_cellsOf.mpr ⟨z, hz, h1.trans hxy⟩
  · refine (h.core i).imp (fun h1 => h1.trans (subset_cellsOf Λ)) fun h1 y hy => mem_compl.mpr ?_
    exact hcell y (mem_union_right _ (P.core_subset_cores i hy)) (h1 hy)
  · -- the number of cells
    obtain ⟨𝒞, h1, h2⟩ := h.length (thicken W (40001 * G.s)) (d + 2 * (40001 * G.s)) (hd.thicken _)
    have h3 : W ∩ P.line (cellsOf G Λ) ⊆ thicken 𝒞 (40002 * G.s) := fun x hx => by
      obtain ⟨h4, h5⟩ := mem_inter.mp hx
      obtain ⟨z, hz, h6⟩ := hnear x h5
      obtain ⟨c, hc, h7⟩ := mem_thicken.mp (h2 (mem_inter.mpr ⟨hz, mem_thicken.mpr
        ⟨x, h4, by rw [Site.dist_comm]; exact h6⟩⟩))
      have := Site.dist_triangle x z c
      exact mem_thicken.mpr ⟨c, hc, by omega⟩
    have h4 := (card_le_card (image_subset_image (f := G.idx 0) h3)).trans (card_cells_near_le G 𝒞 40002)
    refine h4.trans ((Nat.mul_le_mul_right _ h1).trans ?_)
    have h5 : (d + 2 * (40001 * G.s)) / G.s = d / G.s + 80002 := by
      rw [show 2 * (40001 * G.s) = 80002 * G.s by ring, Nat.add_mul_div_right _ _ G.s_pos]
    rw [h5, closedCells]
    exact closedCells_le _ _ _
  · have := hfar x (CoreHam.subset_line hZ hx) y (mem_union_right _ hy)
    omega
  · have h1 : P.line (cellsOf G Λ) ∩ thicken P.cores (cutMargin G 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h2, h3⟩ := mem_inter.mp hx
      obtain ⟨y, hy, h4⟩ := mem_thicken.mp h3
      have := hfar x h2 y (mem_union_right _ hy)
      omega
    rw [h1]
    exact InBalls.empty _ _
  · have := hfar x hx y (mem_union_left _ (mem_union_left _ hy))
    omega
  · obtain ⟨t, ht, h1⟩ := P.mem_near.mp hy
    have h2 : t ∈ A ∪ C ∪ P.cores := (mem_union.mp ht).elim (fun h3 => mem_union_left _ (mem_union_left _ h3))
      fun h3 => mem_union_right _ h3
    have h3 := hfar x hx t h2
    have h4 := Site.dist_triangle x y t
    omega
  · rw [mem_compl]
    exact fun h1 => hcell x (mem_union_left _ (mem_union_right _ h1)) (h.right h1) hx
  · rw [compl_compl] at hy
    have := hfar x hx y (mem_union_left _ (mem_union_right _ hy))
    omega

/-- The sites of a vertical line in a set of diameter `d` lie in `O(1 + d / s)` balls of radius `s`. -/
theorem inBalls_column {L : ℕ} [NeZero L] (c : ZMod L) {W : Finset (Site L)} {d s : ℕ}
    (hs : 0 < s) (hW : DiamLE W d) : InBalls ({x ∈ W | x.1 = c} : Finset (Site L)) (3 * (1 + d / s)) s := by
  rcases ({x ∈ W | x.1 = c} : Finset (Site L)).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]; exact InBalls.empty _ _
  obtain ⟨hpW, hp1⟩ := mem_filter.mp hp
  have hds : (0 : ℤ) ≤ ((d / s : ℕ) : ℤ) := Int.natCast_nonneg _
  refine ⟨(Icc (-((d / s : ℕ) : ℤ) - 1) ((d / s : ℕ) : ℤ)).image fun k => (c, p.2 + ((k * s : ℤ) : ZMod L)),
    card_image_le.trans ?_, fun x hx => ?_⟩
  · rw [Int.card_Icc]; omega
  · obtain ⟨hxW, hx1⟩ := mem_filter.mp hx
    set j := (x.2 - p.2).valMinAbs with hj
    have h1 : j.natAbs ≤ d := (Site.cyc_snd_le x p).trans (hW x hxW p hpW)
    have h2 : (j : ZMod L) = x.2 - p.2 := ZMod.coe_valMinAbs _
    have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    have h3 := Int.emod_add_mul_ediv j s
    have h4 := Int.emod_nonneg j hs'.ne'
    have h5 := Int.emod_lt_of_pos j hs'
    have h6 : (d : ℤ) < s * ((d / s : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ d hs
    refine mem_thicken.mpr ⟨(c, p.2 + ((j / s * s : ℤ) : ZMod L)),
      mem_image_of_mem _ (mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · have h7 : -(d : ℤ) ≤ j := by omega
      by_contra h8
      have h9 : j / s ≤ -((d / s : ℕ) : ℤ) - 2 := by omega
      nlinarith
    · have h7 : j ≤ (d : ℤ) := by omega
      by_contra h8
      have h9 : ((d / s : ℕ) : ℤ) + 1 ≤ j / s := by omega
      nlinarith
    · have h7 : x.2 - (p.2 + ((j / s * s : ℤ) : ZMod L)) = ((j % s : ℤ) : ZMod L) := by
        have h8 : (j % s : ℤ) = j - j / s * s := by linarith
        rw [h8, Int.cast_sub, h2]; ring
      rw [Site.dist, hx1, sub_self, h7]
      have h8 := cyc_intCast_le (L := L) (j % s)
      have h9 : cyc (0 : ZMod L) = 0 := cyc_eq_zero.mpr rfl
      omega

/-- **Two vertical lines**, as an example of closed lines. The strip `0 ≤ x₁ < w` contains the end `A`, and
the other end `C` lies outside of the strip. -/
theorem _root_.GibbsDepth.ClosedLines.strip {L q r₀ : ℕ} [NeZero L] {b : ℝ} {I : Type*} [Fintype I]
    {P : CoreHam L q r₀ b I} {s w : ℕ} (hs : 0 < s) (hw : w < L) {A C : Finset (Site L)}
    (hcore : ∀ i, (∀ x ∈ P.core i, x.1.val < w) ∨ ∀ x ∈ P.core i, w ≤ x.1.val) (hA : ∀ x ∈ A, x.1.val < w)
    (hC : ∀ x ∈ C, w ≤ x.1.val)
    (hm : ∀ x ∈ A ∪ C ∪ P.cores, closedMargin * s < cyc x.1 ∧ closedMargin * s < cyc (x.1 - (w : ZMod L))) :
    ClosedLines P s 6 {x | x.1.val < w} {x | x.1 = 0 ∨ x.1 = w} A C where
  core i := by
    refine (hcore i).imp (fun h x hx => (mem_filter_univ x).mpr (h x hx)) fun h x hx => mem_compl.mpr ?_
    rw [mem_filter_univ]
    exact not_lt.mpr (h x hx)
  separates x hx y hy := by
    rw [mem_filter_univ] at hx
    rw [mem_compl, mem_filter_univ, not_lt] at hy
    have hyL := ZMod.val_lt y.1
    have h1 : cyc (x.1 - y.1) = min (y.1.val - x.1.val) (L - (y.1.val - x.1.val)) := by
      rw [cyc_sub_comm, cyc_eq_min, ZMod.val_sub (by omega)]
    have h2 : cyc (x.1 - (w : ZMod L)) ≤ w - x.1.val := by
      have h3 : ((w : ℕ) : ZMod L).val = w := ZMod.val_natCast_of_lt hw
      rw [cyc_sub_comm]
      refine (cyc_le_val _).trans ?_
      rw [ZMod.val_sub (by omega), h3]
    have h3 : cyc (x.1 - 0) ≤ x.1.val := by rw [sub_zero]; exact cyc_le_val _
    have h0 : cyc (x.2 - x.2) = 0 := by rw [sub_self]; exact cyc_eq_zero.mpr rfl
    have h4 := Site.cyc_fst_le x y
    rcases le_total (y.1.val - x.1.val) (L - (y.1.val - x.1.val)) with h5 | h5
    · refine ⟨((w : ZMod L), x.2), (mem_filter_univ _).mpr (Or.inr rfl), ?_⟩
      rw [Site.dist, h0]
      rw [min_eq_left h5] at h1
      dsimp only
      omega
    · refine ⟨((0 : ZMod L), x.2), (mem_filter_univ _).mpr (Or.inl rfl), ?_⟩
      rw [Site.dist, h0]
      rw [min_eq_right h5] at h1
      dsimp only
      omega
  length W d hd := by
    refine ((inBalls_column 0 hs hd).union (inBalls_column (w : ZMod L) hs hd)).mono (fun x hx => ?_)
      (by omega) le_rfl
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    rw [mem_filter_univ] at h1
    exact h1.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨h2, h⟩))
      fun h => mem_union_right _ (mem_filter.mpr ⟨h2, h⟩)
  left x hx := (mem_filter_univ x).mpr (hA x hx)
  right x hx := by
    rw [mem_compl, mem_filter_univ]
    exact not_lt.mpr (hC x hx)
  margin z hz y hy := by
    rw [mem_filter_univ] at hz
    refine lt_of_lt_of_le ?_ (Site.cyc_fst_le z y)
    rw [cyc_sub_comm]
    rcases hz with h | h
    · rw [h, sub_zero]; exact (hm y hy).1
    · rw [h]; exact (hm y hy).2

/-- The scale is larger than `1000 (r₀ + 1)`. -/
theorem le_of_log {r₀ s : ℕ} {C b : ℝ} (hb : 0 ≤ b) (hC : Real.log (1000 * (r₀ + 1) : ℕ) + 1 ≤ C)
    (h : C * (1 + b) ≤ Real.log s) : 0 < s ∧ 1000 * (r₀ + 1) ≤ s := by
  have h0 : 0 ≤ Real.log (1000 * (r₀ + 1) : ℕ) := Real.log_natCast_nonneg _
  have h1 : Real.log (1000 * (r₀ + 1) : ℕ) + 1 ≤ Real.log s := by nlinarith
  have hs : 0 < s := by
    by_contra h2
    have h3 : s = 0 := by omega
    rw [h3, Nat.cast_zero, Real.log_zero] at h1
    linarith
  refine ⟨hs, ?_⟩
  have h2 : ((1000 * (r₀ + 1) : ℕ) : ℝ) < s :=
    (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hs)).mp (by linarith)
  exact_mod_cast h2.le

/-- **The scales of Eq. (244).** For `log m ≤ s^{1/20}` every fixed power of `m` is at most `exp (s^{1/3})`,
and `exp (-s^{1/3})` is smaller than every inverse power of `m`, up to a constant. -/
theorem exists_poly_scale (a : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {s m : ℕ}, 0 < s → C₀ ≤ Real.log s → 1 ≤ m →
    Real.log m ≤ (s : ℝ) ^ (1 / 20 : ℝ) → (m : ℝ) ^ a ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) ∧
      ∀ p : ℕ, Real.exp (-(1 * (s : ℝ) ^ (1 / 3 : ℝ))) ≤ Real.exp ((p : ℝ) ^ 2) / (m : ℝ) ^ p := by
  refine ⟨20 * a + 1, by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
                         linarith, fun {s m} hs hC hm hlog => ?_⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set z := (s : ℝ) ^ (1 / 20 : ℝ) with hz
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hy
  have hz1 : 1 ≤ z := Real.one_le_rpow hs1 (by norm_num)
  have hzy : z * z ≤ y := by
    have h1 : z * z = (s : ℝ) ^ (1 / 10 : ℝ) := by
      rw [hz, ← Real.rpow_add hs0]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hza : (a : ℝ) ≤ z := by
    have h1 : z = Real.exp (Real.log s / 20) := by
      rw [hz, Real.rpow_def_of_pos hs0]; congr 1; ring
    have h2 := Real.add_one_le_exp (Real.log s / 20)
    rw [← h1] at h2
    linarith
  have hpow : ∀ k : ℕ, (m : ℝ) ^ k ≤ Real.exp (k * z) := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hm0.le ((Real.log_le_iff_le_exp hm0).mp hlog) k
  refine ⟨(hpow a).trans (Real.exp_le_exp.mpr ?_), fun p => ?_⟩
  · exact (mul_le_mul_of_nonneg_right hza (by linarith)).trans hzy
  · rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(1 * y)) * (m : ℝ) ^ p ≤ Real.exp (-(1 * y)) * Real.exp (p * z) :=
          mul_le_mul_of_nonneg_left (hpow p) (Real.exp_pos _).le
      _ = Real.exp (-(1 * y) + p * z) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_self_nonneg ((p : ℝ) - z), mul_self_nonneg (p : ℝ)])

end BufferRecovery

/-! ### Main results -/

open BufferRecovery

/-- **Lemma 19 (uniform recovery across a wide buffer).** For every `r` there is a constant `C₀`, which
depends only on `r`, on the range `r₀` and on the fixed numbers `M`, `n`, `h` of the geometry, such that the
following holds for `log s ≥ C₀ (1 + b)`. If the volume and the norms of the terms are at most `exp (s^{1/3})`
and the buffer is wide, the conclusion of Lemma 19 holds with the error `exp (-r s^{1/3})`. The large terms on
both sides are arbitrary. -/
theorem exists_uniform_recovery (r₀ M n h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
      {P : CoreHam L q r₀ b I} {G : Scales L r₀} {Λ A Q : Finset (Site L)} {tip region : J → Finset (Site L)},
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → P.normSum ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      WideBuffer P G n h Λ tip region A Q →
      UniformRecovery P.total A Q (Real.exp (-(r * (G.s : ℝ) ^ (1 / 3 : ℝ)))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_reference r₀ M n h hh (r := 2 * r + 2) (by linarith)
  obtain ⟨C₂, hC₂, k₂⟩ := exists_stationary_scalars hr
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro L q _ _ b I _ J _ P G Λ A Q tip region hM hlog hsize hvol hW
  have hb := WeightedEvolution.strength_nonneg P.H
  have hs0 := G.s_pos
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast hs0
  obtain ⟨hl1, -, -, hl2⟩ := split_const hC₁ hC₂ hb hlog
  obtain ⟨τ, hτ, htr, h1, h2⟩ := k₁ hM hl1 hsize hvol hW
  have hAQ := hW.subset_left.trans hW.subset_right
  obtain ⟨-, V, hV, h3⟩ := h2 univ A (fun _ _ _ => subset_univ _) (fun _ _ => subset_univ _) hAQ
    subset_union_left
  set y := (G.s : ℝ) ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hq := Real.log_natCast_nonneg q
  have ha0 : 0 ≤ 1 + 2 * (#A : ℝ) * Real.log q := by positivity
  have ha : 1 + 2 * (#A : ℝ) * Real.log q ≤ 2 * Real.exp y := by
    have h4 : (#A : ℝ) ≤ Fintype.card (Site L) := by exact_mod_cast card_le_univ A
    have h5 : (1 : ℝ) ≤ Fintype.card (Site L) := by exact_mod_cast Fintype.card_pos
    have h6 : (#A : ℝ) * Real.log q ≤ Fintype.card (Site L) * Real.log q := mul_le_mul_of_nonneg_right h4 hq
    nlinarith
  have h4 := k₂ hs0 hl2 ha0 ha
  exact uniformRecovery_of_reference hAQ P.total_isHermitian hτ htr h1 hV h3 h4.2
    (Real.exp_le_exp.mpr (by nlinarith)) h4.1

/-- **Corollary 2 (compatible pressure across a wide buffer).** The regions `A`, `B`, `C` are disjoint. The
Hamiltonian `K_AB` acts on `A` and on a part `B₀` of `B`, and `K_BC` is the sum of ordinary and large terms on
`B ∪ C`. Suppose that `B₀` is separated from `C` in `B ∪ C` as in Lemma 19. Then for all trials `X` on `A ∪ B`
and `Y` on `B ∪ C` with the same reduction to `B`,
`S(X) + S(Y) - S(X_B) - Tr K_AB X - Tr K_BC Y ≤ P(K_AB + K_BC) + exp (-r s^{1/3})`, Eq. (282). -/
theorem exists_compatible_pressure (r₀ M n h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
      {P : CoreHam L q r₀ b I} {G : Scales L r₀} {Λ A B B₀ C : Finset (Site L)}
      {tip region : J → Finset (Site L)}, G.M = M → C₀ * (1 + b) ≤ Real.log G.s →
      P.normSum ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      Disjoint A B → Disjoint A C → Disjoint B C → ∀ hB₀ : B₀ ⊆ B,
      (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ B ∪ C) → (∀ i, P.big i ≠ 0 → P.core i ⊆ B ∪ C) →
      WideBuffer P G n h Λ tip region B₀ Cᶜ → ∀ {KAB : Op (A ∪ B₀ : Finset (Site L)) q}, KAB.IsHermitian →
      ‖KAB‖ ≤ Real.exp ((G.s : ℝ) ^ (1 / 3 : ℝ)) →
      CompatiblePressure (R := fun _ : Site L => Fin q)
        (placeSub (R := fun _ : Site L => Fin q) (union_subset_union_right hB₀ : A ∪ B₀ ⊆ A ∪ B) KAB)
        (restrict (B ∪ C) P.total) (Real.exp (-(r * (G.s : ℝ) ^ (1 / 3 : ℝ)))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_reference r₀ M n h hh hr
  obtain ⟨C₂, hC₂, k₂⟩ := exists_scale (r + 4) (by linarith)
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro L q _ _ b I _ J _ P G Λ A B B₀ C tip region hM hlog hsize hvol hAB hAC hBC hB₀ hX hX' hW KAB hK hKn
  have hb := WeightedEvolution.strength_nonneg P.H
  have hs0 := G.s_pos
  obtain ⟨hl1, -, -, hl2⟩ := split_const hC₁ hC₂ hb hlog
  obtain ⟨hy, y3, hys⟩ := k₂ hs0 hl2
  obtain ⟨τ, hτ, htr, h1, h2⟩ := k₁ hM hl1 hsize hvol hW
  obtain ⟨hs, V, hV, h3⟩ := h2 (B ∪ C) (B₀ ∪ (B ∪ C)ᶜ) hX hX' (fun x hx => by
    rw [mem_compl]
    intro hxC
    rcases mem_union.mp hx with h4 | h4
    · exact disjoint_left.mp hBC (hB₀ h4) hxC
    · exact mem_compl.mp h4 (mem_union_right _ hxC)) Subset.rfl
  have hsT := CoreHam.supportedOn_total hX hX'
  have hQ : Cᶜ = ((B ∪ C) \ (A ∪ B))ᶜ := by
    congr 1
    ext x
    simp only [mem_sdiff, mem_union, not_or]
    constructor
    · exact fun h4 => ⟨Or.inr h4, disjoint_right.mp hAC h4, disjoint_right.mp hBC h4⟩
    · rintro ⟨h4 | h4, -, h5⟩
      exacts [absurd h4 h5, h4]
  have h4 := compatiblePressure_of_recovery (U := A ∪ B) (C := B ∪ C) (P := A ∪ B₀) (K₁ := KAB)
    (Kc := restrict (B ∪ C) P.total) (ε₀ := Real.exp (-(G.s : ℝ))) hQ
    (sdiff_subset : Cᶜ \ (B₀ ∪ (B ∪ C)ᶜ) ⊆ Cᶜ) (by
      refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 ?_
      rcases mem_union.mp hx with h5 | h5
      · refine mem_union_right _ (mem_compl.mpr fun h6 => ?_)
        rcases mem_union.mp h6 with h7 | h7
        exacts [disjoint_left.mp hAB h5 h7, disjoint_left.mp hAC h5 h7]
      · exact mem_union_left _ h5) hτ htr hs (union_subset_union_right hB₀) hK
      (restrict_isHermitian _ P.total_isHermitian) (by rw [place_restrict hsT]; exact h1) hV h3
  refine h4.mono ?_
  set y := (G.s : ℝ) ^ (1 / 3 : ℝ) with hydef
  have hy0 : 0 ≤ y := by linarith
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast hs0
  have he : 4 ≤ Real.exp y := by nlinarith
  set t := Real.exp (-(r * y)) with ht
  have b1 : Real.exp (-((r + 2) * y)) * ‖KAB‖ ≤ t / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (-((r + 2) * y)) * ‖KAB‖ * 4
        ≤ Real.exp (-((r + 2) * y)) * Real.exp y * Real.exp y := by gcongr
      _ = Real.exp (-((r + 2) * y) + y + y) := by rw [Real.exp_add, Real.exp_add]
      _ = t := by rw [ht]; congr 1; ring
  have b2 : Real.exp (-(G.s : ℝ)) ≤ t / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (-(G.s : ℝ)) * 4 ≤ Real.exp (-(G.s : ℝ)) * Real.exp y := by gcongr
      _ = Real.exp (-(G.s : ℝ) + y) := by rw [Real.exp_add]
      _ ≤ t := by
        refine Real.exp_le_exp.mpr ?_
        rw [← y3]
        have h5 : (r + 4) * y ≤ y * y := mul_le_mul_of_nonneg_right hy hy0
        have h6 : y * y * 1 ≤ y * y * y := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
  linarith

/-- **Lemma 19 for closed ordinary lines.** The constant `C₀` depends only on `r`, on the range `r₀` and on
the number `n` that measures the length of the lines. The buffer is `B = Cᶜ \ A`. -/
theorem exists_uniform_recovery_closed (r₀ n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {P : CoreHam L q r₀ b I} {s : ℕ}
      {Λ Γ A C : Finset (Site L)}, C₀ * (1 + b) ≤ Real.log s → s ≤ L →
      P.normSum ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      ClosedLines P s n Λ Γ A C →
      UniformRecovery P.total A Cᶜ (Real.exp (-(r * (s : ℝ) ^ (1 / 3 : ℝ)))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_uniform_recovery r₀ 10000 (closedCells n) 1 le_rfl hr
  have h0 : 0 ≤ Real.log (1000 * (r₀ + 1) : ℕ) := Real.log_natCast_nonneg _
  refine ⟨C₁ + (Real.log (1000 * (r₀ + 1) : ℕ) + 1), by linarith, ?_⟩
  intro L q _ _ b I _ P s Λ Γ A C hlog hsL hsize hvol h
  have hb := WeightedEvolution.strength_nonneg P.H
  obtain ⟨hl1, -, -, -⟩ := split_const hC₁ (by linarith) hb hlog
  obtain ⟨-, hs⟩ := le_of_log (C := C₁ + (Real.log (1000 * (r₀ + 1) : ℕ) + 1)) hb (by linarith) hlog
  obtain ⟨G, hM, rfl, hW⟩ := h.exists_wideBuffer hs hsL
  exact k₁ hM hl1 hsize hvol hW

/-- **Corollary 2 for closed ordinary lines** through `B ∪ C`. They separate `B₀` from `C`. -/
theorem exists_compatible_pressure_closed (r₀ n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {P : CoreHam L q r₀ b I} {s : ℕ}
      {Λ Γ A B B₀ C : Finset (Site L)}, C₀ * (1 + b) ≤ Real.log s → s ≤ L →
      P.normSum ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      Disjoint A B → Disjoint A C → Disjoint B C → ∀ hB₀ : B₀ ⊆ B,
      (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ B ∪ C) → (∀ i, P.big i ≠ 0 → P.core i ⊆ B ∪ C) →
      ClosedLines P s n Λ Γ B₀ C → ∀ {KAB : Op (A ∪ B₀ : Finset (Site L)) q}, KAB.IsHermitian →
      ‖KAB‖ ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      CompatiblePressure (R := fun _ : Site L => Fin q)
        (placeSub (R := fun _ : Site L => Fin q) (union_subset_union_right hB₀ : A ∪ B₀ ⊆ A ∪ B) KAB)
        (restrict (B ∪ C) P.total) (Real.exp (-(r * (s : ℝ) ^ (1 / 3 : ℝ)))) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_compatible_pressure r₀ 10000 (closedCells n) 1 le_rfl hr
  have h0 : 0 ≤ Real.log (1000 * (r₀ + 1) : ℕ) := Real.log_natCast_nonneg _
  refine ⟨C₁ + (Real.log (1000 * (r₀ + 1) : ℕ) + 1), by linarith, ?_⟩
  intro L q _ _ b I _ P s Λ Γ A B B₀ C hlog hsL hsize hvol hAB hAC hBC hB₀ hX hX' h KAB hK hKn
  have hb := WeightedEvolution.strength_nonneg P.H
  obtain ⟨hl1, -, -, -⟩ := split_const hC₁ (by linarith) hb hlog
  obtain ⟨-, hs⟩ := le_of_log (C := C₁ + (Real.log (1000 * (r₀ + 1) : ℕ) + 1)) hb (by linarith) hlog
  obtain ⟨G, hM, rfl, hW⟩ := h.exists_wideBuffer hs hsL
  exact k₁ hM hl1 hsize hvol hAB hAC hBC hB₀ hX hX' hW hK hKn

/-- **Lemma 19 in the form of the paper.** The scales satisfy Eq. (244): `log s ≥ C₀ (1 + b)` with a
sufficiently large fixed `C₀`, and `log m ≤ s^{1/20}`. The volume and the norms of the terms are polynomial in
`m`, with a fixed exponent `a`. Then for every fixed `p` the errors are at most `C_p m^{-p}`. -/
theorem exists_uniform_recovery_poly (r₀ M n h a : ℕ) (hh : 1 ≤ h) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
    ∀ {L q m : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
      {P : CoreHam L q r₀ b I} {G : Scales L r₀} {Λ A Q : Finset (Site L)} {tip region : J → Finset (Site L)},
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → 1 ≤ m → Real.log m ≤ (G.s : ℝ) ^ (1 / 20 : ℝ) →
      P.normSum ≤ (m : ℝ) ^ a → (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ (m : ℝ) ^ a →
      WideBuffer P G n h Λ tip region A Q → UniformRecovery P.total A Q (Cp / (m : ℝ) ^ p) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_uniform_recovery r₀ M n h hh zero_le_one
  obtain ⟨C₂, hC₂, k₂⟩ := exists_poly_scale a
  refine ⟨C₁ + C₂, by linarith, fun p => ⟨Real.exp ((p : ℝ) ^ 2), Real.exp_pos _, ?_⟩⟩
  intro L q m _ _ b I _ J _ P G Λ A Q tip region hM hlog hm hlm hsize hvol hW
  have hb := WeightedEvolution.strength_nonneg P.H
  obtain ⟨hl1, -, -, hl2⟩ := split_const hC₁ hC₂ hb hlog
  obtain ⟨h1, h2⟩ := k₂ G.s_pos hl2 hm hlm
  exact (k₁ hM hl1 (hsize.trans h1) (hvol.trans h1) hW).mono (h2 p)

/-- **Corollary 2 in the form of the paper**, with the scales of Eq. (244), see
`exists_uniform_recovery_poly`. The norm of `K_AB` is polynomial in `m` as well. -/
theorem exists_compatible_pressure_poly (r₀ M n h a : ℕ) (hh : 1 ≤ h) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
    ∀ {L q m : ℕ} [NeZero L] [NeZero q] {b : ℝ} {I : Type*} [Fintype I] {J : Type*} [Fintype J]
      {P : CoreHam L q r₀ b I} {G : Scales L r₀} {Λ A B B₀ C : Finset (Site L)}
      {tip region : J → Finset (Site L)},
      G.M = M → C₀ * (1 + b) ≤ Real.log G.s → 1 ≤ m → Real.log m ≤ (G.s : ℝ) ^ (1 / 20 : ℝ) →
      P.normSum ≤ (m : ℝ) ^ a → (Fintype.card (Site L) : ℝ) * (1 + Real.log q) ≤ (m : ℝ) ^ a →
      Disjoint A B → Disjoint A C → Disjoint B C → ∀ hB₀ : B₀ ⊆ B,
      (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ B ∪ C) → (∀ i, P.big i ≠ 0 → P.core i ⊆ B ∪ C) →
      WideBuffer P G n h Λ tip region B₀ Cᶜ → ∀ {KAB : Op (A ∪ B₀ : Finset (Site L)) q}, KAB.IsHermitian →
      ‖KAB‖ ≤ (m : ℝ) ^ a →
      CompatiblePressure (R := fun _ : Site L => Fin q)
        (placeSub (R := fun _ : Site L => Fin q) (union_subset_union_right hB₀ : A ∪ B₀ ⊆ A ∪ B) KAB)
        (restrict (B ∪ C) P.total) (Cp / (m : ℝ) ^ p) := by
  obtain ⟨C₁, hC₁, k₁⟩ := exists_compatible_pressure r₀ M n h hh zero_le_one
  obtain ⟨C₂, hC₂, k₂⟩ := exists_poly_scale a
  refine ⟨C₁ + C₂, by linarith, fun p => ⟨Real.exp ((p : ℝ) ^ 2), Real.exp_pos _, ?_⟩⟩
  intro L q m _ _ b I _ J _ P G Λ A B B₀ C tip region hM hlog hm hlm hsize hvol hAB hAC hBC hB₀ hX hX' hW KAB
    hK hKn
  have hb := WeightedEvolution.strength_nonneg P.H
  obtain ⟨hl1, -, -, hl2⟩ := split_const hC₁ hC₂ hb hlog
  obtain ⟨h1, h2⟩ := k₂ G.s_pos hl2 hm hlm
  exact (k₁ hM hl1 (hsize.trans h1) (hvol.trans h1) hAB hAC hBC hB₀ hX hX' hW hK (hKn.trans h1)).mono (h2 p)

end GibbsDepth
