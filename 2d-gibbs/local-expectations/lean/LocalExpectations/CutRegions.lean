import LocalExpectations.BoundaryCost

/-!
# Regions, their walls, and labels that are almost independent

The definitions that the proof of Lemma 6 with an explicit temperature dependence shares between its parts.

* `wall Ω r` is the set of the sites within distance `r` of the other side of the region `Ω`.
* `AlmostIndependent π B X Y w`: fix the letters off `B`, and sum over the letters on `B` that are neither in
  `X` nor in `Y`. The letters on `X` and on `Y` are then independent up to the factor `e^w`.
* `RegionCuts` is the interface between the two halves of the proof. The first half (`CutWeights`) cuts the
  thermal amplitude at the boundary of a region and proves `RegionCuts` for the labels of the measurement.
  The second half (`BoxRecursion`) is purely classical. It chooses the regions as in Figure 3 of the paper and
  derives the bound for all boxes by recursion.
-/

noncomputable section
open Finset GibbsDepth

namespace LocalExpectations

/-! ### Walls -/

section Wall
variable {L : ℕ} [NeZero L] {Ω Ω' : Finset (Site L)} {x : Site L} {r r' : ℕ}

/-- The sites within distance `r` of the other side of `Ω`. -/
def wall (Ω : Finset (Site L)) (r : ℕ) : Finset (Site L) :=
  {x | ∃ y, (x ∈ Ω ↔ y ∉ Ω) ∧ Site.dist x y ≤ r}

theorem mem_wall : x ∈ wall Ω r ↔ ∃ y, (x ∈ Ω ↔ y ∉ Ω) ∧ Site.dist x y ≤ r := mem_filter_univ x

/-- A wall in a symmetric form: both sides are near. -/
theorem mem_wall_iff : x ∈ wall Ω r ↔ (∃ y ∈ Ω, Site.dist x y ≤ r) ∧ ∃ y ∉ Ω, Site.dist x y ≤ r := by
  have h0 : Site.dist x x ≤ r := by rw [Site.dist_self]; exact Nat.zero_le r
  rw [mem_wall]
  constructor
  · rintro ⟨y, hy, hd⟩
    by_cases hx : x ∈ Ω
    · exact ⟨⟨x, hx, h0⟩, y, hy.mp hx, hd⟩
    · exact ⟨⟨y, not_not.mp fun h => hx (hy.mpr h), hd⟩, x, hx, h0⟩
  · rintro ⟨⟨y, hy, hd⟩, y', hy', hd'⟩
    by_cases hx : x ∈ Ω
    · exact ⟨y', iff_of_true hx hy', hd'⟩
    · exact ⟨y, iff_of_false hx fun h => h hy, hd⟩

theorem wall_mono (h : r ≤ r') : wall Ω r ⊆ wall Ω r' := fun _ hx => by
  obtain ⟨y, hy, hd⟩ := mem_wall.mp hx
  exact mem_wall.mpr ⟨y, hy, hd.trans h⟩

theorem wall_compl : wall Ωᶜ r = wall Ω r := by
  ext x
  rw [mem_wall, mem_wall]
  refine exists_congr fun y => and_congr_left fun _ => ?_
  rw [mem_compl, mem_compl, not_not]
  tauto

/-- The sites near a wall belong to a thicker wall. -/
theorem mem_wall_of_dist {y : Site L} (hy : y ∈ wall Ω r) (h : Site.dist x y ≤ r') : x ∈ wall Ω (r' + r) := by
  obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := mem_wall_iff.mp hy
  exact mem_wall_iff.mpr ⟨⟨u, hu, (Site.dist_triangle x y u).trans (Nat.add_le_add h h1)⟩,
    v, hv, (Site.dist_triangle x y v).trans (Nat.add_le_add h h2)⟩

/-- The wall of a slightly larger region. -/
theorem wall_subset_of_near (h : Ω ⊆ Ω') (h' : ∀ x ∈ Ω', ∃ y ∈ Ω, Site.dist x y ≤ r') :
    wall Ω' r ⊆ wall Ω (r + r') := fun x hx => by
  obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := mem_wall_iff.mp hx
  obtain ⟨u', hu', h3⟩ := h' u hu
  exact mem_wall_iff.mpr ⟨⟨u', hu', (Site.dist_triangle x u u').trans (Nat.add_le_add h1 h3)⟩,
    v, fun hv' => hv (h hv'), h2.trans (Nat.le_add_right _ _)⟩

/-- The sites that a slightly larger region adds lie in the wall. -/
theorem sdiff_subset_wall (h' : ∀ x ∈ Ω', ∃ y ∈ Ω, Site.dist x y ≤ r) : Ω' \ Ω ⊆ wall Ω r := fun x hx => by
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
  obtain ⟨y, hy, hd⟩ := h' x h1
  exact mem_wall.mpr ⟨y, iff_of_false h2 fun h => h hy, hd⟩

end Wall

/-! ### Almost independent sets of labels -/

section Law
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The sum of the weights over all letters on `B`, for given letters off `B`. -/
def blockSum (π : (I → 𝒜) → ℝ) (B : Finset I) (z : I → 𝒜) : ℝ := ∑ y ∈ fiber B z, π y

/-- **Almost independent parts.** Fix the letters off `B` and sum over the letters on `B` that are neither in
`X` nor in `Y`. The law `ν` of the letters on `X` and on `Y` satisfies `ν (x, y) ≥ e^{-w} ν (x) ν (y)`. -/
def AlmostIndependent (π : (I → 𝒜) → ℝ) (B X Y : Finset I) (w : ℝ) : Prop :=
  ∀ z, blockSum π (B \ X) z * blockSum π (B \ Y) z ≤
    Real.exp w * (blockSum π (B \ (X ∪ Y)) z * blockSum π B z)

end Law

/-! ### The interface -/

section Cuts
variable {L : ℕ} [NeZero L] {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- The labels at the sites of `S`. -/
def labelsAt (pos : I → Site L) (S : Finset (Site L)) : Finset I := {i | pos i ∈ S}

omit [NeZero L] [DecidableEq I] in
theorem mem_labelsAt {pos : I → Site L} {S : Finset (Site L)} {i : I} : i ∈ labelsAt pos S ↔ pos i ∈ S :=
  mem_filter_univ i

/-- **The labels on the two sides of every region are almost independent.** Let `Ω` be a box, also a full
circle in one or both directions, and let `S` be any set of sites. Fix the labels off `S`, and sum over the
labels in `S` within distance `h` of the other side of `Ω`. The other labels in `S ∩ Ω` and in `S \ Ω` are
independent up to a factor. Its logarithm has three parts:
* the cost `A (n₁ + n₂) + E` of the cut of the thermal amplitude at the boundary of `Ω`,
* the cost `T` for every site off `S` that lies near `S` and near the boundary of `Ω`,
* the influence of the labels farther than `h` from `S`. -/
def RegionCuts (pos : I → Site L) (π : (I → 𝒜) → ℝ) (h : ℕ) (A E T C₁ C : ℝ) : Prop :=
  ∀ (S : Finset (Site L)) (a b : ZMod L) (n₁ n₂ : ℕ), 1 ≤ n₁ → n₁ ≤ L → 1 ≤ n₂ → n₂ ≤ L →
    AlmostIndependent π (labelsAt pos S) (labelsAt pos ((S ∩ box a b n₁ n₂) \ wall (box a b n₁ n₂) h))
      (labelsAt pos ((S \ box a b n₁ n₂) \ wall (box a b n₁ n₂) h))
      (A * (n₁ + n₂) + E + T * #{x ∈ wall (box a b n₁ n₂) h | x ∉ S ∧ ∃ y ∈ S, Site.dist x y ≤ h} +
        ∑ i ∈ labelsAt pos S, ∑ j with ∀ y ∈ S, h < Site.dist (pos j) y,
          C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C)))

end Cuts
end LocalExpectations
