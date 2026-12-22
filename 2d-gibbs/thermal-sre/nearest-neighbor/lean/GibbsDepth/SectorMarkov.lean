import GibbsDepth.CorridorMarkov

/-!
# Markov bounds for a ring with many sectors (Section 15.4 with Lemma 22)

The holes of the first squares divide the main ring into sectors. The level lines of a sector run from one
hole to the next one, and they pass through openings of both holes. They divide the sector into chambers. The
chambers are numbered from the outside to the inside. In the middle chambers different sectors are far from
each other, because the holes are between them. Outside of the ring and in its interior the sectors touch, and
there the terms are arbitrary. For example, they contain the pressure corrections `B^±` and the terms of
unsuccessful trials.

This file generalizes `GibbsDepth/CorridorMarkov.lean`. The numbers of coarse chambers and the lines of a
coarse cut are taken from there, for each sector separately.

## Main results

* `SectorTerms`: the hypotheses on the terms, the sectors, the chambers, and the clearance at the lines.
* `SectorTerms.bufferInfo_le`: suppose that in every sector the sites of `N` are separated by at least
  `10 d³²` chambers from the sites outside `N'`. Suppose also that `N` contains all outer chambers or that
  `N'` contains none of them, and the same for the inner chambers. Then
  `I(N : N'ᶜ | N' \ N) ≤ C exp (-d⁵ / 2)` in the Gibbs state. The constant `C = corridorConst q κ r₀ C₀ C₁`
  does not depend on the number of sectors.
* `SectorTerms.compatiblePressure`: the pressure estimate (311) with the same error.
* `SectorTerms.addFree`: an arbitrary operator on the outer or on the inner chambers can be added to the
  terms.
* `SectorTerms.stripSystem`: the system of strips for which Lemma 22 is used.
* `SectorMarkov.card_lines_le`: a criterion for neighboring chambers, if the chambers are given by lines with
  bounded slopes.

## The proof

Let `p i` be the set of the chambers of `N` in the sector `i`, and let `p' i` be the set of the chambers near
them. The belt between the two regions lies in the middle chambers. A strip is the part of the belt in one
sector and in one gap of `p i`. A term that meets the middle chambers lies in one sector, and in one chamber
or in two neighboring chambers. So no term meets two strips or both ends, and a coarse cut of a strip has at
most two lines, as for a corridor.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Reg

/-! ### The terms of a ring with many sectors -/

/-- **The Hamiltonian of a ring with many sectors.** The site `x` lies in the sector `sec x` and in the
chamber `ch x`. The chambers are numbered from the outside to the inside: the outer chambers have the numbers
`c < lo`, the middle chambers the numbers `lo ≤ c < hi`, and the inner chambers the numbers `c ≥ hi`.

* `near`: two sites at a distance less than `u` lie in one sector and in equal or neighboring chambers, unless
  both of them lie in outer chambers or both of them lie in inner chambers. So the sectors may touch outside
  of the middle.
* The ordinary terms act on at most `κ` sites with distance at most `r₀` from each other, and they have total
  norm at most `b` at every site.
* Every other term is large. It is an arbitrary Hermitian operator on outer chambers, or on inner chambers, or
  on sites of `core` in one chamber of one sector, for example the field of an arc of a first square.
* `clear` is the clearance at the lines between middle chambers: the ordinary terms in one sector that cross
  one line at a distance of at most `l` from the core have total norm at most `C₁ b (l + w)`. -/
structure SectorTerms {V 𝒥 : Type} {ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq 𝒥] {q : ℕ}
    (D : Finset V) (dst : V → V → ℕ) (sec : V → 𝒥) (ch : V → ℕ) (lo hi : ℕ) (E : Finset ι) (k : ι → Op V q)
    (Sp : ι → Finset V) (ord : ι → Prop) [DecidablePred ord] (core : Finset V) (κ r₀ u : ℕ) (b w C₁ : ℝ) :
    Prop extends OrdinaryTerms dst E k Sp ord κ r₀ b where
  dist_self : ∀ x, dst x x = 0
  inside : ∀ e ∈ E, Sp e ⊆ D
  near : ∀ x ∈ D, ∀ y ∈ D, dst x y < u → (ch x < lo ∧ ch y < lo) ∨ (hi ≤ ch x ∧ hi ≤ ch y) ∨
    (sec x = sec y ∧ ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1)
  large : ∀ e ∈ E, ¬ ord e → (∀ x ∈ Sp e, ch x < lo) ∨ (∀ x ∈ Sp e, hi ≤ ch x) ∨
    (Sp e ⊆ core ∧ ∀ x ∈ Sp e, ∀ y ∈ Sp e, sec x = sec y ∧ ch x = ch y)
  clear : ∀ (i : 𝒥) (j l : ℕ), lo ≤ j → j + 1 < hi → l < u →
    ∑ e ∈ E with ord e ∧ (∀ x ∈ Sp e, sec x = i) ∧ (∃ x ∈ Sp e, ch x = j) ∧ (∃ x ∈ Sp e, ch x = j + 1) ∧
      ∃ x ∈ Sp e, ∃ y ∈ core, dst x y ≤ l, ‖k e‖ ≤ C₁ * b * (l + w)

namespace SectorMarkov
open CorridorMarkov hiding Exceptional region strip mem_region mem_strip

/-! ### Regions, strips and exceptional terms -/

section Regions
variable {V 𝒥 ι I : Type*}

/-- The exceptional crossing terms are those close to the core. The distance is `H r₀` for the further cuts,
and `h r₀` for the reserve cut. -/
def Exceptional (dst : V → V → ℕ) (core : Finset V) (Sp : ι → Finset V) (B : I → Finset V) (cc : V → ℕ)
    (m h H r₀ : ℕ) (e : ι) : Prop :=
  (∃ i, ∃ j < m, ManyStrips.CrossesCut Sp (B i) cc j e ∧ NearCore dst core Sp (H * r₀) e) ∨
    ∃ i, ManyStrips.CrossesCut Sp (B i) cc (m + 1) e ∧ NearCore dst core Sp (h * r₀) e

/-- The number of the coarse chamber of a site, in its sector. -/
def coarseAt (sec : V → 𝒥) (ch : V → ℕ) (p : 𝒥 → ℕ → Prop) (m : ℕ) (x : V) : ℕ :=
  coarse (p (sec x)) m (ch x)

variable [Fintype V] {sec : V → 𝒥} {ch : V → ℕ} {p p' : 𝒥 → ℕ → Prop} {s t : 𝒥 × ℕ} {x : V}

open Classical in
/-- The sites in the chambers `p i` of the sectors `i`. -/
def region (sec : V → 𝒥) (ch : V → ℕ) (p : 𝒥 → ℕ → Prop) : Finset V := {x | p (sec x) (ch x)}

open Classical in
/-- The part of the belt between the regions of `p` and `p'` that lies in the sector `s.1`, and in the gap
`s.2` of the set `p s.1` of chambers. -/
def strip (sec : V → 𝒥) (ch : V → ℕ) (p p' : 𝒥 → ℕ → Prop) (s : 𝒥 × ℕ) : Finset V :=
  {x | sec x = s.1 ∧ p' s.1 (ch x) ∧ ¬ p s.1 (ch x) ∧ gapIndex (p s.1) (ch x) = s.2}

@[simp] theorem mem_region : x ∈ region sec ch p ↔ p (sec x) (ch x) := by simp [region]

@[simp] theorem mem_strip : x ∈ strip sec ch p p' s ↔
    sec x = s.1 ∧ p' s.1 (ch x) ∧ ¬ p s.1 (ch x) ∧ gapIndex (p s.1) (ch x) = s.2 := by simp [strip]

/-- The strips are disjoint from the left end. -/
theorem disjoint_strip_left : Disjoint (strip sec ch p p' s) (region sec ch p) :=
  Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨h1, -, h2, -⟩ := mem_strip.mp hx
    have h3 := mem_region.mp hx'
    rw [h1] at h3
    exact h2 h3

/-- The strips are disjoint from the right end. -/
theorem disjoint_strip_right [DecidableEq V] : Disjoint (strip sec ch p p' s) (region sec ch p')ᶜ :=
  Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨h1, h2, -⟩ := mem_strip.mp hx
    rw [mem_compl, mem_region, h1] at hx'
    exact hx' h2

/-- Different strips are disjoint. -/
theorem disjoint_strips (hst : s ≠ t) : Disjoint (strip sec ch p p' s) (strip sec ch p p' t) :=
  Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨h1, -, -, h2⟩ := mem_strip.mp hx
    obtain ⟨h3, -, -, h4⟩ := mem_strip.mp hx'
    have h5 : s.1 = t.1 := h1.symm.trans h3
    rw [h5] at h2
    exact hst (Prod.ext h5 (h2.symm.trans h4))

/-- The ends and the strips cover all sites. -/
theorem region_or_strip [DecidableEq V] (p p' : 𝒥 → ℕ → Prop) (x : V) :
    x ∈ region sec ch p ∨ x ∈ (region sec ch p')ᶜ ∨ ∃ s, x ∈ strip sec ch p p' s := by
  by_cases h1 : p (sec x) (ch x)
  · exact Or.inl (mem_region.mpr h1)
  by_cases h2 : p' (sec x) (ch x)
  · exact Or.inr (Or.inr ⟨(sec x, gapIndex (p (sec x)) (ch x)), mem_strip.mpr ⟨rfl, h2, h1, rfl⟩⟩)
  · exact Or.inr (Or.inl (mem_compl.mpr fun h3 => h2 (mem_region.mp h3)))

/-- **A belt in the middle chambers.** In every sector `i` the chambers outside `p' i` have distance more than
`2 m + 6` from the chambers in `p i`. The region of `p` contains all outer chambers, or the region of `p'`
contains none of them, and the same holds for the inner chambers. -/
structure Belt (sec : V → 𝒥) (ch : V → ℕ) (lo hi m : ℕ) (p p' : 𝒥 → ℕ → Prop) : Prop where
  sub : ∀ i c, p i c → p' i c
  outer : (∀ x, ch x < lo → p (sec x) (ch x)) ∨ ∀ x, ch x < lo → ¬ p' (sec x) (ch x)
  inner : (∀ x, hi ≤ ch x → p (sec x) (ch x)) ∨ ∀ x, hi ≤ ch x → ¬ p' (sec x) (ch x)
  gap : ∀ i a c, p i a → ¬ p' i c → a + (2 * m + 6) < c ∨ c + (2 * m + 6) < a

/-- The strips lie in the middle chambers. -/
theorem Belt.mid {lo hi m : ℕ} (hB : Belt sec ch lo hi m p p') (hx : x ∈ strip sec ch p p' s) :
    lo ≤ ch x ∧ ch x < hi := by
  obtain ⟨h1, h2, h3, -⟩ := mem_strip.mp hx
  rw [← h1] at h2 h3
  exact ⟨not_lt.mp fun h4 => hB.outer.elim (fun h5 => h3 (h5 x h4)) fun h5 => h5 x h4 h2,
    not_le.mp fun h4 => hB.inner.elim (fun h5 => h3 (h5 x h4)) fun h5 => h5 x h4 h2⟩

end Regions

/-! ### Chambers from lines -/

/-- **A criterion for neighboring chambers.** Let the chamber of a site be the number of the lines below it.
The line `j` has the heights `f j` and `f' j` at the positions of two sites, which have the heights `v` and
`v'`. Suppose that the lines at the first site have distances at least `g` from each other, and that every
line at a distance of at least `g` below the first site is also below the second site. Then the chamber of the
first site is at most one more than the chamber of the second site. For lines with bounded slopes this holds
for all sites at a distance of less than a constant times `g`, so it gives `SectorTerms.near`. -/
theorem card_lines_le {n : ℕ} {f f' : Fin n → ℤ} {v v' g : ℤ} (hf : ∀ i j, i < j → f i + g ≤ f j)
    (h : ∀ j, f j + g ≤ v → f' j ≤ v') : #{j | f j ≤ v} ≤ #{j | f' j ≤ v'} + 1 := by
  rcases ({j | f j ≤ v} : Finset (Fin n)).eq_empty_or_nonempty with h1 | h1
  · rw [h1, card_empty]
    exact Nat.zero_le _
  · set t := ({j | f j ≤ v} : Finset (Fin n)).max' h1 with ht
    have h2 : f t ≤ v := (mem_filter.mp (max'_mem _ h1)).2
    have h3 : ({j | f j ≤ v} : Finset (Fin n)) ⊆ insert t ({j | f' j ≤ v'} : Finset (Fin n)) := fun j hj => by
      rcases (le_max' _ j hj).eq_or_lt with h4 | h4
      · exact mem_insert.mpr (Or.inl h4)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h j ((hf j t h4).trans h2)⟩)
    exact (card_le_card h3).trans (card_insert_le _ _)

end SectorMarkov

namespace SectorTerms
open SectorMarkov ManyStrips
open CorridorMarkov hiding Exceptional region strip mem_region mem_strip

variable {V 𝒥 : Type} {ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq 𝒥] {q : ℕ} {D core : Finset V}
  {dst : V → V → ℕ} {sec : V → 𝒥} {ch : V → ℕ} {lo hi : ℕ} {E : Finset ι} {k : ι → Op V q}
  {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord] {κ r₀ u : ℕ} {b w C₁ : ℝ} {e : ι} {x y : V}

/-- Two sites of one term lie in one sector and in equal or neighboring chambers, unless both lie in outer
chambers or both lie in inner chambers. -/
theorem pair (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u) (he : e ∈ E)
    (hx : x ∈ Sp e) (hy : y ∈ Sp e) : (ch x < lo ∧ ch y < lo) ∨ (hi ≤ ch x ∧ hi ≤ ch y) ∨
      (sec x = sec y ∧ ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1) := by
  by_cases ho : ord e
  · exact h.near x (h.inside e he hx) y (h.inside e he hy) ((h.diam e he ho x hx y hy).trans_lt hu)
  · rcases h.large e he ho with h1 | h1 | ⟨-, h1⟩
    · exact Or.inl ⟨h1 x hx, h1 y hy⟩
    · exact Or.inr (Or.inl ⟨h1 x hx, h1 y hy⟩)
    · obtain ⟨h2, h3⟩ := h1 x hx y hy
      exact Or.inr (Or.inr ⟨h2, by omega, by omega⟩)

/-- A term that meets the middle chambers lies in one sector, and its chambers are equal or neighbors. -/
theorem term_near (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (he : e ∈ E) (hx : x ∈ Sp e) (h1 : lo ≤ ch x ∧ ch x < hi) (hy : y ∈ Sp e) :
    sec y = sec x ∧ ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1 := by
  rcases h.pair hu he hx hy with h2 | h2 | h2
  · omega
  · omega
  · exact ⟨h2.1.symm, h2.2⟩

/-- A large term that meets the middle chambers lies in the core, and in one chamber of one sector. -/
theorem large_mid (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (he : e ∈ E)
    (ho : ¬ ord e) (hx : x ∈ Sp e) (h1 : lo ≤ ch x ∧ ch x < hi) :
    Sp e ⊆ core ∧ ∀ y ∈ Sp e, ∀ z ∈ Sp e, sec y = sec z ∧ ch y = ch z := by
  rcases h.large e he ho with h2 | h2 | h2
  · exact absurd (h2 x hx) (not_lt.mpr h1.1)
  · exact absurd (h2 x hx) (not_le.mpr h1.2)
  · exact h2

/-- The width `w` of the openings can be enlarged. -/
theorem mono_width (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hC₁ : 0 ≤ C₁) {w' : ℝ}
    (hw : w ≤ w') : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w' C₁ :=
  { h with clear := fun i j l h1 h2 h3 => (h.clear i j l h1 h2 h3).trans (by have := h.nonneg; gcongr) }

/-- **An arbitrary operator on outer chambers or on inner chambers can be added to the terms.** -/
theorem addFree (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) {T : Op V q}
    {J : Finset V} (hT : T.IsHermitian) (hTs : SupportedOn J T) (hJD : J ⊆ D)
    (hJ : (∀ x ∈ J, ch x < lo) ∨ ∀ x ∈ J, hi ≤ ch x) :
    SectorTerms D dst sec ch lo hi (insertNone E) (GibbsMarkov.addTerm T k) (GibbsMarkov.addSupp J Sp)
      (onSome ord) core κ r₀ u b w C₁ where
  herm o ho := by
    rcases o with _ | e
    exacts [hT, h.herm e (some_mem_insertNone.mp ho)]
  supp o ho := by
    rcases o with _ | e
    exacts [hTs, h.supp e (some_mem_insertNone.mp ho)]
  nonneg := h.nonneg
  triangle := h.triangle
  card o ho hn := by
    rcases o with _ | e
    exacts [(hn : False).elim, h.card e (some_mem_insertNone.mp ho) hn]
  diam o ho hn := by
    rcases o with _ | e
    exacts [(hn : False).elim, h.diam e (some_mem_insertNone.mp ho) hn]
  incident v := by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1.1]
    exact h.incident v
  dist_self := h.dist_self
  inside o ho := by
    rcases o with _ | e
    exacts [hJD, h.inside e (some_mem_insertNone.mp ho)]
  near := h.near
  large o ho hn := by
    rcases o with _ | e
    exacts [hJ.imp id Or.inl, h.large e (some_mem_insertNone.mp ho) hn]
  clear i j l h1 h2 h3 := by
    rw [GibbsMarkov.sum_insertNone_filter _ _ fun h1 => h1.1]
    exact h.clear i j l h1 h2 h3

/-! ### The cuts -/

section Cuts
variable {p p' : 𝒥 → ℕ → Prop} {m j n : ℕ} {s : 𝒥 × ℕ}

/-- A term that meets a strip lies in the sector of the strip, and its chambers are equal or neighbors. -/
theorem strip_near (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E) (hx : x ∈ Sp e) (hxs : x ∈ strip sec ch p p' s)
    (hy : y ∈ Sp e) : sec y = s.1 ∧ ch x ≤ ch y + 1 ∧ ch y ≤ ch x + 1 := by
  obtain ⟨h1, h2⟩ := h.term_near hu he hx (hB.mid hxs) hy
  exact ⟨h1.trans (mem_strip.mp hxs).1, h2⟩

/-- The terms that cross a cut are ordinary. -/
theorem cross_ord (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E)
    (hc : CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) j e) : ord e := by
  obtain ⟨hs, ⟨x, hx, ex⟩, y, hy, ey⟩ := hc
  by_contra ho
  obtain ⟨h1, h2⟩ := (h.large_mid he ho hx (hB.mid (hs hx))).2 x hx y hy
  rw [coarseAt] at ex ey
  rw [h1, h2] at ex
  omega

/-- A term that crosses a cut lies in the sector of the cut, and its chambers are equal or neighbors. -/
theorem cross_near (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E)
    (hc : CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) j e) :
    (∀ x ∈ Sp e, sec x = s.1) ∧ ∀ x ∈ Sp e, ∀ y ∈ Sp e, ch x ≤ ch y + 1 :=
  ⟨fun _ hx => (mem_strip.mp (hc.1 hx)).1, fun _ hx _ hy => (h.strip_near hu hB he hx (hc.1 hx) hy).2.1⟩

/-- **The exceptional terms at a cut.** A cut of one strip has at most two lines, so the clearance bounds the
crossing terms close to the core. -/
theorem cut_sum_le (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hC₁ : 0 ≤ C₁) (hw : 0 ≤ w) (hB : Belt sec ch lo hi m p p') (s : 𝒥 × ℕ) (hj : j < m + 2) {l : ℕ}
    (hl : l < u) {P : ι → Prop} [DecidablePred P]
    (hP : ∀ e ∈ E, P e → CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) j e ∧
      NearCore dst core Sp l e) : ∑ e ∈ E with P e, ‖k e‖ ≤ 2 * (C₁ * b * (l + w)) := by
  classical
  have h0 : 0 ≤ C₁ * b * (l + w) := by have := h.nonneg; positivity
  let X : ℕ → Finset ι := fun t => {e ∈ E | (lo ≤ t ∧ t + 1 < hi) ∧ ord e ∧ (∀ x ∈ Sp e, sec x = s.1) ∧
    (∃ x ∈ Sp e, ch x = t) ∧ (∃ x ∈ Sp e, ch x = t + 1) ∧ ∃ x ∈ Sp e, ∃ y ∈ core, dst x y ≤ l}
  have hX : ∀ t, ∑ e ∈ X t, ‖k e‖ ≤ C₁ * b * (l + w) := fun t => by
    by_cases ht : lo ≤ t ∧ t + 1 < hi
    · refine le_trans (le_of_eq (sum_congr (filter_congr fun e _ => ?_) fun _ _ => rfl))
        (h.clear s.1 t l ht.1 ht.2 hl)
      exact and_iff_right ht
    · rw [show X t = ∅ from filter_eq_empty_iff.mpr fun e _ h1 => ht h1.1, sum_empty]
      exact h0
  have hsub : ({e ∈ E | P e} : Finset ι) ⊆
      X (lineAbove (p s.1) s.2 j) ∪ X (lineBelow (p s.1) s.2 j) := by
    intro e he
    obtain ⟨he, hPe⟩ := mem_filter.mp he
    obtain ⟨hc, hn⟩ := hP e he hPe
    have ho := h.cross_ord hB he hc
    obtain ⟨h1, h2⟩ := h.cross_near hu hB he hc
    obtain ⟨hs, ⟨x, hx, ex⟩, y, hy, ey⟩ := hc
    have hmx := hB.mid (hs hx)
    have hmy := hB.mid (hs hy)
    rw [coarseAt, h1 x hx] at ex
    rw [coarseAt, h1 y hy] at ey
    rcases coarse_cross (mem_strip.mp (hs hx)).2.2.2 (h2 x hx y hy) (h2 y hy x hx) hj ex ey with
      ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he, by omega, ho, h1, ⟨x, hx, h3⟩, ⟨y, hy, h4⟩, hn⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, by omega, ho, h1, ⟨y, hy, h3⟩, ⟨x, hx, h4⟩, hn⟩)
  calc ∑ e ∈ E with P e, ‖k e‖
      ≤ ∑ e ∈ X (lineAbove (p s.1) s.2 j) ∪ X (lineBelow (p s.1) s.2 j), ‖k e‖ :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => norm_nonneg (k e)
    _ ≤ ∑ e ∈ X (lineAbove (p s.1) s.2 j), ‖k e‖ + ∑ e ∈ X (lineBelow (p s.1) s.2 j), ‖k e‖ := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ 2 * (C₁ * b * (l + w)) := by
        rw [two_mul]
        exact add_le_add (hX _) (hX _)

/-- The chambers next to a term that crosses a cut belong to the belt. -/
theorem cross_belt (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (hj : j < m + 2) (he : e ∈ E)
    (hc : CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) j e) (hx : x ∈ Sp e) {c : ℕ}
    (h1 : c ≤ ch x + 1) (h2 : ch x ≤ c + 1) :
    p' s.1 c ∧ ¬ p s.1 c ∧ (j = m + 1 → m < coarse (p s.1) m c) := by
  obtain ⟨h0, h3⟩ := h.cross_near hu hB he hc
  obtain ⟨hs, ⟨y, hy, ey⟩, z, hz, ez⟩ := hc
  rw [coarseAt, h0 y hy] at ey
  rw [coarseAt, h0 z hz] at ez
  have a1 := h3 x hx y hy
  have a2 := h3 y hy x hx
  have a3 := h3 x hx z hz
  have a4 := h3 z hz x hx
  obtain ⟨a, ha, h4, h5⟩ : Near (p s.1) j (ch y) := (coarse_le_iff.mp ey.le).resolve_right (by omega)
  have h6 : ∀ a, p s.1 a → a + (2 * j + 2) < ch z ∨ ch z + (2 * j + 2) < a := fun a ha => by
    by_contra h7
    have := coarse_le_iff.mpr (Or.inl (b := m + 2 ≤ j)
      (⟨a, ha, by omega, by omega⟩ : Near (p s.1) j (ch z)))
    omega
  refine ⟨?_, fun hp => ?_, fun hjm => lt_coarse (fun a ha => ?_) (by omega)⟩
  · by_contra h7
    have := hB.gap s.1 a c ha h7
    omega
  · have := h6 c hp
    omega
  · have := h6 a ha
    omega

/-- **The balls around the crossing terms.** Around a term that crosses a cut and is not close to the core all
terms are ordinary, and they stay in the same sector and in the neighboring chambers. -/
theorem clear_ball (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁)
    (hu : (n + 1) * r₀ < u) (hB : Belt sec ch lo hi m p p') (hj : j < m + 2) (he : e ∈ E)
    (hc : CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) j e)
    (hfar : ¬ NearCore dst core Sp (n * r₀) e) :
    ClearBall (region sec ch p) (region sec ch p')ᶜ E Sp ord n e ∧
      ∀ f ∈ E, WithinSteps E Sp n e f → ∀ v ∈ Sp f, sec v = s.1 ∧
        ∃ x ∈ Sp e, ch v ≤ ch x + 1 ∧ ch x ≤ ch v + 1 := by
  have e1 : (n + 1) * r₀ = n * r₀ + r₀ := Nat.succ_mul n r₀
  have hu' : r₀ < u := lt_of_le_of_lt (by omega) hu
  -- a site near `e` lies in the same sector and in a neighboring chamber
  have hnear : ∀ f ∈ E, ∀ v ∈ Sp f, ∀ x ∈ Sp e, dst x v < u →
      sec v = s.1 ∧ ch v ≤ ch x + 1 ∧ ch x ≤ ch v + 1 := fun f hf v hv x hx hd => by
    have h1 := hB.mid (hc.1 hx)
    rcases h.near x (h.inside e he hx) v (h.inside f hf hv) hd with h2 | h2 | h2
    · omega
    · omega
    · exact ⟨h2.1.symm.trans (mem_strip.mp (hc.1 hx)).1, h2.2.2, h2.2.1⟩
  -- such a site lies in the belt
  have hbelt : ∀ f ∈ E, ∀ v ∈ Sp f, ∀ x ∈ Sp e, dst x v < u →
      ∃ t, v ∈ strip sec ch p p' (s.1, t) := fun f hf v hv x hx hd => by
    obtain ⟨h1, h2, h3⟩ := hnear f hf v hv x hx hd
    obtain ⟨h4, h5, -⟩ := h.cross_belt hu' hB hj he hc hx h2 h3
    exact ⟨gapIndex (p s.1) (ch v), mem_strip.mpr ⟨h1, h4, h5, rfl⟩⟩
  have key : ∀ f ∈ E, (∃ x ∈ Sp e, ∃ v ∈ Sp f, dst x v ≤ n * r₀) →
      ord f ∧ ∀ v ∈ Sp f, ∃ x ∈ Sp e, dst x v < u := by
    rintro f hf ⟨x, hx, v, hv, hd⟩
    have ho : ord f := by
      by_contra ho
      obtain ⟨t, h1⟩ := hbelt f hf v hv x hx (by omega)
      exact hfar ⟨x, hx, v, (h.large_mid hf ho hv (hB.mid h1)).1 hv, hd⟩
    refine ⟨ho, fun v' hv' => ⟨x, hx, ?_⟩⟩
    have h2 := h.triangle x v v'
    have h3 := h.diam f hf ho v hv v' hv'
    omega
  have hne : (Sp e).Nonempty := by
    obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hc
    exact ⟨x, hx⟩
  have hdiam : ∀ f ∈ E, (∃ x ∈ Sp e, ∃ v ∈ Sp f, dst x v ≤ n * r₀) →
      ∀ v ∈ Sp f, ∀ v' ∈ Sp f, dst v v' ≤ r₀ := fun f hf h1 => h.diam f hf (key f hf h1).1
  refine ⟨clearBall_of_dist h.dist_self h.triangle hne fun f hf h1 => ⟨hdiam f hf h1, (key f hf h1).1,
    ?_, ?_⟩, fun f hf hn v hv => ?_⟩
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x, hx, h2⟩ := (key f hf h1).2 v hv
    obtain ⟨t, h3⟩ := hbelt f hf v hv x hx h2
    exact Finset.disjoint_left.mp disjoint_strip_left h3 hv'
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x, hx, h2⟩ := (key f hf h1).2 v hv
    obtain ⟨t, h3⟩ := hbelt f hf v hv x hx h2
    exact Finset.disjoint_left.mp disjoint_strip_right h3 hv'
  · obtain ⟨x, hx, h2⟩ := WithinSteps.exists_dist_le h.dist_self h.triangle hdiam hf hn v hv
    obtain ⟨h3, h4, h5⟩ := hnear f hf v hv x hx (by omega)
    exact ⟨h3, x, hx, h4, h5⟩

/-! ### The system of strips -/

/-- No term meets both ends. -/
theorem one_end (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E) :
    Disjoint (Sp e) (region sec ch p) ∨ Disjoint (Sp e) (region sec ch p')ᶜ := by
  by_contra h2
  rw [not_or] at h2
  obtain ⟨x, hx, h3⟩ := Finset.not_disjoint_iff.mp h2.1
  obtain ⟨y, hy, h4⟩ := Finset.not_disjoint_iff.mp h2.2
  have hxp := mem_region.mp h3
  have hyp : ¬ p' (sec y) (ch y) := fun h5 => mem_compl.mp h4 (mem_region.mpr h5)
  rcases h.pair hu he hx hy with h5 | h5 | ⟨h5, h6, h7⟩
  · exact hB.outer.elim (fun h6 => hyp (hB.sub _ _ (h6 y h5.2))) fun h6 => h6 x h5.1 (hB.sub _ _ hxp)
  · exact hB.inner.elim (fun h6 => hyp (hB.sub _ _ (h6 y h5.2))) fun h6 => h6 x h5.1 (hB.sub _ _ hxp)
  · rw [h5] at hxp
    have := hB.gap _ _ _ hxp hyp
    omega

/-- No term meets two strips. -/
theorem one_strip (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E) (hne : ¬ Disjoint (Sp e) (strip sec ch p p' s)) :
    Sp e ⊆ strip sec ch p p' s ∪ (region sec ch p ∪ (region sec ch p')ᶜ) := by
  obtain ⟨x, hx, hxs⟩ := Finset.not_disjoint_iff.mp hne
  obtain ⟨-, -, h2, h3⟩ := mem_strip.mp hxs
  intro y hy
  obtain ⟨h1, h6, h7⟩ := h.strip_near hu hB he hx hxs hy
  by_cases h4 : p (sec y) (ch y)
  · exact mem_union_right _ (mem_union_left _ (mem_region.mpr h4))
  by_cases h5 : p' (sec y) (ch y)
  · rw [h1] at h4 h5
    refine mem_union_left _ (mem_strip.mpr ⟨h1, h5, h4, ?_⟩)
    rw [← h3]
    exact gapIndex_eq h4 h2 h7 h6
  · exact mem_union_right _ (mem_union_right _ (mem_compl.mpr fun h6 => h5 (mem_region.mp h6)))

/-- The coarse chambers next to the ends: a coupling to the left end meets the coarse chamber `0` only, and a
coupling to the right end meets the last coarse chamber only. -/
theorem coarse_ends (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E) (hx : x ∈ Sp e) (hxs : x ∈ strip sec ch p p' s) :
    (¬ Disjoint (Sp e) (region sec ch p) → coarseAt sec ch p m x = 0) ∧
      (¬ Disjoint (Sp e) (region sec ch p')ᶜ → m + 1 < coarseAt sec ch p m x) := by
  rw [coarseAt, (mem_strip.mp hxs).1]
  constructor <;> intro hne <;> obtain ⟨y, hy, hyp⟩ := Finset.not_disjoint_iff.mp hne <;>
    obtain ⟨h1, h2, h3⟩ := h.strip_near hu hB he hx hxs hy
  · have h4 := mem_region.mp hyp
    rw [h1] at h4
    exact coarse_eq_zero h4 h3 h2
  · refine lt_coarse (fun a ha => ?_) (by omega)
    have := hB.gap s.1 a (ch y) ha fun h4 => mem_compl.mp hyp (mem_region.mpr (by rwa [h1]))
    omega

/-- A term crosses the reserve cut or a further cut, but not both. -/
theorem not_cross_two (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hu : r₀ < u)
    (hB : Belt sec ch lo hi m p p') (he : e ∈ E) {s' : 𝒥 × ℕ} (hj : j < m)
    (hc : CrossesCut Sp (strip sec ch p p' s') (coarseAt sec ch p m) j e)
    (hc' : CrossesCut Sp (strip sec ch p p' s) (coarseAt sec ch p m) (m + 1) e) : False := by
  obtain ⟨h0, h2⟩ := h.cross_near hu hB he hc
  obtain ⟨-, ⟨x, hx, ex⟩, -⟩ := hc
  obtain ⟨-, -, y, hy, ey⟩ := hc'
  have h3 := coarse_le_succ (p := p s'.1) (m := m) (h2 y hy x hx) (h2 x hx y hy)
  rw [coarseAt, h0 x hx] at ex
  rw [coarseAt, h0 y hy] at ey
  omega

open Classical in
/-- **The system of strips around a set of chambers in every sector.** The left end is the region of `p`, and
the right end is the complement of the region of `p'`. The strips are the parts of the belt in one sector `i`
and in one gap of `p i`. -/
theorem stripSystem (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hC₁ : 0 ≤ C₁)
    (hw : 0 ≤ w) (hB : Belt sec ch lo hi m p p') {hh HH : ℕ} {d tot : ℝ} (hbd : b ≤ d) (hhH : hh ≤ HH)
    (hu : (HH + 1) * r₀ < u) (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ tot) :
    StripSystem (region sec ch p) (region sec ch p')ᶜ E k Sp ord
      (Exceptional dst core Sp (strip sec ch p p') (coarseAt sec ch p m) m hh HH r₀) (strip sec ch p p')
      (fun _ => True) (coarseAt sec ch p m) κ m hh HH d tot
      (2 * (C₁ * b * ((hh * r₀ : ℕ) + w))) (2 * (C₁ * b * ((HH * r₀ : ℕ) + w))) := by
  have e1 : (HH + 1) * r₀ = HH * r₀ + r₀ := Nat.succ_mul HH r₀
  have hu' : r₀ < u := lt_of_le_of_lt (by omega) hu
  have hhr : hh * r₀ ≤ HH * r₀ := Nat.mul_le_mul_right r₀ hhH
  have huh : (hh + 1) * r₀ < u := lt_of_le_of_lt (Nat.mul_le_mul_right r₀ (by omega)) hu
  have hmono : ∀ {l l' : ℕ} {e : ι}, l ≤ l' → NearCore dst core Sp l e → NearCore dst core Sp l' e := by
    rintro l l' e hl ⟨x, hx, y, hy, hd⟩
    exact ⟨x, hx, y, hy, hd.trans hl⟩
  exact
  { herm := h.herm
    supp := h.supp
    disj_ends := Finset.disjoint_left.mpr fun x hx hx' =>
      mem_compl.mp hx' (mem_region.mpr (hB.sub _ _ (mem_region.mp hx)))
    disj_left := fun _ => disjoint_strip_left
    disj_right := fun _ => disjoint_strip_right
    disj_strips := fun _ _ hst => disjoint_strips hst
    cover := region_or_strip p p'
    one_end := fun e he => h.one_end hu' hB he
    one_strip := fun e he s hne => h.one_strip hu' hB he hne
    coupling := fun e he s hne hns => by
      obtain ⟨x, hx, hxs⟩ := Finset.not_disjoint_iff.mp hne
      by_contra ho
      refine hns fun y hy => ?_
      obtain ⟨h1, h2⟩ := (h.large_mid he ho hx (hB.mid hxs)).2 y hy x hx
      rw [mem_strip, h1, h2]
      exact mem_strip.mp hxs
    card_le := fun e he ho _ => h.card e he ho
    incident := fun v _ _ => (h.incident v).trans hbd
    total := (sum_le_sum_of_subset_of_nonneg (fun e he => by
      rw [mem_filter] at he ⊢
      exact ⟨he.1, he.2.1⟩) fun _ _ _ => norm_nonneg _).trans htot
    left_end := fun e he hne s v hv hvs => (h.coarse_ends hu' hB he hv hvs).1 hne
    right_end := fun e he hne s v hv hvs => by
      have h1 := (h.coarse_ends hu' hB he hv hvs).2 hne
      exact ⟨by omega, fun _ => by omega⟩
    ordinary_cut := fun s hs => absurd trivial hs
    step := fun s _ e he hs v hv v' hv' => by
      obtain ⟨h1, h2, h3⟩ := h.strip_near hu' hB he hv (hs hv) hv'
      rw [coarseAt, coarseAt, h1, (mem_strip.mp (hs hv)).1]
      exact coarse_le_succ h2 h3
    cross_ord := fun s _ e he j hc => h.cross_ord hB he hc
    further_exc := fun s _ j hj => h.cut_sum_le hu' hC₁ hw hB s (j := j) (by omega) (by omega)
      fun e _ h1 => ⟨h1.2, h1.1.elim (fun ⟨_, _, _, _, h2⟩ => h2) fun ⟨_, _, h2⟩ => hmono hhr h2⟩
    further_ball := fun s _ j hj e he hex hc =>
      (h.clear_ball hu hB (by omega) he hc fun h1 => hex (Or.inl ⟨s, j, hj, hc, h1⟩)).1
    reserve_exc := fun s _ => h.cut_sum_le hu' hC₁ hw hB s (j := m + 1) (by omega) (by omega)
      fun e he h1 => ⟨h1.2, h1.1.elim
        (fun ⟨_, _, hj, hc, _⟩ => (h.not_cross_two hu' hB he hj hc h1.2).elim) fun ⟨_, _, h2⟩ => h2⟩
    reserve_ball := fun s _ e he hex hc => by
      obtain ⟨h1, h2⟩ := h.clear_ball huh hB (by omega) he hc fun h1 => hex (Or.inr ⟨s, hc, h1⟩)
      refine ⟨h1, fun f hf hn hcf => ?_⟩
      obtain ⟨-, ⟨v, hv, ev⟩, -⟩ := hcf
      obtain ⟨h0, x, hx, h3, h4⟩ := h2 f hf hn v hv
      have h5 := (h.cross_belt hu' hB (by omega) he hc hx h3 h4).2.2 rfl
      rw [coarseAt, h0] at ev
      omega }

end Cuts

/-! ### The bounds -/

section Bounds
variable {C₀ d : ℝ} [NeZero q]

/-- **The Markov bound for a ring with many sectors** (Lemma 22 in Section 15.4). In every sector let the
sites of `N` be separated by at least `10 d³²` chambers from the sites outside `N'`. Suppose that `N` contains
all outer chambers or `N'` contains none of them, and the same for the inner chambers. This is necessary,
because the terms on these chambers are arbitrary. So the belt lies in the middle chambers. Then the
information between `N` and the outside of `N'`, given the belt, is at most `C exp (-d⁵ / 2)`. The number of
sectors and the number of components of the belt do not enter. -/
theorem bufferInfo_le (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hd : 1 ≤ d)
    (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4)) {K : Op V q} (hK : K = ∑ e ∈ E, k e)
    {N N' : Finset V} (hout : (∀ x, ch x < lo → x ∈ N) ∨ ∀ x, ch x < lo → x ∉ N')
    (hin : (∀ x, hi ≤ ch x → x ∈ N) ∨ ∀ x, hi ≤ ch x → x ∉ N')
    (hN : ∀ x ∈ N, ∀ y ∉ N', sec x = sec y → 10 * d ^ 32 ≤ |(ch x : ℝ) - ch y|) :
    bufferInfo (R := fun _ : V => Fin q) (gibbsState K) N N' ≤
      corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2)) := by
  classical
  have hw' : max w 0 ≤ d ^ 4 := max_le hw (by positivity)
  obtain ⟨s1, s2, s3, s4, s5⟩ := scales hd h.nonneg hb hw' hC₁ hu
  set m := ⌈d ^ 32⌉₊ with hm
  -- replace `N` and `N'` by unions of chambers
  let p : 𝒥 → ℕ → Prop := fun i a => ∃ x ∈ N, sec x = i ∧ ch x = a
  let p' : 𝒥 → ℕ → Prop := fun i c => ∃ a, p i a ∧ a ≤ c + (2 * m + 6) ∧ c ≤ a + (2 * m + 6)
  have hpN : ∀ x ∈ N, p (sec x) (ch x) := fun x hx => ⟨x, hx, rfl, rfl⟩
  have hpN' : ∀ y, p' (sec y) (ch y) → y ∈ N' := by
    rintro y ⟨a, ⟨x, hx, h3, rfl⟩, h4, h5⟩
    by_contra hyN
    have := lt_or_lt_of_abs (hN x hx y hyN h3) s5
    omega
  have hB : Belt sec ch lo hi m p p' :=
  { sub := fun i c hc => ⟨c, hc, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    outer := hout.imp (fun h1 x hx => hpN x (h1 x hx)) fun h1 x hx h2 => h1 x hx (hpN' x h2)
    inner := hin.imp (fun h1 x hx => hpN x (h1 x hx)) fun h1 x hx h2 => h1 x hx (hpN' x h2)
    gap := fun i a c ha hc => by
      by_contra h1
      exact hc ⟨a, ha, by omega, by omega⟩ }
  have h1 : N ⊆ region sec ch p := fun x hx => mem_region.mpr (hpN x hx)
  have h2 : region sec ch p ⊆ region sec ch p' := fun x hx =>
    mem_region.mpr (hB.sub _ _ (mem_region.mp hx))
  have h3 : region sec ch p' ⊆ N' := fun y hy => hpN' y (mem_region.mp hy)
  have hs := (h.mono_width hC₁ (le_max_left w 0)).stripSystem hC₁ (le_max_right w 0) hB hb s1 s2 htot
  have hdens : IsDensity (gibbsState K) := by
    rw [hK]
    exact isDensity_gibbsState (EvoAux.isHermitian_sum h.herm)
  refine (Separation.bufferInfo_mono hdens h1 (h2.trans h3)).trans ((bufferInfo_anti hdens h2 h3).trans ?_)
  exact bufferInfo_le_of_strips hs hK one_pos hd (by rw [one_mul]; exact Nat.le_ceil _)
    (by rw [one_mul]; exact Nat.le_ceil _) (by rw [one_mul]; exact Nat.le_ceil _) le_rfl s3 s4

/-- **The compatible pressure for a ring with many sectors**, Eq. (311) from Lemma 22. In the sector `i` the
operator `KA` acts on the chambers outside `p i`, and `KC` on the chambers in `p' i`. The chambers in `p i`
have distance at least `10 d³²` from those outside `p' i`. At most one of the two operators acts on the
outer chambers, and at most one of them on the inner chambers. -/
theorem compatiblePressure (h : SectorTerms D dst sec ch lo hi E k Sp ord core κ r₀ u b w C₁) (hd : 1 ≤ d)
    (hb : b ≤ d) (hw : w ≤ d ^ 4) (hC₁ : 0 ≤ C₁) (hu : 3 * d ^ 20 * (r₀ + 1) ≤ u)
    (htot : ∑ e ∈ E with ord e, ‖k e‖ ≤ Real.exp (C₀ * d ^ 4)) {A C : Finset V} {KA : Op A q} {KC : Op C q}
    (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : V => Fin q) A KA + place (R := fun _ : V => Fin q) C KC = ∑ e ∈ E, k e)
    {p p' : 𝒥 → ℕ → Prop} (hAp : ∀ x, x ∈ A ↔ ¬ p (sec x) (ch x)) (hCp : ∀ x, x ∈ C ↔ p' (sec x) (ch x))
    (hout : (∀ x, ch x < lo → x ∉ A) ∨ ∀ x, ch x < lo → x ∉ C)
    (hin : (∀ x, hi ≤ ch x → x ∉ A) ∨ ∀ x, hi ≤ ch x → x ∉ C)
    (hgap : ∀ i a c, p i a → ¬ p' i c → 10 * d ^ 32 ≤ |(a : ℝ) - c|) :
    CompatiblePressure (R := fun _ : V => Fin q) KA KC
      (corridorConst q κ r₀ C₀ C₁ * Real.exp (-(d ^ 5 / 2))) := by
  classical
  have hw' : max w 0 ≤ d ^ 4 := max_le hw (by positivity)
  obtain ⟨s1, s2, s3, s4, s5⟩ := scales hd h.nonneg hb hw' hC₁ hu
  have hpA : ∀ x, x ∉ A → p (sec x) (ch x) := fun x hx => not_not.mp fun h1 => hx ((hAp x).mpr h1)
  have hB : Belt sec ch lo hi ⌈d ^ 32⌉₊ p p' :=
  { sub := fun i c hc => by
      by_contra h1
      have h2 := hgap i c c hc h1
      rw [sub_self, abs_zero] at h2
      have : 0 < d ^ 32 := by positivity
      linarith
    outer := hout.imp (fun h1 x hx => hpA x (h1 x hx)) fun h1 x hx h2 => h1 x hx ((hCp x).mpr h2)
    inner := hin.imp (fun h1 x hx => hpA x (h1 x hx)) fun h1 x hx h2 => h1 x hx ((hCp x).mpr h2)
    gap := fun i a c ha hc => lt_or_lt_of_abs (hgap i a c ha hc) s5 }
  have hs := (h.mono_width hC₁ (le_max_left w 0)).stripSystem hC₁ (le_max_right w 0) hB hb s1 s2 htot
  refine (compatiblePressure_of_stripSystem hs ?_ ?_ ?_ ?_ hC hA (by rw [add_comm, hK]) one_pos hd
    (by rw [one_mul]; exact Nat.le_ceil _) (by rw [one_mul]; exact Nat.le_ceil _)
    (by rw [one_mul]; exact Nat.le_ceil _) le_rfl s3 s4).symm
  · exact fun x hx => mem_region.mpr (hpA x (mem_sdiff.mp hx).2)
  · exact fun x hx => mem_compl.mpr fun h1 => (mem_sdiff.mp hx).2 ((hCp x).mpr (mem_region.mp h1))
  · exact Finset.disjoint_left.mpr fun x hx hx' => (hAp x).mp hx' (mem_region.mp hx)
  · exact Finset.disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_region.mpr ((hCp x).mp hx'))

end Bounds

end SectorTerms

end GibbsDepth
