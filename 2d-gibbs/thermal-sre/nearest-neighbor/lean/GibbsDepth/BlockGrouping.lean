import GibbsDepth.Support
import GibbsDepth.Synthesis
import GibbsDepth.TorusGeometry

/-!
# Lemma 2: grouping a unitary frame

A product of layers of unitaries on disjoint supports, with total diameter `D`, is rearranged exactly
into three layers of block unitaries of diameter `C (1 + D)`. The proof follows Section 2.4.

* `exists_three_colors`: the torus is covered by boxes with three colors. Boxes of one color are disjoint,
  and every site has a box that contains its ball of radius `D`. The paper takes the stars of a
  triangulated mesh. Here the boxes are slightly enlarged bricks, in rows shifted by half a brick.
* `BlockGrouping.exists_insert`: every gate belongs to the box of one site of its support. Insert the
  gates one color at a time at their original positions. An insertion multiplies the product by the gate
  conjugated by the gates to its left that are already present, and the support stays in the box.
* `BlockGrouping.exists_blocks`: the insertions of one color combine to one block for every box.
* `box_grouping`: the result with blocks on boxes of side `12 (1 + D)`.
* `block_grouping`: **Lemma 2**.
* `hasDepth_of_blockLayers`: with exact synthesis on the boxes, the product has nearest-neighbor depth at
  most `exp(C (1 + D)²)`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-- A product of unitary gates with pairwise disjoint supports of diameter at most `r`. -/
def IsBlockLayer {L q : ℕ} [NeZero L] (r : ℕ) (U : Op (Site L) q) : Prop :=
  ∃ gates : List (Finset (Site L) × Op (Site L) q), gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, DiamLE g.1 r ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)) ∧
    U = (gates.map Prod.snd).prod

/-- A product of unitaries on pairwise disjoint boxes with sides at most `r`. -/
def IsBoxLayer {L q : ℕ} [NeZero L] (r : ℕ) (U : Op (Site L) q) : Prop :=
  ∃ gates : List (Finset (Site L) × Op (Site L) q), gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, BoxLE g.1 r ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)) ∧
    U = (gates.map Prod.snd).prod

section API
variable {L q : ℕ} [NeZero L] {U : Op (Site L) q} {r s : ℕ}

theorem IsBlockLayer.mono (h : IsBlockLayer r U) (hrs : r ≤ s) : IsBlockLayer s U := by
  obtain ⟨gates, h₁, h₂, h₃⟩ := h
  exact ⟨gates, h₁, fun g hg => ⟨(h₂ g hg).1.mono hrs, (h₂ g hg).2⟩, h₃⟩

theorem IsBlockLayer.one (r : ℕ) : IsBlockLayer r (1 : Op (Site L) q) :=
  ⟨[], .nil, fun _ hg => absurd hg List.not_mem_nil, rfl⟩

theorem IsBlockLayer.unitary (h : IsBlockLayer r U) : U ∈ unitary (Op (Site L) q) := by
  obtain ⟨gates, -, h, rfl⟩ := h
  refine list_prod_mem fun A hA => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
  exact (h g hg).2.2

theorem IsBlockLayer.conjTranspose (h : IsBlockLayer r U) : IsBlockLayer r Uᴴ := by
  obtain ⟨gates, h₁, h₂, rfl⟩ := h
  refine ⟨(gates.map fun g => (g.1, g.2ᴴ)).reverse, ?_, fun g' hg' => ?_, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact h₁.imp fun h => h.symm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg')
    obtain ⟨h₃, h₄, h₅⟩ := h₂ g hg
    exact ⟨h₃, h₄.conjTranspose, Unitary.star_mem h₅⟩
  · rw [conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
    rfl

theorem IsBoxLayer.isBlockLayer (h : IsBoxLayer r U) : IsBlockLayer (2 * r) U := by
  obtain ⟨gates, h₁, h₂, h₃⟩ := h
  exact ⟨gates, h₁, fun g hg => ⟨(h₂ g hg).1.diamLE, (h₂ g hg).2⟩, h₃⟩

/-- By exact synthesis a layer of unitaries on boxes of side `r` has depth at most `(144 q²)^(r²)`. -/
theorem IsBoxLayer.hasDepth (hq : 0 < q) (h : IsBoxLayer r U) :
    HasDepth ((144 * q ^ 2) ^ r ^ 2) U := by
  obtain ⟨gates, h₁, h₂, rfl⟩ := h
  refine (DepthOn.parallel (Λ := univ) h₁ (fun g _ => subset_univ _) fun g hg => ?_).hasDepth
  obtain ⟨hb, hs, hu⟩ := h₂ g hg
  have hcard := hb.card_le
  obtain ⟨a, b, n₁, n₂, ⟨h₃, -, h₄⟩, ⟨h₅, -, h₆⟩, e⟩ := hb
  rw [e] at hs hcard ⊢
  rw [card_box h₄ h₆] at hcard
  exact (depthOn_of_supportedOn_box h₄ h₆ h₃ h₅ hu hs).mono_depth
    (Nat.pow_le_pow_right (by positivity) hcard)

end API

namespace BlockGrouping

/-! ### Products of unitaries on given regions -/

section Regions
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The products of unitaries each of which is supported on a set with the property `P`. -/
def onSets (P : Finset V → Prop) (q : ℕ) : Submonoid (Op V q) :=
  Submonoid.closure {A | A ∈ unitary (Op V q) ∧ ∃ Z, P Z ∧ SupportedOn Z A}

variable {P P' : Finset V → Prop} {Z : Finset V} {A : Op V q}

theorem mem_onSets (hA : A ∈ unitary (Op V q)) (hZ : P Z) (hs : SupportedOn Z A) : A ∈ onSets P q :=
  Submonoid.subset_closure ⟨hA, Z, hZ, hs⟩

theorem onSets_mono (h : ∀ Z, P Z → ∃ Z', P' Z' ∧ Z ⊆ Z') : onSets P q ≤ onSets P' q :=
  (Submonoid.closure_le).mpr fun A ⟨hA, Z, hZ, hs⟩ => by
    obtain ⟨Z', hZ', hsub⟩ := h Z hZ
    exact mem_onSets hA hZ' (hs.mono hsub)

/-- Change one factor of an ordered product over disjoint sets. -/
theorem mul_prod_update {l : List (Finset V)} (hl : l.Nodup) (hd : l.Pairwise Disjoint)
    {f : Finset V → Op V q} (hf : ∀ Z ∈ l, SupportedOn Z (f Z)) (hZ : Z ∈ l) (hA : SupportedOn Z A) :
    A * (l.map f).prod = (l.map (Function.update f Z (A * f Z))).prod := by
  induction l with
  | nil => exact absurd hZ List.not_mem_nil
  | cons Y l ih =>
    rw [List.nodup_cons] at hl
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.mp hZ with rfl | hZ
    · rw [Function.update_self]
      congr 2
      refine List.map_congr_left fun X hX => ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact hl.1 hX
    · have hne : Y ≠ Z := by
        rintro rfl
        exact hl.1 hZ
      rw [Function.update_of_ne hne, ← ih hl.2 hd.2 (fun X hX => hf X (List.mem_cons_of_mem _ hX)) hZ,
        (hA.commute (hf Y List.mem_cons_self) (hd.1 Z hZ).symm).eq, mul_assoc]

/-- **Regrouping.** A product of unitaries, each supported on one of finitely many pairwise disjoint
regions, has one block for every region. -/
theorem exists_blocks {R : Finset (Finset V)} (hR : (R : Set (Finset V)).Pairwise Disjoint)
    (hA : A ∈ onSets (· ∈ R) q) :
    ∃ f : Finset V → Op V q, (∀ Z ∈ R, SupportedOn Z (f Z) ∧ f Z ∈ unitary (Op V q)) ∧
      A = (R.toList.map f).prod := by
  have hl : R.toList.Nodup := R.nodup_toList
  have hd : R.toList.Pairwise Disjoint := by
    refine hl.pairwise_of_forall_ne fun Z hZ Z' hZ' hne => hR ?_ ?_ hne
    · exact mem_toList.mp hZ
    · exact mem_toList.mp hZ'
  induction hA using Submonoid.closure_induction_left with
  | one => exact ⟨fun _ => 1, fun Z _ => ⟨SupportedOn.one Z, one_mem _⟩, by simp⟩
  | mul_left A hA B _ ih =>
    obtain ⟨hA, Z, hZ, hs⟩ := hA
    obtain ⟨f, hf, rfl⟩ := ih
    refine ⟨Function.update f Z (A * f Z), fun Y hY => ?_, mul_prod_update hl hd
      (fun Y hY => (hf Y (mem_toList.mp hY)).1) (mem_toList.mpr hZ) hs⟩
    by_cases hne : Y = Z
    · subst hne
      rw [Function.update_self]
      exact ⟨hs.mul (hf Y hY).1, mul_mem hA (hf Y hY).2⟩
    · rw [Function.update_of_ne hne]
      exact hf Y hY

end Regions

/-! ### Conjugation by a layer -/

section Layers
variable {L q : ℕ} [NeZero L]

/-- A layer of gates: unitaries on pairwise disjoint sets of diameter at most `r`. -/
def IsGates (r : ℕ) (l : List (Finset (Site L) × Op (Site L) q)) : Prop :=
  l.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    ∀ g ∈ l, DiamLE g.1 r ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)

/-- The product of the gates of a layer. -/
def prodOf (l : List (Finset (Site L) × Op (Site L) q)) : Op (Site L) q := (l.map Prod.snd).prod

variable {r ρ : ℕ} {l : List (Finset (Site L) × Op (Site L) q)} {A : Op (Site L) q}
  {Z : Finset (Site L)}

theorem IsGates.tail {g : Finset (Site L) × Op (Site L) q} (h : IsGates r (g :: l)) : IsGates r l :=
  ⟨(List.pairwise_cons.mp h.1).2, fun g' hg' => h.2 g' (List.mem_cons_of_mem _ hg')⟩

theorem IsGates.filter (h : IsGates r l) (p : Finset (Site L) × Op (Site L) q → Bool) :
    IsGates r (l.filter p) :=
  ⟨h.1.filter p, fun g hg => h.2 g (List.mem_filter.mp hg).1⟩

theorem IsGates.commute (h : IsGates r l) : (l.map Prod.snd).Pairwise Commute := by
  rw [List.pairwise_map]
  exact h.1.imp_of_mem fun hg hg' hd => (h.2 _ hg).2.1.commute (h.2 _ hg').2.1 hd

theorem IsGates.unitary (h : IsGates r l) : prodOf l ∈ unitary (Op (Site L) q) := by
  refine list_prod_mem fun U hU => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
  exact (h.2 g hg).2.2

/-- Only the gates that meet the support of `A` contribute to a conjugation of `A`. -/
theorem conj_eq_filter (h : IsGates r l) (hA : SupportedOn Z A) :
    prodOf l * A * (prodOf l)ᴴ = prodOf (l.filter fun g => ¬ Disjoint g.1 Z) * A *
      (prodOf (l.filter fun g => ¬ Disjoint g.1 Z))ᴴ := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have e : prodOf (g :: l) * A * (prodOf (g :: l))ᴴ = g.2 * (prodOf l * A * (prodOf l)ᴴ) * g.2ᴴ := by
      simp only [prodOf, List.map_cons, List.prod_cons, conjTranspose_mul, mul_assoc]
    rw [e, ih h.tail]
    by_cases hd : Disjoint g.1 Z
    · rw [List.filter_cons_of_neg (by simpa using hd)]
      set T := l.filter fun g => ¬ Disjoint g.1 Z with hT
      have hg := h.2 g List.mem_cons_self
      have hc : Commute g.2 (prodOf T) := by
        refine Commute.list_prod_right _ _ fun U hU => ?_
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hU
        have hg' := (List.mem_filter.mp hg').1
        exact hg.2.1.commute (h.2 g' (List.mem_cons_of_mem _ hg')).2.1
          ((List.pairwise_cons.mp h.1).1 g' hg')
      have h₁ : (prodOf T)ᴴ * g.2ᴴ = g.2ᴴ * (prodOf T)ᴴ := by
        rw [← conjTranspose_mul, ← conjTranspose_mul, hc.eq]
      have h₂ : g.2 * A = A * g.2 := (hg.2.1.commute hA hd).eq
      have h₃ : g.2 * g.2ᴴ = 1 := Unitary.mul_star_self_of_mem hg.2.2
      calc g.2 * (prodOf T * A * (prodOf T)ᴴ) * g.2ᴴ
          = g.2 * prodOf T * A * ((prodOf T)ᴴ * g.2ᴴ) := by simp only [mul_assoc]
        _ = prodOf T * (g.2 * A) * (g.2ᴴ * (prodOf T)ᴴ) := by rw [hc.eq, h₁]; simp only [mul_assoc]
        _ = prodOf T * A * (g.2 * g.2ᴴ) * (prodOf T)ᴴ := by rw [h₂]; simp only [mul_assoc]
        _ = prodOf T * A * (prodOf T)ᴴ := by rw [h₃, mul_one]
    · rw [List.filter_cons_of_pos (by simpa using hd)]
      simp only [prodOf, List.map_cons, List.prod_cons, conjTranspose_mul, mul_assoc]

/-- Conjugation by a layer enlarges the support by the diameter of its gates. -/
theorem conj_supportedOn (h : IsGates r l) (hA : SupportedOn Z A) :
    SupportedOn (thicken Z r) (prodOf l * A * (prodOf l)ᴴ) := by
  have hT : SupportedOn (thicken Z r) (prodOf (l.filter fun g => ¬ Disjoint g.1 Z)) := by
    refine SupportedOn.list_prod fun U hU => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
    obtain ⟨hg, hd⟩ := List.mem_filter.mp hg
    have hg := h.2 g hg
    exact hg.2.1.mono (hg.1.subset_thicken (by simpa using hd))
  rw [conj_eq_filter h hA]
  exact (hT.mul (hA.mono (subset_thicken Z r))).mul hT.conjTranspose

/-- The set `Z` lies in a ball of radius `ρ` around a site with the property `p`. -/
def Near (p : Site L → Prop) (ρ : ℕ) (Z : Finset (Site L)) : Prop :=
  ∃ x, p x ∧ ∀ z ∈ Z, Site.dist x z ≤ ρ

variable {p : Site L → Prop}

theorem conj_mem_onSets (h : IsGates r l) (hA : A ∈ onSets (Near p ρ) q) :
    prodOf l * A * (prodOf l)ᴴ ∈ onSets (Near p (r + ρ)) q := by
  have hl : prodOf l * (prodOf l)ᴴ = 1 := Unitary.mul_star_self_of_mem h.unitary
  have hl' : (prodOf l)ᴴ * prodOf l = 1 := Unitary.star_mul_self_of_mem h.unitary
  induction hA using Submonoid.closure_induction with
  | mem A hA =>
    obtain ⟨hu, Z, ⟨x, hx, hZ⟩, hs⟩ := hA
    refine mem_onSets (mul_mem (mul_mem h.unitary hu) (Unitary.star_mem h.unitary)) ⟨x, hx, ?_⟩
      (conj_supportedOn h hs)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_thicken.mp hz
    have h₁ := hZ y hy
    have h₂ := Site.dist_triangle x y z
    rw [Site.dist_comm y z] at h₂
    omega
  | one => rw [mul_one, hl]; exact one_mem _
  | mul A B _ _ hA hB =>
    have e : prodOf l * (A * B) * (prodOf l)ᴴ =
        prodOf l * A * (prodOf l)ᴴ * (prodOf l * B * (prodOf l)ᴴ) := by
      calc prodOf l * (A * B) * (prodOf l)ᴴ = prodOf l * A * 1 * B * (prodOf l)ᴴ := by
            rw [mul_one]; simp only [mul_assoc]
        _ = _ := by rw [← hl']; simp only [mul_assoc]
    rw [e]
    exact mul_mem hA hB

/-! ### Inserting the gates of one color -/

/-- A site of the support of a gate. -/
def anchor (Z : Finset (Site L)) : Site L := if h : Z.Nonempty then h.choose else 0

omit [NeZero L] in
theorem dist_anchor_le (hZ : DiamLE Z r) {z : Site L} (hz : z ∈ Z) : Site.dist (anchor Z) z ≤ r := by
  have h : Z.Nonempty := ⟨z, hz⟩
  rw [anchor, dif_pos h]
  exact hZ _ h.choose_spec z hz

/-- The gates of a layer whose anchors have the property `p`. -/
def part (p : Site L → Bool) (l : List (Finset (Site L) × Op (Site L) q)) :
    List (Finset (Site L) × Op (Site L) q) := l.filter fun g => p (anchor g.1)

theorem part_mem_onSets (h : IsGates r l) (c : Site L → Bool) :
    prodOf (part c l) ∈ onSets (Near (fun x => c x = true) r) q := by
  refine list_prod_mem fun U hU => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
  obtain ⟨hg, hc⟩ := List.mem_filter.mp hg
  obtain ⟨h₁, h₂, h₃⟩ := h.2 g hg
  exact mem_onSets h₃ ⟨anchor g.1, hc, fun z hz => dist_anchor_le h₁ hz⟩ h₂

/-- The gates of a layer commute, so those of the new color can be put first. -/
theorem prodOf_part_or (h : IsGates r l) {p c : Site L → Bool} (hpc : ∀ x, c x = true → p x = false) :
    prodOf (part (fun x => p x || c x) l) = prodOf (part c l) * prodOf (part p l) := by
  have e₁ : (part (fun x => p x || c x) l).filter (fun g => c (anchor g.1)) = part c l := by
    rw [part, part, List.filter_filter]
    exact List.filter_congr fun g _ => by cases c (anchor g.1) <;> simp
  have e₂ : (part (fun x => p x || c x) l).filter (fun g => !c (anchor g.1)) = part p l := by
    rw [part, part, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases hc : c (anchor g.1)
    · simp
    · simp [hpc _ hc]
  have hp := (List.filter_append_perm (fun g => c (anchor g.1)) (part (fun x => p x || c x) l)).symm
  rw [e₁, e₂] at hp
  have := (hp.map Prod.snd).prod_eq' (h.filter _).commute
  rwa [List.map_append, List.prod_append] at this

/-- **Insertion of one color.** Insert the gates with anchors in `c` into the product of the gates with
anchors in `p`, all at their original positions. This multiplies the product by unitaries that are
supported in balls of radius `d.sum` around sites of `c`. -/
theorem exists_insert {ls : List (List (Finset (Site L) × Op (Site L) q))} {d : List ℕ}
    (h : List.Forall₂ (fun l r => IsGates r l) ls d) {p c : Site L → Bool}
    (hpc : ∀ x, c x = true → p x = false) :
    ∃ B ∈ onSets (Near (fun x => c x = true) d.sum) q,
      (ls.map fun l => prodOf (part (fun x => p x || c x) l)).prod =
        B * (ls.map fun l => prodOf (part p l)).prod := by
  induction h with
  | nil => exact ⟨1, one_mem _, by simp⟩
  | @cons l r ls d hl _ ih =>
    obtain ⟨B, hB, e⟩ := ih
    refine ⟨prodOf (part c l) * (prodOf (part p l) * B * (prodOf (part p l))ᴴ), mul_mem ?_ ?_, ?_⟩
    · refine onSets_mono (fun Z ⟨x, hx, hZ⟩ => ⟨Z, ⟨x, hx, fun z hz => ?_⟩, subset_rfl⟩)
        (part_mem_onSets hl c)
      rw [List.sum_cons]
      exact (hZ z hz).trans (Nat.le_add_right _ _)
    · rw [List.sum_cons]
      exact conj_mem_onSets (hl.filter _) hB
    · have h₁ : (prodOf (part p l))ᴴ * prodOf (part p l) = 1 :=
        Unitary.star_mul_self_of_mem (hl.filter _).unitary
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, e, prodOf_part_or hl hpc]
      calc prodOf (part c l) * prodOf (part p l) * (B * (ls.map fun l => prodOf (part p l)).prod)
          = prodOf (part c l) * (prodOf (part p l) * B * 1) *
              (ls.map fun l => prodOf (part p l)).prod := by rw [mul_one]; simp only [mul_assoc]
        _ = _ := by rw [← h₁]; simp only [mul_assoc]

end Layers

/-! ### Three colors of bricks -/

section Bricks

/-- The next arc around the cycle. -/
def next (n f : ℕ) : ℕ := if f + 1 = n then 0 else f + 1

/-- A brick consists of two neighboring tiles in one row, and odd rows are shifted by one tile. This
is the row of the brick that contains the tile `k`, and its position in the row. -/
def brick (n : ℕ) (k : ℕ × ℕ) : ℕ × ℕ :=
  (k.1, if k.1 % 2 = 0 then k.2 / 2 else if k.2 + 1 = n then 0 else (k.2 + 1) / 2)

/-- The column of the first tile of a brick. -/
def first (n : ℕ) (i : ℕ × ℕ) : ℕ :=
  if i.1 % 2 = 0 then 2 * i.2 else if i.2 = 0 then n - 1 else 2 * i.2 - 1

/-- The color of a brick. -/
def brickColor (i : ℕ × ℕ) : ℕ := (i.2 + i.1 % 2) % 3

variable {n : ℕ} {k k' : ℕ × ℕ}

theorem first_lt (hn : 6 ∣ n) (hk : k ∈ tileIndices n) :
    first n (brick n k) < n ∧ next n (first n (brick n k)) < n := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨hb, ha⟩ := mem_tileIndices.mp hk
  simp only [brick, first, next]
  split_ifs <;> omega

/-- A brick consists of its first tile and the next one. -/
theorem brick_eq_iff (hn : 6 ∣ n) (hk : k ∈ tileIndices n) (hk' : k' ∈ tileIndices n) :
    brick n k' = brick n k ↔ k'.1 = k.1 ∧
      (k'.2 = first n (brick n k) ∨ k'.2 = next n (first n (brick n k))) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨b, a⟩ := k
  obtain ⟨b', a'⟩ := k'
  obtain ⟨hb, ha⟩ := mem_tileIndices.mp hk
  obtain ⟨hb', ha'⟩ := mem_tileIndices.mp hk'
  simp only [brick, first, next, Prod.mk.injEq] at hb ha hb' ha' ⊢
  refine and_congr_right fun h => ?_
  subst h
  split_ifs <;> omega

/-- Different bricks of one color are not neighbors. -/
theorem brick_eq_of_color (hn : 6 ∣ n) (hk : k ∈ tileIndices n) (hk' : k' ∈ tileIndices n)
    (hc : brickColor (brick n k) = brickColor (brick n k'))
    (h₁ : arcDist n k.1 k'.1 ≤ 1) (h₂ : arcDist n k.2 k'.2 ≤ 1) : brick n k = brick n k' := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨b, a⟩ := k
  obtain ⟨b', a'⟩ := k'
  obtain ⟨hb, ha⟩ := mem_tileIndices.mp hk
  obtain ⟨hb', ha'⟩ := mem_tileIndices.mp hk'
  have h₁ := (arcDist_le_one_iff hb hb').mp h₁
  have h₂ := (arcDist_le_one_iff ha ha').mp h₂
  simp only [brick, brickColor, Prod.mk.injEq] at hc hb ha hb' ha' h₁ h₂ ⊢
  constructor
  · split_ifs at hc <;> omega
  · split_ifs at hc ⊢ <;> omega

/-- The points of two consecutive arcs. -/
theorem exists_lt_add_iff {L : ℕ} [NeZero L] (hn : 1 ≤ n) {f : ℕ} (hf : f < n) (hf' : next n f < n)
    {x : ZMod L} : (∃ i < arcLen L n f + arcLen L n (next n f),
      (arcStart L n f : ZMod L) + (i : ZMod L) = x) ↔ arcIdx n x = f ∨ arcIdx n x = next n f := by
  have e : (arcStart L n f : ZMod L) + (arcLen L n f : ZMod L) = (arcStart L n (next n f) : ZMod L) := by
    rw [← Nat.cast_add, arcStart_add_arcLen, next]
    split_ifs with h
    · rw [h, arcStart_self hn, arcStart_zero, ZMod.natCast_self, Nat.cast_zero]
    · rfl
  rw [arcIdx_eq_iff_exists hn hf, arcIdx_eq_iff_exists hn hf', ← e]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases lt_or_ge i (arcLen L n f) with h | h
    · exact .inl ⟨i, h, rfl⟩
    · refine .inr ⟨i - arcLen L n f, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' h]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨arcLen L n f + i, by omega, by rw [Nat.cast_add, add_assoc]⟩

end Bricks

end BlockGrouping

open BlockGrouping

/-- **Three colors.** The torus has a cover by boxes with sides at most `12 (1 + D)`. Boxes of one color
are equal or disjoint, and the box of a site contains its ball of radius `D`. The boxes are bricks that
are enlarged by `D` on all sides. A torus of side less than `6 (2 D + 1)` is a single box. -/
theorem exists_three_colors (L D : ℕ) [NeZero L] :
    ∃ (color : Site L → Fin 3) (region : Site L → Finset (Site L)),
      (∀ x y, Site.dist x y ≤ D → y ∈ region x) ∧
      (∀ x y, color x = color y → region x = region y ∨ Disjoint (region x) (region y)) ∧
      ∀ x, BoxLE (region x) (12 * (1 + D)) := by
  rcases lt_or_ge L (6 * (2 * D + 1)) with hL | hL
  · exact ⟨fun _ => 0, fun _ => univ, fun _ _ _ => mem_univ _, fun _ _ _ => .inl rfl,
      fun _ => BoxLE.univ.mono (by omega)⟩
  obtain ⟨n, hn6, hn, hnL, hw, hw'⟩ := exists_arc_number_dvd (m := 6) (by omega) (by omega) hL
  let β (x : Site L) : ℕ × ℕ := brick n (tileIdx n x)
  -- the brick `i` and its enlargement
  let a₁ (i : ℕ × ℕ) : ZMod L := (arcStart L n i.1 : ℕ)
  let a₂ (i : ℕ × ℕ) : ZMod L := (arcStart L n (first n i) : ℕ)
  let s₁ (i : ℕ × ℕ) : ℕ := arcLen L n i.1
  let s₂ (i : ℕ × ℕ) : ℕ := arcLen L n (first n i) + arcLen L n (next n (first n i))
  have hs₁ (i : ℕ × ℕ) : L / n ≤ s₁ i ∧ s₁ i ≤ L / n + 1 := ⟨le_arcLen L n _, arcLen_le hn L _⟩
  have hs₂ (i : ℕ × ℕ) : L / n ≤ s₂ i ∧ s₂ i ≤ 2 * (L / n + 1) := by
    have h₁ := le_arcLen L n (first n i)
    have h₂ := arcLen_le hn L (first n i)
    have h₃ := arcLen_le hn L (next n (first n i))
    simp only [s₂]
    omega
  have hbox (x y : Site L) : y ∈ box (a₁ (β x)) (a₂ (β x)) (s₁ (β x)) (s₂ (β x)) ↔ β y = β x := by
    have hx := tileIdx_mem hn x
    obtain ⟨h₁, h₂⟩ := first_lt hn6 hx
    rw [brick_eq_iff hn6 hx (tileIdx_mem hn y), mem_box]
    change _ ↔ arcIdx n y.1 = arcIdx n x.1 ∧ (arcIdx n y.2 = _ ∨ arcIdx n y.2 = _)
    rw [arcIdx_eq_iff_exists hn (arcIdx_lt hn x.1), ← exists_lt_add_iff hn h₁ h₂]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩
    · rintro ⟨⟨i, hi, e₁⟩, j, hj, e₂⟩
      exact ⟨i, hi, j, hj, Prod.ext e₁ e₂⟩
  have hbig (x z : Site L) : z ∈ box (a₁ (β x) - (D : ZMod L)) (a₂ (β x) - (D : ZMod L))
      (s₁ (β x) + 2 * D) (s₂ (β x) + 2 * D) ↔ ∃ y, β y = β x ∧ supDist z y ≤ D := by
    have h₁ := hs₁ (β x)
    have h₂ := hs₂ (β x)
    rw [mem_box_enlarge (by omega) (by omega)]
    exact exists_congr fun y => and_congr_left fun _ => hbox x y
  refine ⟨fun x => ⟨brickColor (β x), Nat.mod_lt _ (by omega)⟩, fun x => box (a₁ (β x) - (D : ZMod L))
    (a₂ (β x) - (D : ZMod L)) (s₁ (β x) + 2 * D) (s₂ (β x) + 2 * D), fun x y h => ?_,
    fun x y hc => ?_, fun x => ?_⟩
  · refine (hbig x y).mpr ⟨x, rfl, (supDist_le_dist y x).trans ?_⟩
    rwa [Site.dist_comm]
  · have hc : brickColor (β x) = brickColor (β y) := Fin.ext_iff.mp hc
    by_cases hxy : β x = β y
    · left
      dsimp only
      rw [hxy]
    · refine .inr (disjoint_left.mpr fun z hz hz' => hxy ?_)
      obtain ⟨x', hx', h₁⟩ := (hbig x z).mp hz
      obtain ⟨y', hy', h₂⟩ := (hbig y z).mp hz'
      have h₃ := SeparatedSigns.supDist_triangle x' z y'
      rw [SeparatedSigns.supDist_comm x' z] at h₃
      have h₄ : cyc (x'.1 - y'.1) ≤ supDist x' y' := le_max_left _ _
      have h₅ : cyc (x'.2 - y'.2) ≤ supDist x' y' := le_max_right _ _
      rw [← hx', ← hy']
      refine brick_eq_of_color hn6 (tileIdx_mem hn x') (tileIdx_mem hn y') ?_
        (arcDist_le_of_cyc_le hn (by omega)) (arcDist_le_of_cyc_le hn (by omega))
      change brickColor (β x') = brickColor (β y')
      rw [hx', hy', hc]
  · have h₁ := hs₁ (β x)
    have h₂ := hs₂ (β x)
    exact .of_box _ _ (by omega) (by omega) (by omega) (by omega)

/-! ### Lemma 2 -/

variable {L q : ℕ} [NeZero L]

/-- **Lemma 2 with boxes.** A product of layers of unitaries on disjoint supports with diameters `d` is
exactly a product of three layers of unitaries on disjoint boxes of side `12 (1 + D)`, where `D` is the
sum of the diameters. -/
theorem box_grouping {Us : List (Op (Site L) q)} {d : List ℕ}
    (h : List.Forall₂ (fun U r => IsBlockLayer r U) Us d) :
    ∃ B₁ B₂ B₃ : Op (Site L) q, IsBoxLayer (12 * (1 + d.sum)) B₁ ∧
      IsBoxLayer (12 * (1 + d.sum)) B₂ ∧ IsBoxLayer (12 * (1 + d.sum)) B₃ ∧
      Us.prod = B₁ * B₂ * B₃ := by
  obtain ⟨ls, hls, rfl⟩ : ∃ ls : List (List (Finset (Site L) × Op (Site L) q)),
      List.Forall₂ (fun l r => IsGates r l) ls d ∧ Us = ls.map prodOf := by
    induction h with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons hU _ ih =>
      obtain ⟨ls, hls, rfl⟩ := ih
      obtain ⟨l, h₁, h₂, rfl⟩ := hU
      exact ⟨l :: ls, .cons ⟨h₁, h₂⟩ hls, rfl⟩
  obtain ⟨color, region, hball, hdisj, hside⟩ := exists_three_colors L d.sum
  -- all insertions of one color form a layer of blocks
  have key (i : Fin 3) (B : Op (Site L) q)
      (hB : B ∈ onSets (Near (fun x => decide (color x = i) = true) d.sum) q) :
      IsBoxLayer (12 * (1 + d.sum)) B := by
    set R : Finset (Finset (Site L)) := ({x | color x = i} : Finset (Site L)).image region with hR
    have hmem (Z : Finset (Site L)) (hZ : Z ∈ R) : ∃ x, color x = i ∧ region x = Z := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hZ
      exact ⟨x, (mem_filter_univ x).mp hx, rfl⟩
    have hRd : (R : Set (Finset (Site L))).Pairwise Disjoint := by
      intro Z hZ Z' hZ' hne
      obtain ⟨x, hx, rfl⟩ := hmem Z hZ
      obtain ⟨y, hy, rfl⟩ := hmem Z' hZ'
      exact (hdisj x y (hx.trans hy.symm)).resolve_left hne
    obtain ⟨f, hf, rfl⟩ := exists_blocks hRd (onSets_mono (P' := (· ∈ R)) (fun Z ⟨x, hx, hZ⟩ =>
      ⟨region x, mem_image.mpr ⟨x, (mem_filter_univ x).mpr (of_decide_eq_true hx), rfl⟩,
        fun z hz => hball x z (hZ z hz)⟩) hB)
    refine ⟨R.toList.map fun Z => (Z, f Z), ?_, fun g hg => ?_, by rw [List.map_map]; rfl⟩
    · rw [List.pairwise_map]
      exact R.nodup_toList.pairwise_of_forall_ne fun Z hZ Z' hZ' hne =>
        hRd (mem_toList.mp hZ) (mem_toList.mp hZ') hne
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      have hZ := mem_toList.mp hZ
      obtain ⟨x, -, rfl⟩ := hmem Z hZ
      exact ⟨hside x, hf _ hZ⟩
  -- insert the gates color by color
  let c (i : Fin 3) (x : Site L) : Bool := decide (color x = i)
  obtain ⟨B₁, h₁, e₁⟩ := exists_insert hls (p := fun _ => false) (c := c 0) fun _ _ => rfl
  obtain ⟨B₂, h₂, e₂⟩ := exists_insert hls (p := fun x => false || c 0 x) (c := c 1) fun x hx => by
    simp only [c, decide_eq_true_eq] at hx
    simp [c, hx]
  obtain ⟨B₃, h₃, e₃⟩ := exists_insert hls (p := fun x => (false || c 0 x) || c 1 x) (c := c 2)
    fun x hx => by
      simp only [c, decide_eq_true_eq] at hx
      simp [c, hx]
  have hall : (fun x => ((false || c 0 x) || c 1 x) || c 2 x) = fun _ => true := by
    funext x
    have : ∀ i : Fin 3, (((false || decide (i = 0)) || decide (i = 1)) || decide (i = 2)) = true := by
      decide
    exact this (color x)
  have h₀ : (ls.map fun l => prodOf (part (fun _ => false) l)).prod = (1 : Op (Site L) q) := by
    simp [part, prodOf]
  rw [hall, e₂, e₁, h₀, mul_one] at e₃
  refine ⟨B₃, B₂, B₁, key 2 _ h₃, key 1 _ h₂, key 0 _ h₁, ?_⟩
  rw [mul_assoc, ← e₃]
  simp [part]

/-- **Lemma 2 (grouping a unitary frame).** A product of layers of unitaries on disjoint supports with
diameters `d` is exactly a product of three layers of block unitaries of diameter `C (1 + D)`, where `D`
is the sum of the diameters. The proof gives `C = 24`. -/
theorem block_grouping : ∃ C : ℕ, ∀ {L q : ℕ} [NeZero L] (Us : List (Op (Site L) q)) (d : List ℕ),
    List.Forall₂ (fun U r => IsBlockLayer r U) Us d →
    ∃ B₁ B₂ B₃ : Op (Site L) q, IsBlockLayer (C * (1 + d.sum)) B₁ ∧
      IsBlockLayer (C * (1 + d.sum)) B₂ ∧ IsBlockLayer (C * (1 + d.sum)) B₃ ∧
      Us.prod = B₁ * B₂ * B₃ := by
  refine ⟨24, fun Us d h => ?_⟩
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, e⟩ := box_grouping h
  rw [show 24 * (1 + d.sum) = 2 * (12 * (1 + d.sum)) by ring]
  exact ⟨B₁, B₂, B₃, h₁.isBlockLayer, h₂.isBlockLayer, h₃.isBlockLayer, e⟩

/-- A unitary frame of total diameter `D` has depth at most `exp(C (1 + D)²)`. -/
theorem hasDepth_of_blockLayers (hq : 0 < q) {Us : List (Op (Site L) q)} {d : List ℕ}
    (h : List.Forall₂ (fun U r => IsBlockLayer r U) Us d) :
    HasDepth (3 * (144 * q ^ 2) ^ (12 * (1 + d.sum)) ^ 2) Us.prod := by
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, e⟩ := box_grouping h
  rw [e]
  have h (B : Op (Site L) q) (hB : IsBoxLayer (12 * (1 + d.sum)) B) := depthOn_univ.mpr (hB.hasDepth hq)
  exact ((((h B₁ h₁).mul (h B₂ h₂)).mul (h B₃ h₃)).mono_depth (by omega)).hasDepth

end GibbsDepth
