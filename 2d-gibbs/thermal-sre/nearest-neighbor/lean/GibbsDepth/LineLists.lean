import GibbsDepth.LineLocality
import GibbsDepth.OrientedBase

/-!
# Lists of gates along lines

Many estimates contain a similarity `D ↦ N⁻¹ D N` by an ordered product `N` of gates which lie along boundedly
many lines and closed curves, see Lemmas 13 and 17 and Eq. (249). Two notions of cost are used for `N`.

* `AlongLines N X K s`, the hypothesis of `oriented_errors`: the gates in the cone of a set of diameter `d` in
  `X` cost at most `K (d + s)`.
* `ConeCost (P.near S₀) W N logCost κ l₀ l₁`, the hypothesis of `CoreHam.line_locality`: for `l₀ ≤ l ≤ l₁` the
  gates in the cone of the `l`-neighborhood of `S₀` and of the cores cost at most `κ l`, and beyond this
  neighborhood they cost at most `κ ρ` for each cell of side `ρ ~ l₁`.

This file derives both from one property `TameList` of the list. It is the condition on the product `G` in
Lemma 17, and it is closed under concatenation, sublists, inverses and adjoints.

## The definition

`TameList γ E T s N R K` describes a list `N` of small gates and of gates at the ends of lines.
* The supports of the small gates lie in the set `γ`, a neighborhood of the lines and curves. Every other gate
  acts in one of the end regions `E j`. These regions can be large, but there are few of them.
* A cone gets at most to the distance `R`, except that it can jump between two points within `R` of the same
  end.
* The gates that meet a set of diameter `d` cost at most `K (d + s)`, and those that meet the `T`-neighborhood
  of an end region cost at most `K s`. The margin `T ≥ R` is the same for all lists.

`Tame γ E T s S c l R K` is the same property for a list `l` of positions `i` with regions `S i` and costs
`c i`. By `Tame.gates` it gives `TameList` for all choices of gates in these regions with these costs. So it
has to be checked only once for the anchors of a schedule.

## Closure

`Tame.append`, `Tame.flatten`: radii and constants add up if different ends are farther apart than the total
radius. `Tame.sublist`, `Tame.reverse`, `Tame.anti`. For gates `TameList.map`, `map_symm`, `map_adj`,
`map_adj_symm`, `TameList.inverse` (the list for `ginv N`), `TameList.adjoint` (the list for `(gprod N)ᴴ`) and
the ratio lists `Tame.ratio`, `TameList.ratio`, `GateRule.tameList_ratio`.

## Sources

* Small positions: `Tame.of_cells`, with boundedly many cells along the lines and a bounded cost for each
  cell, `TameList.of_layers`, `AlongLines.tameList`, or `Tame.of_small`. The radius of the cones, `ReachLE`,
  follows from layers (`ReachLE.of_layers`) or from the layout of a schedule (`ReachLE.of_layout`). By
  `Tame.withEnds` the list can be combined with lists that have ends.
* Positions at the ends of lines: `Tame.of_ends`.
* `Tame.patchwork`: the steps of a patchwork and the restricted suffixes in Eq. (250).
* `Scales.tame_steps`, `OrientedBase.exists_tame_right`, `OrientedBase.exists_tameList_ratio`: the steps of
  the restoration, the right gates of Lemma 13, and the right ratio of a cut. The hypothesis `Scales.FewCells`
  on the number of cells holds along horizontal and vertical lines, see `Scales.fewCells_lines` and
  `Scales.fewCells_cut`.

## Results

* `TameList.alongLines`: the property `AlongLines`.
* `TameList.coneCost`: the property `ConeCost` for the regions `P.near S₀`, if the small gates satisfy the
  few-balls condition. `TameList.coneCost_of_diamLE` is the case without cores and ends.
* `Tame.sum_le`, `Tame.sum_le_of_ends`, `TameList.norm_le`: the total cost and the norm of the product.
  `TameList.costOn_cone_le_of_inBalls`: the cost of the similarity for operators on any set.

## The few-balls condition

`FewBalls γ S n C l₀ l₁`: for `l₀ ≤ l ≤ l₁` the points of `γ` within distance `l` of `S` lie in `n` balls of
radius `C l`. For `ConeCost` the set `S` consists of `S₀` and of the cores.
* `FewBalls.of_tips`: one ball for each end of a line. `FewBalls.of_height`, `FewBalls.of_rays` are the
  versions with a height function.
* `FewBalls.of_long`: the set `S₀` can be long, for instance a strip along a whole line, if it is close to the
  line only near the cores.
* `FewBalls.of_diamLE`: a small set `S`. `FewBalls.of_far`: a curve far from `S`. `FewBalls.union_left` and
  `FewBalls.union_right`: several curves and several sets.

## Typical use

Let the anchors at the seams of an opened disk be a list of small anchors, followed by anchors at the ends of
lines and by further small anchors. Apply `Tame.of_cells` and `Tame.withEnds` to the first and to the last
part, and `Tame.of_ends` to the second part. Then `Tame.append` and `Tame.patchwork` give the lists of the
steps, and `Tame.sublist` gives the parts reached from a cut. The geometry enters only through the few-balls
condition for the cores, by `FewBalls.inBalls_end` in `Tame.withEnds` and by `FewBalls.of_long` in
`TameList.coneCost`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open OrientedBase Schedule

/-! ### Costs and reached sets of positions -/

section Cost
variable {V ι κ : Type*} [DecidableEq V] {S S' : ι → Finset V} {c c' : ι → ℝ} {l l' : List ι}
  {A B Z Z' : Finset V}

/-- The total cost of the positions `i` in the list `l` whose regions `S i` meet the set `A`. For a list of
gates take `S = Gate.supp` and `c = logCost`. -/
def costOn (S : ι → Finset V) (c : ι → ℝ) (l : List ι) (A : Finset V) : ℝ :=
  ((l.filter fun i => decide (¬ Disjoint (S i) A)).map c).sum

/-- The set reached from `Z` along a list of positions `i` with regions `S i`: the set `Z` and the regions of
the positions in `reached`. For a list of gates this is `cone`, see `LineLists.reachOf_supp`. -/
def reachOf (S : ι → Finset V) (l : List ι) (Z : Finset V) : Finset V :=
  Z ∪ suppUnion S (reached S (fun _ => False) l Z)

namespace LineLists

@[simp] theorem costOn_nil : costOn S c [] A = 0 := rfl

theorem costOn_cons (i : ι) (l : List ι) :
    costOn S c (i :: l) A = (if Disjoint (S i) A then 0 else c i) + costOn S c l A := by
  by_cases h : Disjoint (S i) A
  · rw [costOn, List.filter_cons_of_neg (by simpa using h), if_pos h, zero_add]; rfl
  · rw [costOn, List.filter_cons_of_pos (by simpa using h), if_neg h, List.map_cons, List.sum_cons]; rfl

theorem costOn_empty : costOn S c l ∅ = 0 := by
  rw [costOn, List.filter_eq_nil_iff.mpr (by simp)]; rfl

theorem costOn_append : costOn S c (l ++ l') A = costOn S c l A + costOn S c l' A := by
  rw [costOn, List.filter_append, List.map_append, List.sum_append]; rfl

theorem costOn_reverse : costOn S c l.reverse A = costOn S c l A := by
  rw [costOn, List.filter_reverse, List.map_reverse, List.sum_reverse]; rfl

theorem costOn_map (f : κ → ι) (l : List κ) :
    costOn S c (l.map f) A = costOn (fun k => S (f k)) (fun k => c (f k)) l A := by
  rw [costOn, List.filter_map, List.map_map]; rfl

theorem costOn_sublist (hc : ∀ i ∈ l, 0 ≤ c i) (h : l'.Sublist l) : costOn S c l' A ≤ costOn S c l A :=
  List.Sublist.sum_le_sum ((h.filter _).map _) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hc i (List.mem_filter.mp hi).1

/-- Smaller regions and smaller costs. -/
theorem costOn_le_costOn (hc : ∀ i ∈ l, 0 ≤ c i) (hS : ∀ i ∈ l, S' i ⊆ S i) (h : ∀ i ∈ l, c' i ≤ c i) :
    costOn S' c' l A ≤ costOn S c l A := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [costOn_cons, costOn_cons]
    refine add_le_add ?_ (ih (fun j hj => hc j (List.mem_cons_of_mem i hj))
      (fun j hj => hS j (List.mem_cons_of_mem i hj)) fun j hj => h j (List.mem_cons_of_mem i hj))
    have hi : i ∈ i :: l := List.mem_cons_self
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hc i hi
    · exact absurd (disjoint_of_subset_left (hS i hi) h2) h1
    · exact h i hi

/-- **Covering.** If every region that meets `A` meets `B₀` or one of the sets `B k`, the costs add up. -/
theorem costOn_le_add_sum (hc : ∀ i ∈ l, 0 ≤ c i) {B₀ : Finset V} {I : Finset κ} {B : κ → Finset V}
    (h : ∀ i ∈ l, ¬ Disjoint (S i) A → ¬ Disjoint (S i) B₀ ∨ ∃ k ∈ I, ¬ Disjoint (S i) (B k)) :
    costOn S c l A ≤ costOn S c l B₀ + ∑ k ∈ I, costOn S c l (B k) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hc j (List.mem_cons_of_mem i hj)) fun j hj => h j (List.mem_cons_of_mem i hj)
    have h0 : ∀ D : Finset V, 0 ≤ if Disjoint (S i) D then 0 else c i := fun D => by
      split_ifs
      exacts [le_rfl, hc i List.mem_cons_self]
    have h1 : (if Disjoint (S i) A then 0 else c i) ≤ (if Disjoint (S i) B₀ then 0 else c i) +
        ∑ k ∈ I, if Disjoint (S i) (B k) then 0 else c i := by
      by_cases h2 : Disjoint (S i) A
      · rw [if_pos h2]
        exact add_nonneg (h0 B₀) (sum_nonneg fun k _ => h0 (B k))
      · rw [if_neg h2]
        rcases h i List.mem_cons_self h2 with h3 | ⟨k, hk, h3⟩
        · rw [if_neg h3]
          exact le_add_of_nonneg_right (sum_nonneg fun k _ => h0 (B k))
        · have h4 := single_le_sum (fun k _ => h0 (B k)) hk
          rw [if_neg h3] at h4
          exact h4.trans (le_add_of_nonneg_left (h0 B₀))
    simp only [costOn_cons, sum_add_distrib]
    linarith

theorem costOn_le_sum (hc : ∀ i ∈ l, 0 ≤ c i) {I : Finset κ} {B : κ → Finset V}
    (h : ∀ i ∈ l, ¬ Disjoint (S i) A → ∃ k ∈ I, ¬ Disjoint (S i) (B k)) :
    costOn S c l A ≤ ∑ k ∈ I, costOn S c l (B k) := by
  have h1 := costOn_le_add_sum hc (B₀ := ∅) (I := I) (B := B) fun i hi hA => Or.inr (h i hi hA)
  rwa [costOn_empty, zero_add] at h1

theorem costOn_mono (hc : ∀ i ∈ l, 0 ≤ c i) (h : ∀ i ∈ l, ¬ Disjoint (S i) A → ¬ Disjoint (S i) B) :
    costOn S c l A ≤ costOn S c l B := by
  have h1 := costOn_le_add_sum hc (B₀ := B) (I := (∅ : Finset ℕ)) (B := fun _ => ∅) fun i hi hA =>
    Or.inl (h i hi hA)
  rwa [sum_empty, add_zero] at h1

/-- If all regions meet `A`, the cost is the total cost. -/
theorem costOn_eq_sum (h : ∀ i ∈ l, ¬ Disjoint (S i) A) : costOn S c l A = (l.map c).sum := by
  rw [costOn, List.filter_eq_self.mpr fun i hi => decide_eq_true (h i hi)]

/-- **Counting cells.** The positions whose regions meet `A` belong to the cells in `Q`, and the positions in
one cell cost at most `a`. -/
theorem costOn_le_card_mul [DecidableEq κ] (hc : ∀ i ∈ l, 0 ≤ c i) {cell : ι → κ} {Q : Finset κ} {a : ℝ}
    (hQ : ∀ i ∈ l, ¬ Disjoint (S i) A → cell i ∈ Q)
    (h : ∀ k, ((l.filter fun i => decide (cell i = k)).map c).sum ≤ a) : costOn S c l A ≤ #Q * a := by
  rw [costOn, sum_eq_sum_cells cell c (T := Q) fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    exact hQ i h1 (of_decide_eq_true h2), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun k _ => le_trans ?_ (h k)
  refine List.Sublist.sum_le_sum ((List.filter_sublist.filter _).map _) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hc i (List.mem_filter.mp hi).1

/-! #### Reached sets -/

theorem reachOf_nil : reachOf S [] Z = Z := by simp [reachOf]

theorem reachOf_map (f : κ → ι) (l : List κ) :
    reachOf S (l.map f) Z = reachOf (fun k => S (f k)) l Z := by
  rw [reachOf, reached_map, suppUnion_map]; rfl

theorem reachOf_append : reachOf S (l ++ l') Z = reachOf S l' (reachOf S l Z) := by
  rw [reachOf, reached_append, suppUnion_append, ← union_assoc]; rfl

theorem reachOf_mono (h : l'.Sublist l) (hZ : Z ⊆ Z') (hS : ∀ i ∈ l', S' i ⊆ S i) :
    reachOf S' l' Z ⊆ reachOf S l Z' := suppUnion_reached_subset h hZ hS fun _ _ => id

/-- A set that contains every region which it meets is not left. -/
theorem reachOf_subset_of_closed {W : Finset V} (hZ : Z ⊆ W) (h : ∀ i ∈ l, ¬ Disjoint (S i) W → S i ⊆ W) :
    reachOf S l Z ⊆ W := by
  induction l generalizing Z with
  | nil => rwa [reachOf_nil]
  | cons i l ih =>
    have ih := fun Z hZ => ih (Z := Z) hZ fun j hj => h j (List.mem_cons_of_mem i hj)
    by_cases hi : Disjoint (S i) Z
    · rw [reachOf, reached_cons_of_neg (by simpa using hi)]
      exact ih Z hZ
    · rw [reachOf, reached_cons_of_pos (Or.inr hi), suppUnion_cons, ← union_assoc]
      exact ih _ (union_subset hZ (h i List.mem_cons_self fun h1 => hi (disjoint_of_subset_right hZ h1)))

variable [Fintype V]

theorem reachOf_supp {q : ℕ} (N : List (Gate V q)) (Z : Finset V) : reachOf Gate.supp N Z = cone N Z := by
  rw [reachOf, cone_eq_union, hit_eq_reached]

theorem reachOf_eq_cone (S : ι → Finset V) (l : List ι) (Z : Finset V) :
    reachOf S l Z = cone (l.map fun i => (Gate.idle (S i) : Gate V 0)) Z :=
  (cone_map (fun i => (Gate.idle (S i) : Gate V 0)) l Z).symm

theorem mem_reachOf {x : V} : x ∈ reachOf S l Z ↔ ∃ y ∈ Z, x ∈ reachOf S l {y} := by
  simp only [reachOf_eq_cone]; exact mem_cone

/-- **Duality.** If `x` is reached from `y`, then `y` is reached from `x` along the reversed list. -/
theorem mem_reachOf_comm {x y : V} : x ∈ reachOf S l {y} ↔ y ∈ reachOf S l.reverse {x} := by
  simp only [reachOf_eq_cone, List.map_reverse]; exact mem_cone_comm

/-- The gates that are hit are among those that meet the cone. -/
theorem sum_hit_le_costOn {q : ℕ} (N : List (Gate V q)) (Z : Finset V) :
    ((hit N Z).map logCost).sum ≤ costOn Gate.supp logCost N (cone N Z) :=
  sum_hit_le (fun g _ => logCost_nonneg g) Subset.rfl

/-- The gates that meet `Z` are hit from `Z`. -/
theorem costOn_le_sum_hit {q : ℕ} (N : List (Gate V q)) (Z : Finset V) :
    costOn Gate.supp logCost N Z ≤ ((hit N Z).map logCost).sum := by
  have key : (N.filter fun g => decide (¬ Disjoint g.supp Z)).Sublist (hit N Z) := by
    induction N with
    | nil => simp
    | cons g N ih =>
      by_cases h : Disjoint g.supp Z
      · rw [List.filter_cons_of_neg (by simpa using h), hit_cons_of_disjoint h]
        exact ih
      · rw [List.filter_cons_of_pos (by simpa using h), hit_cons_of_not_disjoint h]
        exact (ih.trans (hit_sublist_hit (List.Sublist.refl N) subset_union_left)).cons₂ g
  refine List.Sublist.sum_le_sum (key.map _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
  exact logCost_nonneg g

theorem logCost_adj {q : ℕ} (g : Gate V q) : logCost g.adj = logCost g := by
  simp only [logCost, Gate.adj, l2_opNorm_conjTranspose]

end LineLists

end Cost

open LineLists

/-! ### Few balls -/

section Balls
variable {L : ℕ} [NeZero L] {ι : Type*}

/-- The set `A` is contained in at most `n` balls of radius `r`. -/
def InBalls (A : Finset (Site L)) (n r : ℕ) : Prop :=
  ∃ 𝒞 : Finset (Site L), #𝒞 ≤ n ∧ A ⊆ thicken 𝒞 r

/-- **The few-balls condition.** For the radii `l` between `l₀` and `l₁` the points of `γ` at distance at most
`l` from `S` lie in at most `n` balls of radius `C l`. -/
def FewBalls (γ S : Finset (Site L)) (n C l₀ l₁ : ℕ) : Prop :=
  ∀ l, l₀ ≤ l → l ≤ l₁ → InBalls (γ ∩ thicken S l) n (C * l)

namespace LineLists
variable {A B : Finset (Site L)} {n m r r' : ℕ}

theorem thicken_union (A B : Finset (Site L)) (r : ℕ) : thicken (A ∪ B) r = thicken A r ∪ thicken B r := by
  ext x; simp [mem_thicken, or_and_right, exists_or]

theorem nbhd_eq_thicken (A : Finset (Site L)) (r : ℕ) : nbhd A r = thicken A r := by
  ext x; simp only [mem_nbhd, mem_thicken, Site.dist_comm x]

theorem thicken_zero (A : Finset (Site L)) : thicken A 0 = A := by rw [← nbhd_eq_thicken, nbhd_zero]

theorem thicken_thicken (A : Finset (Site L)) (r r' : ℕ) : thicken (thicken A r) r' = thicken A (r + r') := by
  rw [← nbhd_eq_thicken, ← nbhd_eq_thicken, nbhd_nbhd, nbhd_eq_thicken]

theorem diamLE_ball (x : Site L) (r : ℕ) : DiamLE (thicken {x} r) (2 * r) := by
  simpa using (GateCalculus.diamLE_singleton x 0).thicken r

theorem mem_ball_iff {x y : Site L} : x ∈ thicken {y} r ↔ Site.dist x y ≤ r := by simp [mem_thicken]

/-- The region `Ω_l` of `LineLocality.lean` is the neighborhood of one set. -/
theorem near_eq_thicken {q r₀ : ℕ} {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
    (S₀ : Finset (Site L)) (l : ℕ) : P.near S₀ l = thicken (S₀ ∪ P.cores) l := (thicken_union _ _ _).symm

end LineLists

namespace InBalls
variable {A A' B : Finset (Site L)} {n n' m r r' : ℕ}

theorem mono (h : InBalls A n r) (hA : A' ⊆ A) (hn : n ≤ n') (hr : r ≤ r') : InBalls A' n' r' := by
  obtain ⟨𝒞, h1, h2⟩ := h
  exact ⟨𝒞, h1.trans hn, (hA.trans h2).trans (thicken_mono Subset.rfl hr)⟩

theorem empty (n r : ℕ) : InBalls (∅ : Finset (Site L)) n r := ⟨∅, by simp, empty_subset _⟩

/-- A set of diameter `r` lies in one ball. -/
theorem of_diamLE (h : DiamLE A r) : InBalls A 1 r := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact empty 1 r
  · exact ⟨{x}, by simp, fun y hy => mem_ball_iff.mpr (h y hy x hx)⟩

theorem union (h : InBalls A n r) (h' : InBalls B m r) : InBalls (A ∪ B) (n + m) r := by
  obtain ⟨𝒞, h1, h2⟩ := h
  obtain ⟨𝒞', h1', h2'⟩ := h'
  refine ⟨𝒞 ∪ 𝒞', (card_union_le _ _).trans (add_le_add h1 h1'), ?_⟩
  rw [thicken_union]
  exact union_subset_union h2 h2'

/-- The numbers of the balls add up. -/
theorem biUnion {I : Finset ι} {A : ι → Finset (Site L)} {n : ι → ℕ} (h : ∀ i ∈ I, InBalls (A i) (n i) r) :
    InBalls (I.biUnion A) (∑ i ∈ I, n i) r := by
  classical
  induction I using Finset.induction_on with
  | empty => exact empty _ _
  | insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (h i (mem_insert_self i I)).union (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **Sets of bounded diameter** in place of balls. -/
theorem of_sets {I : Finset ι} {B : ι → Finset (Site L)} (hB : ∀ i ∈ I, DiamLE (B i) r)
    (hA : A ⊆ I.biUnion B) : InBalls A #I r := by
  have h := biUnion fun i hi => of_diamLE (hB i hi)
  rw [sum_const, smul_eq_mul, mul_one] at h
  exact h.mono hA le_rfl le_rfl

theorem thicken (h : InBalls A n r) (ρ : ℕ) : InBalls (thicken A ρ) n (r + ρ) := by
  obtain ⟨𝒞, h1, h2⟩ := h
  exact ⟨𝒞, h1, (thicken_mono h2 le_rfl).trans (thicken_thicken_subset _ _ _)⟩

/-- **The cost in few balls.** -/
theorem costOn_le (h : InBalls A n r) {S : ι → Finset (Site L)} {c : ι → ℝ} {l : List ι}
    (hc : ∀ i ∈ l, 0 ≤ c i) {a : ℝ} (ha : 0 ≤ a) (hcost : ∀ B, DiamLE B (2 * r) → costOn S c l B ≤ a) :
    costOn S c l A ≤ n * a := by
  obtain ⟨𝒞, h1, h2⟩ := h
  have h3 : costOn S c l A ≤ ∑ x ∈ 𝒞, costOn S c l (GibbsDepth.thicken {x} r) :=
    costOn_le_sum hc fun i _ hi => by
      obtain ⟨y, hy, hyA⟩ := not_disjoint_iff.mp hi
      obtain ⟨x, hx, hxy⟩ := mem_thicken.mp (h2 hyA)
      exact ⟨x, hx, not_disjoint_iff.mpr ⟨y, hy, mem_ball_iff.mpr hxy⟩⟩
  refine h3.trans ((sum_le_card_nsmul _ _ a fun x _ => hcost _ (diamLE_ball x r)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) ha

end InBalls

namespace FewBalls
variable {γ γ' S S' S₀ : Finset (Site L)} {n n' C C' C₁ C₂ a l₀ l₀' l₁ l₁' h w : ℕ}

theorem mono (hb : FewBalls γ S n C l₀ l₁) (hγ : γ' ⊆ γ) (hS : S' ⊆ S) (hn : n ≤ n') (hC : C ≤ C')
    (h₀ : l₀ ≤ l₀') (h₁ : l₁' ≤ l₁) : FewBalls γ' S' n' C' l₀' l₁' := fun l hl hl' =>
  (hb l (h₀.trans hl) (hl'.trans h₁)).mono (inter_subset_inter hγ (thicken_mono hS le_rfl)) hn
    (Nat.mul_le_mul_right l hC)

/-- A curve farther than `l₁` from `S`, for instance a closed curve around the cores. -/
theorem of_far (hfar : ∀ x ∈ γ, ∀ y ∈ S, l₁ < Site.dist x y) (n C l₀ : ℕ) : FewBalls γ S n C l₀ l₁ :=
  fun l _ hl => by
    have e : γ ∩ thicken S l = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      obtain ⟨y, hy, h3⟩ := mem_thicken.mp h2
      exact absurd (h3.trans hl) (not_le.mpr (hfar x h1 y hy))
    rw [e]
    exact InBalls.empty _ _

/-- **Several curves.** The numbers of the balls add up. -/
theorem union_left (hb : FewBalls γ S n C l₀ l₁) (hb' : FewBalls γ' S n' C l₀ l₁) :
    FewBalls (γ ∪ γ') S (n + n') C l₀ l₁ := fun l hl hl' => by
  rw [union_inter_distrib_right]
  exact (hb l hl hl').union (hb' l hl hl')

theorem biUnion_left {I : Finset ι} {γ : ι → Finset (Site L)} {n : ι → ℕ}
    (hb : ∀ i ∈ I, FewBalls (γ i) S (n i) C l₀ l₁) : FewBalls (I.biUnion γ) S (∑ i ∈ I, n i) C l₀ l₁ :=
  fun l hl hl' => by
    rw [biUnion_inter]
    exact InBalls.biUnion fun i hi => hb i hi l hl hl'

/-- **Several sets**, for instance `S₀` and the cores. -/
theorem union_right (hb : FewBalls γ S n C l₀ l₁) (hb' : FewBalls γ S' n' C l₀ l₁) :
    FewBalls γ (S ∪ S') (n + n') C l₀ l₁ := fun l hl hl' => by
  rw [thicken_union, inter_union_distrib_left]
  exact (hb l hl hl').union (hb' l hl hl')

/-- A neighborhood of the curve. -/
theorem thicken_left (hb : FewBalls γ S n C l₀ l₁) (hh : h ≤ a * l₀) (h₁ : l₁' + h ≤ l₁) :
    FewBalls (thicken γ h) S n (C * (a + 1) + a) l₀ l₁' := fun l hl hl' => by
  have h2 : h ≤ a * l := hh.trans (Nat.mul_le_mul_left a hl)
  refine ((hb (l + h) (by omega) (by omega)).thicken h).mono (fun x hx => ?_) le_rfl ?_
  · obtain ⟨h3, h4⟩ := mem_inter.mp hx
    obtain ⟨z, hz, h5⟩ := mem_thicken.mp h3
    obtain ⟨y, hy, h6⟩ := mem_thicken.mp h4
    have h7 := Site.dist_triangle z x y
    rw [Site.dist_comm z x] at h7
    exact mem_thicken.mpr ⟨z, mem_inter.mpr ⟨hz, mem_thicken.mpr ⟨y, hy, by omega⟩⟩, h5⟩
  · calc C * (l + h) + h ≤ C * (l + a * l) + a * l := by gcongr
      _ = _ := by ring

/-- A neighborhood of `S`. -/
theorem thicken_right (hb : FewBalls γ S n C l₀ l₁) (hh : h ≤ a * l₀) (h₁ : l₁' + h ≤ l₁) :
    FewBalls γ (thicken S h) n (C * (a + 1)) l₀ l₁' := fun l hl hl' => by
  have h2 : h ≤ a * l := hh.trans (Nat.mul_le_mul_left a hl)
  refine (hb (l + h) (by omega) (by omega)).mono (inter_subset_inter Subset.rfl ?_) le_rfl ?_
  · rw [thicken_thicken, add_comm]
  · calc C * (l + h) ≤ C * (l + a * l) := by gcongr
      _ = _ := by ring

/-- **A small set** `S`, for instance the support of a term, and any curve. -/
theorem of_diamLE (hS : DiamLE S (C * l₀)) (γ : Finset (Site L)) (l₁ : ℕ) :
    FewBalls γ S 1 (C + 1) l₀ l₁ := fun l hl _ => by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [thicken_empty, inter_empty]
    exact InBalls.empty _ _
  refine ⟨{z}, by simp, fun x hx => mem_ball_iff.mpr ?_⟩
  obtain ⟨y, hy, h1⟩ := mem_thicken.mp (mem_inter.mp hx).2
  have h2 := hS y hy z hz
  have h3 := Site.dist_triangle x y z
  have h4 : C * l₀ ≤ C * l := Nat.mul_le_mul_left C hl
  rw [add_mul, one_mul]
  omega

/-- A short curve. -/
theorem of_diamLE_left (hγ : DiamLE γ (C * l₀)) (S : Finset (Site L)) (l₁ : ℕ) : FewBalls γ S 1 C l₀ l₁ :=
  fun _ hl _ => (InBalls.of_diamLE hγ).mono inter_subset_left le_rfl (Nat.mul_le_mul_left C hl)

/-- **Lines with tips.** Suppose that every point of the lines is at most `C` times farther from one of the
`#I` tips than from `S`, up to a length `w`. The tip can depend on both points, so a line can have two tips.
Only pairs of points at distance at most `l₁` matter, so `S` can contain a long strip along a line. Then there
is one ball for each tip. -/
theorem of_tips {I : Finset ι} (tip : ι → Site L) (hw : w ≤ a * l₀)
    (ht : ∀ x ∈ γ, ∀ y ∈ S, Site.dist x y ≤ l₁ → ∃ i ∈ I, Site.dist x (tip i) ≤ C * (Site.dist x y + w)) :
    FewBalls γ S #I (C * (a + 1)) l₀ l₁ := fun l hl hl' => by
  refine ⟨I.image tip, card_image_le, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := mem_inter.mp hx
  obtain ⟨y, hy, h3⟩ := mem_thicken.mp h2
  obtain ⟨i, hi, h4⟩ := ht x h1 y hy (h3.trans hl')
  refine mem_thicken.mpr ⟨_, mem_image_of_mem _ hi, h4.trans ?_⟩
  calc C * (Site.dist x y + w) ≤ C * (l + a * l) := by gcongr; exact hw.trans (Nat.mul_le_mul_left a hl)
    _ = _ := by ring

/-- **Lines with heights.** The height `t x` of a point `x` is at most `C₁` times its distance from `S`, and
the points of height `t` are within `C₂ t` of the tips, up to a length `w`. -/
theorem of_height {I : Finset ι} (tip : ι → Site L) (t : Site L → ℕ) (hw : w ≤ a * l₀)
    (h₁ : ∀ x ∈ γ, ∀ y ∈ S, Site.dist x y ≤ l₁ → t x ≤ C₁ * (Site.dist x y + w))
    (h₂ : ∀ x ∈ γ, ∃ i ∈ I, Site.dist x (tip i) ≤ C₂ * (t x + w)) :
    FewBalls γ S #I (C₂ * (C₁ + 1) * (a + 1)) l₀ l₁ := of_tips tip hw fun x hx y hy hxy => by
  obtain ⟨i, hi, h3⟩ := h₂ x hx
  refine ⟨i, hi, h3.trans ?_⟩
  have h4 := h₁ x hx y hy hxy
  calc C₂ * (t x + w) ≤ C₂ * (C₁ * (Site.dist x y + w) + (Site.dist x y + w)) := by gcongr; omega
    _ = _ := by ring

/-- **Line ends with heights.** The curve consists of `#I` pieces with heights `t i`. The height is at most
`C₁` times the distance from `S`, and the points up to height `m` of one piece have diameter at most `C₂ m`,
up to a length `w`. -/
theorem of_rays {I : Finset ι} {ray : ι → Finset (Site L)} (hγ : γ ⊆ I.biUnion ray) (t : ι → Site L → ℕ)
    (hw : w ≤ a * l₀)
    (h₁ : ∀ i ∈ I, ∀ x ∈ ray i, ∀ y ∈ S, Site.dist x y ≤ l₁ → t i x ≤ C₁ * (Site.dist x y + w))
    (h₂ : ∀ i ∈ I, ∀ m : ℕ, DiamLE {x ∈ ray i | t i x ≤ m} (C₂ * (m + w))) :
    FewBalls γ S #I (C₂ * (C₁ * (a + 1) + a)) l₀ l₁ := fun l hl hl' => by
  have h3 : w ≤ a * l := hw.trans (Nat.mul_le_mul_left a hl)
  refine (InBalls.of_sets (fun i hi => h₂ i hi (C₁ * (l + w))) fun x hx => ?_).mono Subset.rfl le_rfl ?_
  · obtain ⟨h4, h5⟩ := mem_inter.mp hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hγ h4)
    obtain ⟨y, hy, h6⟩ := mem_thicken.mp h5
    refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hxi, (h₁ i hi x hxi y hy (h6.trans hl')).trans ?_⟩⟩
    gcongr
  · calc C₂ * (C₁ * (l + w) + w) ≤ C₂ * (C₁ * (l + a * l) + a * l) := by gcongr
      _ = _ := by ring

/-- **A long set**, for instance a strip `S₀` along a line, together with the cores `S`. Suppose that a site
`y` of `S₀` which is close to a point `x` of the curve is also close to `S`: its distance from `S` is at most
`C₁` times the distance of `x` and `y`, up to a length `w`. Only pairs at distance at most `l₁` matter. Then
the condition holds for `S₀ ∪ S` with the same number of balls as for `S`. -/
theorem of_long (hb : FewBalls γ S n C l₀ l₁') (hw : w ≤ a * l₀) (h₁ : (C₁ * (a + 1) + 1) * l₁ ≤ l₁')
    (hS₀ : ∀ y ∈ S₀, ∀ x ∈ γ, Site.dist x y ≤ l₁ → ∃ z ∈ S, Site.dist y z ≤ C₁ * (Site.dist x y + w)) :
    FewBalls γ (S₀ ∪ S) n (C * (C₁ * (a + 1) + 1)) l₀ l₁ := fun l hl hl' => by
  have h2 : l ≤ (C₁ * (a + 1) + 1) * l := Nat.le_mul_of_pos_left l (Nat.succ_pos _)
  refine (hb ((C₁ * (a + 1) + 1) * l) (hl.trans h2) ((Nat.mul_le_mul_left _ hl').trans h₁)).mono
    (fun x hx => ?_) le_rfl (le_of_eq (by ring))
  obtain ⟨hxγ, hx⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨hxγ, ?_⟩
  rw [thicken_union] at hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨y, hy, h3⟩ := mem_thicken.mp hx
    obtain ⟨z, hz, h4⟩ := hS₀ y hy x hxγ (h3.trans hl')
    have h5 := Site.dist_triangle x y z
    have h6 : C₁ * (Site.dist x y + w) ≤ C₁ * (l + a * l) := by
      gcongr
      exact hw.trans (Nat.mul_le_mul_left a hl)
    refine mem_thicken.mpr ⟨z, hz, ?_⟩
    calc Site.dist x z ≤ l + C₁ * (l + a * l) := by omega
      _ = _ := by ring
  · exact thicken_mono Subset.rfl h2 hx

/-- The part of the curve near an end region that lies in a neighborhood of `S`. This is the hypothesis of
`Tame.withEnds`. -/
theorem inBalls_end (hb : FewBalls γ S n C l₀ l₁) {E : Finset (Site L)} {T : ℕ} (hE : E ⊆ thicken S h)
    (h₀ : l₀ ≤ h + T) (h₁ : h + T ≤ l₁) : InBalls (γ ∩ thicken E T) n (C * (h + T)) :=
  (hb (h + T) h₀ h₁).mono (inter_subset_inter Subset.rfl
    ((thicken_mono hE le_rfl).trans (thicken_thicken_subset _ _ _))) le_rfl le_rfl

end FewBalls

end Balls

/-! ### The definition -/

/-- Different end regions are farther apart than `T`. -/
def EndsApart {L : ℕ} {J : Type*} (E : J → Finset (Site L)) (T : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, T < Site.dist x y

namespace EndsApart
variable {L : ℕ} {J : Type*} {E : J → Finset (Site L)} {T T' : ℕ}

theorem mono (h : EndsApart E T) (hT : T' ≤ T) : EndsApart E T' := fun i j hij x hx y hy =>
  hT.trans_lt (h i j hij x hx y hy)

theorem of_isEmpty [IsEmpty J] (E : J → Finset (Site L)) (T : ℕ) : EndsApart E T := fun i => isEmptyElim i

/-- Two points at distance at most `T` do not lie at different ends. -/
theorem eq_of_dist_le (h : EndsApart E T) {i j : J} {x y : Site L} (hx : x ∈ E i) (hy : y ∈ E j)
    (hxy : Site.dist x y ≤ T) : i = j := by
  by_contra hij
  exact absurd hxy (not_le.mpr (h i j hij x hx y hy))

end EndsApart

section Definition
variable {L : ℕ} [NeZero L] {J ι : Type*}

/-- **Positions along lines.** The position `i` of the list `l` has the region `S i` and the cost `c i`.
* `supp`: the region of a small position lies in `γ`, a neighborhood of the lines and curves. The other
  positions are at the ends of lines, and their regions lie in one of the end regions `E j`.
* `reach`: if `x` is reached from `y` along the list, then `x` and `y` are at distance at most `R`, or both
  are within `R` of the same end region. This condition is symmetric, so it holds for the reversed list as
  well. The form with sets is `Tame.reachOf_subset`.
* `cost`: the positions whose regions meet a set of diameter `d` cost at most `K (d + s)`.
* `cost_end`: those that meet the `T`-neighborhood of one end region cost at most `K s`. The margin `T` is the
  same for all lists, and an upper bound for the radii `R` in the results. -/
structure Tame (γ : Finset (Site L)) (E : J → Finset (Site L)) (T s : ℕ) (S : ι → Finset (Site L)) (c : ι → ℝ)
    (l : List ι) (R : ℕ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  cost_nonneg : ∀ i ∈ l, 0 ≤ c i
  supp : ∀ i ∈ l, S i ⊆ γ ∨ ∃ j, S i ⊆ E j
  reach : ∀ y, ∀ x ∈ reachOf S l {y},
    Site.dist x y ≤ R ∨ ∃ j, x ∈ thicken (E j) R ∧ y ∈ thicken (E j) R
  cost : ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d → costOn S c l A ≤ K * (d + s)
  cost_end : ∀ j, costOn S c l (thicken (E j) T) ≤ K * s

/-- **A list of gates along lines.** This is the condition on the product `G` in Lemma 17. The positions are
the gates, with their supports and least logarithmic costs, and `reachOf Gate.supp N Z` is `cone N Z`. -/
abbrev TameList {q : ℕ} (γ : Finset (Site L)) (E : J → Finset (Site L)) (T s : ℕ)
    (N : List (Gate (Site L) q)) (R : ℕ) (K : ℝ) : Prop := Tame γ E T s Gate.supp logCost N R K

/-- The empty family of end regions, for lists of small gates. -/
def noEnds (L : ℕ) : Empty → Finset (Site L) := Empty.elim

end Definition

/-! ### Closure -/

namespace Tame
variable {L : ℕ} [NeZero L] {J ι κ : Type*} {γ γ' : Finset (Site L)} {E : J → Finset (Site L)}
  {T T' s s' : ℕ} {S S' : ι → Finset (Site L)} {c c' : ι → ℝ} {l l' : List ι} {R R' : ℕ} {K K' : ℝ}

/-- The empty list. -/
theorem nil (γ : Finset (Site L)) (E : J → Finset (Site L)) (T s : ℕ) (S : ι → Finset (Site L)) (c : ι → ℝ)
    (R : ℕ) (hK : 0 ≤ K) : Tame γ E T s S c [] R K where
  nonneg := hK
  cost_nonneg _ hi := absurd hi List.not_mem_nil
  supp _ hi := absurd hi List.not_mem_nil
  reach y x hx := by
    rw [reachOf_nil, mem_singleton] at hx
    rw [hx, Site.dist_self]
    exact Or.inl (Nat.zero_le R)
  cost A d _ := by rw [costOn_nil]; positivity
  cost_end j := by rw [costOn_nil]; positivity

/-- All parameters except for the end regions can be relaxed. The margin can be decreased. -/
theorem mono (h : Tame γ E T s S c l R K) (hγ : γ ⊆ γ') (hT : T' ≤ T) (hs : s ≤ s') (hR : R ≤ R')
    (hK : K ≤ K') : Tame γ' E T' s' S c l R' K' where
  nonneg := h.nonneg.trans hK
  cost_nonneg := h.cost_nonneg
  supp i hi := (h.supp i hi).imp_left fun h1 => h1.trans hγ
  reach y x hx := (h.reach y x hx).imp (fun h1 => h1.trans hR) fun ⟨j, h1, h2⟩ =>
    ⟨j, thicken_mono Subset.rfl hR h1, thicken_mono Subset.rfl hR h2⟩
  cost A d hd := (h.cost A d hd).trans (by
    have := h.nonneg.trans hK
    gcongr)
  cost_end j := (costOn_mono h.cost_nonneg fun i _ hi hd =>
      hi (disjoint_of_subset_right (thicken_mono Subset.rfl hT) hd)).trans ((h.cost_end j).trans (by
    have := h.nonneg.trans hK
    gcongr))

theorem mono_const (h : Tame γ E T s S c l R K) (hK : K ≤ K') : Tame γ E T s S c l R K' :=
  h.mono Subset.rfl le_rfl le_rfl le_rfl hK

/-- **Sublists**, for instance the tail after a position, or the reached positions. -/
theorem sublist (h : Tame γ E T s S c l R K) (hl : l'.Sublist l) : Tame γ E T s S c l' R K where
  nonneg := h.nonneg
  cost_nonneg i hi := h.cost_nonneg i (hl.subset hi)
  supp i hi := h.supp i (hl.subset hi)
  reach y x hx := h.reach y x (reachOf_mono hl Subset.rfl (fun _ _ => Subset.rfl) hx)
  cost A d hd := (costOn_sublist h.cost_nonneg hl).trans (h.cost A d hd)
  cost_end j := (costOn_sublist h.cost_nonneg hl).trans (h.cost_end j)

/-- **Reversal.** No separate hypothesis on cones is needed, by the duality `mem_reachOf_comm`. -/
theorem reverse (h : Tame γ E T s S c l R K) : Tame γ E T s S c l.reverse R K where
  nonneg := h.nonneg
  cost_nonneg i hi := h.cost_nonneg i (List.mem_reverse.mp hi)
  supp i hi := h.supp i (List.mem_reverse.mp hi)
  reach y x hx := by
    rw [mem_reachOf_comm, List.reverse_reverse] at hx
    refine (h.reach x y hx).imp (fun h1 => ?_) fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩
    rwa [Site.dist_comm]
  cost A d hd := by rw [costOn_reverse]; exact h.cost A d hd
  cost_end j := by rw [costOn_reverse]; exact h.cost_end j

/-- **Concatenation.** The radii and the constants add up. The end regions have to be farther apart than the
total radius. -/
theorem append (h : Tame γ E T s S c l R K) (h' : Tame γ E T s S c l' R' K') (hE : EndsApart E (R + R')) :
    Tame γ E T s S c (l ++ l') (R + R') (K + K') where
  nonneg := add_nonneg h.nonneg h'.nonneg
  cost_nonneg i hi := (List.mem_append.mp hi).elim (h.cost_nonneg i) (h'.cost_nonneg i)
  supp i hi := (List.mem_append.mp hi).elim (h.supp i) (h'.supp i)
  reach y x hx := by
    rw [reachOf_append, mem_reachOf] at hx
    obtain ⟨z, hz, hx⟩ := hx
    have h3 : ∀ i, thicken (E i) R ⊆ thicken (E i) (R + R') := fun i =>
      thicken_mono Subset.rfl (Nat.le_add_right R R')
    have h4 : ∀ i, thicken (E i) R' ⊆ thicken (E i) (R + R') := fun i =>
      thicken_mono Subset.rfl (Nat.le_add_left R' R)
    rcases h.reach y z hz with h1 | ⟨j, h1, h2⟩ <;> rcases h'.reach z x hx with h5 | ⟨i, h5, h6⟩
    · have := Site.dist_triangle x z y
      exact Or.inl (by omega)
    · obtain ⟨e, he, h7⟩ := mem_thicken.mp h6
      have h8 := Site.dist_triangle y z e
      rw [Site.dist_comm y z] at h8
      exact Or.inr ⟨i, h4 i h5, mem_thicken.mpr ⟨e, he, by omega⟩⟩
    · obtain ⟨e, he, h7⟩ := mem_thicken.mp h1
      have h8 := Site.dist_triangle x z e
      exact Or.inr ⟨j, mem_thicken.mpr ⟨e, he, by omega⟩, h3 j h2⟩
    · -- a site near two ends
      obtain ⟨e, he, h7⟩ := mem_thicken.mp h1
      obtain ⟨e', he', h8⟩ := mem_thicken.mp h6
      have h9 := Site.dist_triangle e z e'
      rw [Site.dist_comm e z] at h9
      obtain rfl := hE.eq_of_dist_le he he' (by omega)
      exact Or.inr ⟨j, h4 j h5, h3 j h2⟩
  cost A d hd := by
    rw [costOn_append, add_mul]; exact add_le_add (h.cost A d hd) (h'.cost A d hd)
  cost_end j := by
    rw [costOn_append, add_mul]; exact add_le_add (h.cost_end j) (h'.cost_end j)

/-- **Boundedly many pieces** with the same constants. -/
theorem flatten {ls : List (List ι)} {k : ℕ} (hk : ls.length ≤ k) (hK : 0 ≤ K)
    (h : ∀ l ∈ ls, Tame γ E T s S c l R K) (hE : EndsApart E (k * R)) :
    Tame γ E T s S c ls.flatten (k * R) (k * K) := by
  have key : Tame γ E T s S c ls.flatten (ls.length * R) (ls.length * K) := by
    replace hE := hE.mono (Nat.mul_le_mul_right R hk)
    clear hk
    induction ls with
    | nil => exact nil γ E T s S c _ (by simp)
    | cons l ls ih =>
      have e : (l :: ls).length * R = R + ls.length * R := by rw [List.length_cons]; ring
      have e' : ((l :: ls).length : ℝ) * K = K + ls.length * K := by
        rw [List.length_cons]; push_cast; ring
      rw [e] at hE
      rw [e, e', List.flatten_cons]
      exact (h l List.mem_cons_self).append (ih (fun m hm => h m (List.mem_cons_of_mem l hm))
        (hE.mono (Nat.le_add_left _ _))) hE
  exact key.mono Subset.rfl le_rfl le_rfl (Nat.mul_le_mul_right R hk)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hK)

/-- Other names of the positions. -/
theorem map_iff {f : κ → ι} {l : List κ} :
    Tame γ E T s S c (l.map f) R K ↔ Tame γ E T s (fun k => S (f k)) (fun k => c (f k)) l R K := by
  have e : ∀ A, costOn S c (l.map f) A = costOn (fun k => S (f k)) (fun k => c (f k)) l A := fun A =>
    costOn_map f l
  have e' : ∀ Z, reachOf S (l.map f) Z = reachOf (fun k => S (f k)) l Z := fun Z => reachOf_map f l
  constructor <;> intro h
  · exact ⟨h.nonneg, fun i hi => h.cost_nonneg _ (List.mem_map_of_mem hi),
      fun i hi => h.supp _ (List.mem_map_of_mem hi), fun y x hx => h.reach y x (by rwa [e']),
      fun A d hd => by rw [← e]; exact h.cost A d hd, fun j => by rw [← e]; exact h.cost_end j⟩
  · exact ⟨h.nonneg, List.forall_mem_map.mpr h.cost_nonneg, List.forall_mem_map.mpr h.supp,
      fun y x hx => h.reach y x (by rwa [← e']), fun A d hd => by rw [e]; exact h.cost A d hd,
      fun j => by rw [e]; exact h.cost_end j⟩

/-- **Smaller regions and costs.** -/
theorem anti (h : Tame γ E T s S c l R K) (hS : ∀ i ∈ l, S' i ⊆ S i) (hc : ∀ i ∈ l, c' i ≤ c i)
    (hc' : ∀ i ∈ l, 0 ≤ c' i) : Tame γ E T s S' c' l R K where
  nonneg := h.nonneg
  cost_nonneg := hc'
  supp i hi := (h.supp i hi).imp (fun h1 => (hS i hi).trans h1) fun ⟨j, h1⟩ => ⟨j, (hS i hi).trans h1⟩
  reach y x hx := h.reach y x (reachOf_mono (List.Sublist.refl l) Subset.rfl hS hx)
  cost A d hd := (costOn_le_costOn h.cost_nonneg hS hc).trans (h.cost A d hd)
  cost_end j := (costOn_le_costOn h.cost_nonneg hS hc).trans (h.cost_end j)

/-- **From positions to gates.** Every choice of gates with supports in the regions and with the given costs
is a list of gates along lines. -/
theorem gates {q : ℕ} (h : Tame γ E T s S c l R K) {g : ι → Gate (Site L) q}
    (hS : ∀ i ∈ l, (g i).supp ⊆ S i) (hc : ∀ i ∈ l, (g i).CostLE (c i)) :
    TameList γ E T s (l.map g) R K :=
  map_iff.mpr (h.anti hS (fun i hi => logCost_le (hc i hi) (h.cost_nonneg i hi)) fun _ _ => logCost_nonneg _)

/-- **Ratio lists.** For two families `g'`, `g` of gates at the same positions, the inverses of the gates `g'`
in the reversed order, followed by the gates `g`. -/
theorem ratio {q : ℕ} (h' : Tame γ E T s S c' l R' K') (h : Tame γ E T s S c l R K)
    (hE : EndsApart E (R' + R)) {g' g : ι → Gate (Site L) q} (hS' : ∀ i ∈ l, (g' i).supp ⊆ S i)
    (hc' : ∀ i ∈ l, (g' i).CostLE (c' i)) (hS : ∀ i ∈ l, (g i).supp ⊆ S i)
    (hc : ∀ i ∈ l, (g i).CostLE (c i)) :
    TameList γ E T s ((l.reverse.map fun i => (g' i).symm) ++ l.map g) (R' + R) (K' + K) := by
  have h1 : TameList γ E T s (l.reverse.map fun i => (g' i).symm) R' K' :=
    h'.reverse.gates (g := fun i => (g' i).symm) (fun i hi => hS' i (List.mem_reverse.mp hi))
      fun i hi => (hc' i (List.mem_reverse.mp hi)).symm
  exact h1.append (h.gates hS hc) hE

/-- **The sets that are reached** from a set `Z` of sites. -/
theorem reachOf_subset [Fintype J] (h : Tame γ E T s S c l R K) (Z : Finset (Site L)) :
    reachOf S l Z ⊆ thicken Z R ∪ ({j | ¬ Disjoint (E j) (thicken Z R)} : Finset J).biUnion
      fun j => thicken (E j) R := fun x hx => by
  obtain ⟨y, hy, hx⟩ := mem_reachOf.mp hx
  rcases h.reach y x hx with h1 | ⟨j, h1, h2⟩
  · exact mem_union_left _ (mem_thicken.mpr ⟨y, hy, h1⟩)
  · obtain ⟨e, he, h3⟩ := mem_thicken.mp h2
    refine mem_union_right _ (mem_biUnion.mpr ⟨j, (mem_filter_univ j).mpr ?_, h1⟩)
    exact not_disjoint_iff.mpr ⟨e, he, mem_thicken.mpr ⟨y, hy, by rwa [Site.dist_comm]⟩⟩

end Tame

/-! #### Gates -/

namespace TameList
variable {L q : ℕ} [NeZero L] {J : Type*} {γ : Finset (Site L)} {E : J → Finset (Site L)} {T s : ℕ}
  {N N' : List (Gate (Site L) q)} {R R' : ℕ} {K K' : ℝ}

/-- **The cone** of a set `Z` of sites. -/
theorem cone_subset [Fintype J] (h : TameList γ E T s N R K) (Z : Finset (Site L)) :
    cone N Z ⊆ thicken Z R ∪ ({j | ¬ Disjoint (E j) (thicken Z R)} : Finset J).biUnion
      fun j => thicken (E j) R := by
  rw [← reachOf_supp]; exact Tame.reachOf_subset h Z

/-- **A change of the gates** that does not increase the supports and the costs. -/
theorem map (h : TameList γ E T s N R K) (f : Gate (Site L) q → Gate (Site L) q)
    (hS : ∀ g ∈ N, (f g).supp ⊆ g.supp) (hc : ∀ g ∈ N, logCost (f g) ≤ logCost g) :
    TameList γ E T s (N.map f) R K :=
  Tame.map_iff.mpr (Tame.anti h hS hc fun _ _ => logCost_nonneg _)

/-- The inverse gates in the same order. -/
theorem map_symm (h : TameList γ E T s N R K) : TameList γ E T s (N.map Gate.symm) R K :=
  h.map _ (fun _ _ => Subset.rfl) fun g _ => (logCost_symm g).le

/-- The adjoint gates in the same order. -/
theorem map_adj (h : TameList γ E T s N R K) : TameList γ E T s (N.map Gate.adj) R K :=
  h.map _ (fun _ _ => Subset.rfl) fun g _ => (logCost_adj g).le

/-- The adjoints of the inverse gates in the same order. The product of this list is `(ginv N)ᴴ`. -/
theorem map_adj_symm (h : TameList γ E T s N R K) : TameList γ E T s (N.map fun g => g.adj.symm) R K :=
  h.map _ (fun _ _ => Subset.rfl) fun g _ => ((logCost_symm _).trans (logCost_adj g)).le

/-- **The inverse.** The product of this list is `ginv N`, see `ginv_eq_gprod`. -/
theorem inverse (h : TameList γ E T s N R K) : TameList γ E T s (N.reverse.map Gate.symm) R K :=
  map_symm (Tame.reverse h)

/-- **The adjoint.** The product of this list is `(gprod N)ᴴ`, see `conjTranspose_gprod`. -/
theorem adjoint (h : TameList γ E T s N R K) : TameList γ E T s (N.reverse.map Gate.adj) R K :=
  map_adj (Tame.reverse h)

/-- **Ratio lists** in the form of `Scales.ratioList`. -/
theorem ratio (h' : TameList γ E T s N' R' K') (h : TameList γ E T s N R K) (hE : EndsApart E (R' + R)) :
    TameList γ E T s (N'.reverse.map Gate.symm ++ N) (R' + R) (K' + K) := h'.inverse.append h hE

end TameList

/-- **The ratio list of a gate rule.** This is the list `G.ratioList k' k C` of `SeamAmplitude.lean`. The
positions are the anchors that are reached from the cut `C`, with the regions of the rule. -/
theorem GateRule.tameList_ratio {L q : ℕ} [NeZero L] {J ι : Type*} [DecidableEq ι] {γ : Finset (Site L)}
    {E : J → Finset (Site L)} {T s : ℕ} {σ : Schedule (Site L) ι} {G : GateRule σ q} {k' k : σ.Ops q}
    {C : Finset ι} {c' c : ι → ℝ} {R' R : ℕ} {K' K : ℝ} (h' : Tame γ E T s G.Ω c' (G.reach C) R' K')
    (h : Tame γ E T s G.Ω c (G.reach C) R K) (hE : EndsApart E (R' + R))
    (hc' : ∀ a ∈ G.reach C, (G.gate k' a).CostLE (c' a)) (hc : ∀ a ∈ G.reach C, (G.gate k a).CostLE (c a)) :
    TameList γ E T s (((G.reach C).reverse.map fun a => (G.gate k' a).symm) ++ (G.reach C).map (G.gate k))
      (R' + R) (K' + K) :=
  h'.ratio h hE (fun a ha => G.gate_supp k' a (Layout.mem_order_of_mem_reach ha)) hc'
    (fun a ha => G.gate_supp k a (Layout.mem_order_of_mem_reach ha)) hc

/-! ### Cones of small positions -/

section ReachLE
variable {L : ℕ} [NeZero L] {ι κ : Type*} {S S' : ι → Finset (Site L)} {l l' : List ι} {R R' : ℕ}

/-- Along the list one gets at most to the distance `R`. For gates this is a bound on cones, see
`ReachLE.supp_iff`. It is the hypothesis on `reached` in `AlongLines.of_cells`. -/
def ReachLE (S : ι → Finset (Site L)) (l : List ι) (R : ℕ) : Prop := ∀ Z, reachOf S l Z ⊆ thicken Z R

namespace ReachLE

theorem supp_iff {q : ℕ} {N : List (Gate (Site L) q)} :
    ReachLE Gate.supp N R ↔ ∀ Z, cone N Z ⊆ thicken Z R := forall_congr' fun Z => by rw [reachOf_supp]

theorem mono (h : ReachLE S l R) (hR : R ≤ R') : ReachLE S l R' := fun Z =>
  (h Z).trans (thicken_mono Subset.rfl hR)

/-- Smaller lists and smaller regions. -/
theorem anti (h : ReachLE S l R) (hl : l'.Sublist l) (hS : ∀ i ∈ l', S' i ⊆ S i) : ReachLE S' l' R :=
  fun Z => (reachOf_mono hl Subset.rfl hS).trans (h Z)

theorem append (h : ReachLE S l R) (h' : ReachLE S l' R') : ReachLE S (l ++ l') (R + R') := fun Z => by
  rw [reachOf_append]
  exact (h' _).trans ((thicken_mono (h Z) le_rfl).trans (thicken_thicken_subset _ _ _))

theorem map_iff {f : κ → ι} {l : List κ} : ReachLE S (l.map f) R ↔ ReachLE (fun k => S (f k)) l R :=
  forall_congr' fun Z => by rw [reachOf_map]

/-- **Anchors of a schedule**, with the regions of a layout. For the hypothesis see `Layout.coneLE_of_layers`
and `Layout.coneLE_of_blocks`. -/
theorem of_layout {ι : Type*} [DecidableEq ι] {σ : Schedule (Site L) ι} {Λ : σ.Layout} (h : Λ.ConeLE R)
    {l : List ι} (hl : l.Sublist σ.order) : ReachLE Λ.Ω l R := fun Z => by
  rw [← nbhd_eq_thicken]
  exact (reachOf_mono hl Subset.rfl fun _ _ => Subset.rfl).trans (h Z)

/-- **Layers** of disjoint regions, whose diameters sum to at most `R`. For `m` layers of diameter `r` see
`TotalDiamLE.of_le`, and for gates see `Layered.totalDiamLE`. -/
theorem of_layers {ls : List (List ι)} (h : TotalDiamLE S ls R) (hl : l.Sublist ls.flatten) :
    ReachLE S l R := fun Z => by
  have h1 := h.reached_subset (D := fun _ => False) (Z := Z) (W := ∅) fun _ _ h => h.elim
  rw [union_empty, nbhd_eq_thicken] at h1
  exact (reachOf_mono hl Subset.rfl fun _ _ => Subset.rfl).trans h1

end ReachLE

end ReachLE

/-! ### The number of ends -/

section Ends
variable {L : ℕ} [NeZero L] {J : Type*} [Fintype J]

/-- At most `n (1 + d / s)` end regions are within distance `R` of a set of diameter `d` in `X`. -/
def EndsLE (E : J → Finset (Site L)) (R s n : ℕ) (X : Finset (Site L)) : Prop :=
  ∀ W ⊆ X, ∀ d : ℕ, DiamLE W d → #{j | ¬ Disjoint (E j) (thicken W R)} ≤ n * (1 + d / s)

namespace EndsLE
variable {E : J → Finset (Site L)} {R R' s n n' : ℕ} {X X' : Finset (Site L)}

/-- Boundedly many ends. -/
theorem of_card (h : #{j | (E j).Nonempty} ≤ n) (R s : ℕ) (X : Finset (Site L)) : EndsLE E R s n X :=
  fun W _ d _ => (card_le_card fun j hj => by
    rw [mem_filter_univ] at hj ⊢
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp hj
    exact ⟨x, hx⟩).trans (h.trans (Nat.le_mul_of_pos_right n (by positivity)))

theorem of_isEmpty [IsEmpty J] (E : J → Finset (Site L)) (R s n : ℕ) (X : Finset (Site L)) :
    EndsLE E R s n X := fun W _ d _ => by simp

theorem mono (h : EndsLE E R s n X) (hR : R' ≤ R) (hn : n ≤ n') (hX : X' ⊆ X) : EndsLE E R' s n' X' :=
  fun W hW d hd => (card_le_card fun j hj => by
    rw [mem_filter_univ] at hj ⊢
    exact fun h1 => hj (disjoint_of_subset_right (thicken_mono Subset.rfl hR) h1)).trans
      ((h W (hW.trans hX) d hd).trans (Nat.mul_le_mul_right _ hn))

theorem mul_le (h : EndsLE E R s n X) {W : Finset (Site L)} (hW : W ⊆ X) {d : ℕ} (hd : DiamLE W d) :
    (#{j | ¬ Disjoint (E j) (thicken W R)} : ℝ) * s ≤ n * (d + s) := by
  have h1 : (#{j | ¬ Disjoint (E j) (thicken W R)} : ℝ) ≤ ((n * (1 + d / s) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (h W hW d hd)
  have h2 : ((d / s : ℕ) : ℝ) * s ≤ d := by exact_mod_cast Nat.div_mul_le_self d s
  calc _ ≤ ((n * (1 + d / s) : ℕ) : ℝ) * s := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg s)
    _ = n * (((d / s : ℕ) : ℝ) * s + s) := by push_cast; ring
    _ ≤ _ := by gcongr

end EndsLE

end Ends

/-! ### Sources -/

namespace Tame
variable {L : ℕ} [NeZero L] {J J' ι κ : Type*} {γ : Finset (Site L)} {E : J → Finset (Site L)}
  {E' : J' → Finset (Site L)} {T T' s : ℕ} {S : ι → Finset (Site L)} {c : ι → ℝ} {l : List ι} {R : ℕ} {K : ℝ}

/-- The cost of the positions whose regions meet a set in few balls. -/
theorem costOn_le (h : Tame γ E T s S c l R K) {A : Finset (Site L)} {n r : ℕ} (hA : InBalls A n r) :
    costOn S c l A ≤ n * (K * (2 * r + s)) := by
  have := h.nonneg
  exact hA.costOn_le h.cost_nonneg (by positivity) fun B hB => (h.cost B _ hB).trans_eq (by push_cast; ring)

/-- **Small positions without ends.** The margin `T` is arbitrary. -/
theorem of_small [IsEmpty J] (E : J → Finset (Site L)) (T : ℕ) (hK : 0 ≤ K) (hγ : ∀ i ∈ l, S i ⊆ γ)
    (hR : ReachLE S l R) (hc : ∀ i ∈ l, 0 ≤ c i)
    (hcost : ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d → costOn S c l A ≤ K * (d + s)) :
    Tame γ E T s S c l R K :=
  ⟨hK, hc, fun i hi => Or.inl (hγ i hi), fun y _ hx => Or.inl (mem_ball_iff.mp (hR {y} hx)), hcost,
    fun j => isEmptyElim j⟩

/-- **Boundedly many positions in each cell.** The regions `S i` lie within distance `a s` of the sites
`pos i`. The positions in one cell cost at most `K s`, and the sites `pos i` in a set of diameter `d` belong
to at most `n (1 + d / s)` cells, as for the cells along boundedly many lines and closed curves. For a part of
a schedule with a layout `Λ` take `S = Λ.Ω` and `ReachLE.of_layout`. -/
theorem of_cells [IsEmpty J] (E : J → Finset (Site L)) (T : ℕ) [DecidableEq κ] {pos : ι → Site L}
    {cell : ι → κ} {n a : ℕ} (hs : 0 < s) (hK : 0 ≤ K) (hγ : ∀ i ∈ l, S i ⊆ γ) (hR : ReachLE S l R)
    (hS : ∀ i ∈ l, ∀ x ∈ S i, Site.dist x (pos i) ≤ a * s) (hc : ∀ i ∈ l, 0 ≤ c i)
    (hcost : ∀ k, ((l.filter fun i => decide (cell i = k)).map c).sum ≤ K * s)
    (hline : ∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d →
      #((l.filter fun i => decide (pos i ∈ W)).map cell).toFinset ≤ n * (1 + d / s)) :
    Tame γ E T s S c l R (n * (1 + 2 * a) * K) := by
  refine of_small E T (by positivity) hγ hR hc fun A d hd => ?_
  have h1 := costOn_le_card_mul (A := A) hc (cell := cell)
    (Q := ((l.filter fun i => decide (pos i ∈ thicken A (a * s))).map cell).toFinset) (fun i hi hd => by
      obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.mp hd
      refine List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi, decide_eq_true ?_⟩))
      exact mem_thicken.mpr ⟨x, hxA, by rw [Site.dist_comm]; exact hS i hi x hx⟩) hcost
  have h2 := hline _ _ (hd.thicken (a * s))
  have h3 : (d + 2 * (a * s)) / s = d / s + 2 * a := by
    rw [show 2 * (a * s) = 2 * a * s by ring, Nat.add_mul_div_right _ _ hs]
  rw [h3] at h2
  have h4 : ((d / s : ℕ) : ℝ) * s ≤ d := by exact_mod_cast Nat.div_mul_le_self d s
  have h5 : (d : ℝ) ≤ (1 + 2 * a) * d := le_mul_of_one_le_left (Nat.cast_nonneg d) (by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith)
  calc _ ≤ _ := h1
    _ ≤ ((n * (1 + (d / s + 2 * a)) : ℕ) : ℝ) * (K * s) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity)
    _ = n * K * (((d / s : ℕ) : ℝ) * s + (1 + 2 * a) * s) := by push_cast; ring
    _ ≤ n * K * ((1 + 2 * a) * d + (1 + 2 * a) * s) :=
        mul_le_mul_of_nonneg_left (add_le_add (h4.trans h5) le_rfl) (by positivity)
    _ = _ := by ring

/-- The cost at a new end region, if the part of `γ` near this region lies in few balls. -/
theorem _root_.GibbsDepth.LineLists.cost_end_le (h : Tame γ E T s S c l R K) {F : Finset (Site L)}
    {n r a : ℕ} (hr : r ≤ a * s) (hF : InBalls (γ ∩ F) n r)
    (hS : ∀ i ∈ l, ¬ Disjoint (S i) F → S i ⊆ γ) :
    costOn S c l F ≤ (1 + n * (2 * a + 1)) * K * s := by
  have hK := h.nonneg
  have h1 : costOn S c l F ≤ costOn S c l (γ ∩ F) := costOn_mono h.cost_nonneg fun i hi hd => by
    obtain ⟨x, hx, hxF⟩ := not_disjoint_iff.mp hd
    exact not_disjoint_iff.mpr ⟨x, hx, mem_inter.mpr ⟨hS i hi hd hx, hxF⟩⟩
  have h2 : (r : ℝ) ≤ a * s := by exact_mod_cast hr
  calc _ ≤ n * (K * (2 * r + s)) := h1.trans (h.costOn_le hF)
    _ ≤ n * (K * (2 * (a * s) + s)) := by gcongr
    _ = 0 * (K * s) + n * (2 * a + 1) * (K * s) := by ring
    _ ≤ 1 * (K * s) + n * (2 * a + 1) * (K * s) := by gcongr; exact zero_le_one
    _ = _ := by ring

/-- **More ends.** The family `E'` contains the end regions `E j` and further ones, for instance those of a
second list. The part of `γ` within distance `T` of a new end region has to lie in at most `n` balls of radius
`a s`. -/
theorem extendEnds (h : Tame γ E T s S c l R K) (φ : J → J') (hφ : ∀ j, E' (φ j) = E j) (hT : EndsApart E' T)
    {n r a : ℕ} (hr : r ≤ a * s) (hE : ∀ j', (∀ j, φ j ≠ j') → InBalls (γ ∩ thicken (E' j') T) n r) :
    Tame γ E' T s S c l R ((1 + n * (2 * a + 1)) * K) := by
  have h0 : K ≤ (1 + n * (2 * a + 1)) * K :=
    le_mul_of_one_le_left h.nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨h.nonneg.trans h0, h.cost_nonneg,
    fun i hi => (h.supp i hi).imp_right fun ⟨j, h1⟩ => ⟨φ j, by rwa [hφ]⟩,
    fun y x hx => (h.reach y x hx).imp_right fun ⟨j, h1⟩ => ⟨φ j, by rwa [hφ]⟩,
    fun A d hd => ?_, fun j' => ?_⟩
  · exact (h.cost A d hd).trans (mul_le_mul_of_nonneg_right h0 (by positivity))
  · by_cases hj : ∃ j, φ j = j'
    · obtain ⟨j, rfl⟩ := hj
      rw [hφ]
      exact (h.cost_end j).trans (mul_le_mul_of_nonneg_right h0 (by positivity))
    · push Not at hj
      refine cost_end_le h hr (hE j' hj) fun i hi hd => (h.supp i hi).resolve_right fun ⟨j, h1⟩ => ?_
      obtain ⟨x, hx, hxE⟩ := not_disjoint_iff.mp hd
      obtain ⟨y, hy, hxy⟩ := mem_thicken.mp hxE
      exact hj j (hT.eq_of_dist_le (by rw [hφ]; exact h1 hx) hy hxy)

/-- **Adding ends** to a list of small positions, so that it can be combined with lists of positions at the
ends. The part of `γ` within distance `T` of an end region has to lie in at most `n` balls of radius `a s`,
see `FewBalls.inBalls_end`. -/
theorem withEnds [IsEmpty J] (h : Tame γ E T' s S c l R K) {n r a : ℕ} (hr : r ≤ a * s)
    (hE : ∀ j, InBalls (γ ∩ thicken (E' j) T) n r) :
    Tame γ E' T s S c l R ((1 + n * (2 * a + 1)) * K) := by
  have h0 : K ≤ (1 + n * (2 * a + 1)) * K :=
    le_mul_of_one_le_left h.nonneg (le_add_of_nonneg_right (by positivity))
  have hγ : ∀ i ∈ l, S i ⊆ γ := fun i hi => (h.supp i hi).resolve_right fun ⟨j, _⟩ => isEmptyElim j
  exact ⟨h.nonneg.trans h0, h.cost_nonneg, fun i hi => Or.inl (hγ i hi),
    fun y x hx => Or.inl ((h.reach y x hx).resolve_right fun ⟨j, _⟩ => isEmptyElim j),
    fun A d hd => (h.cost A d hd).trans (mul_le_mul_of_nonneg_right h0 (by positivity)),
    fun j => cost_end_le h hr (hE j) fun i hi _ => hγ i hi⟩

/-- **Positions at the ends of lines.** The region of the position `i` lies in the end region `E (e i)`. The
positions at one end cost at most `K s`, different end regions are farther apart than `T`, and at most
`n (1 + d / s)` of them meet a set of diameter `d`. The order of the positions is arbitrary. -/
theorem of_ends [Fintype J] [DecidableEq J] (γ : Finset (Site L)) (e : ι → J) {n : ℕ} (hK : 0 ≤ K)
    (hS : ∀ i ∈ l, S i ⊆ E (e i)) (hT : EndsApart E T) (hn : EndsLE E 0 s n univ) (hc : ∀ i ∈ l, 0 ≤ c i)
    (hcost : ∀ j, ((l.filter fun i => decide (e i = j)).map c).sum ≤ K * s) :
    Tame γ E T s S c l 0 ((1 + n) * K) := by
  have hKs : 0 ≤ K * s := by positivity
  refine ⟨by positivity, hc, fun i hi => Or.inr ⟨e i, hS i hi⟩, fun y x hx => ?_, fun A d hd => ?_,
    fun j => ?_⟩
  · -- only the end region that contains `y` is reached
    have h1 : reachOf S l {y} ⊆ {y} ∪ ({j | y ∈ E j} : Finset J).biUnion E := by
      refine reachOf_subset_of_closed subset_union_left fun i hi hd => ?_
      obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.mp hd
      have hx := hS i hi hx
      refine (hS i hi).trans ((subset_biUnion_of_mem E ((mem_filter_univ _).mpr ?_)).trans subset_union_right)
      rcases mem_union.mp hxW with h2 | h2
      · rwa [mem_singleton.mp h2] at hx
      · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h2
        rw [hT.eq_of_dist_le hx hxj (by rw [Site.dist_self]; exact Nat.zero_le T)]
        exact (mem_filter_univ j).mp hj
    simp only [thicken_zero]
    rcases mem_union.mp (h1 hx) with h2 | h2
    · rw [mem_singleton.mp h2, Site.dist_self]
      exact Or.inl le_rfl
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h2
      exact Or.inr ⟨j, hxj, (mem_filter_univ j).mp hj⟩
  · have h1 := costOn_le_card_mul (A := A) hc (cell := e)
      (Q := ({j | ¬ Disjoint (E j) (thicken A 0)} : Finset J)) (fun i hi hd => by
        rw [mem_filter_univ, thicken_zero]
        exact fun h2 => hd (disjoint_of_subset_left (hS i hi) h2)) hcost
    calc _ ≤ _ := h1
      _ = K * (#({j | ¬ Disjoint (E j) (thicken A 0)} : Finset J) * s) := by ring
      _ ≤ K * (n * (d + s)) := mul_le_mul_of_nonneg_left (hn.mul_le (subset_univ A) hd) hK
      _ = 0 * (K * (d + s)) + n * K * (d + s) := by ring
      _ ≤ 1 * (K * (d + s)) + n * K * (d + s) := by gcongr; exact zero_le_one
      _ = _ := by ring
  · have h1 := costOn_le_card_mul (A := thicken (E j) T) hc (cell := e) (Q := {j}) (fun i hi hd => by
      obtain ⟨x, hx, hxE⟩ := not_disjoint_iff.mp hd
      obtain ⟨y, hy, hxy⟩ := mem_thicken.mp hxE
      exact mem_singleton.mpr (hT.eq_of_dist_le (hS i hi hx) hy hxy)) hcost
    rw [card_singleton, Nat.cast_one, one_mul] at h1
    calc _ ≤ K * s := h1
      _ ≤ (1 + n) * (K * s) := le_mul_of_one_le_left hKs (le_add_of_nonneg_right (Nat.cast_nonneg n))
      _ = _ := by ring

/-- **The steps of a patchwork.** Suppose that the anchors of a patchwork, with their regions and with the
costs `flowConst * ‖k a‖`, are positions along lines. Then the following are lists of gates along lines, for
both kernels: the steps, the adjoints of their inverses, and the restricted suffixes `P.tail` in Eq. (250). In
`SeamAmplitude.lean` the first two are `P.rightGates` or `P.leftGates`, and `P.rightGatesAdj`. -/
theorem patchwork {q : ℕ} [DecidableEq ι] {P : Patchwork (Site L) q ι}
    (h : Tame γ E T s P.Ω (fun a => flowConst * ‖P.k a‖) P.order R K) {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    TameList γ E T s (P.order.map (P.gate hν)) R K ∧
      TameList γ E T s (P.order.map fun a => (P.gate hν a).adj.symm) R K ∧
      ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, TameList γ E T s (P.tail hν a w) R K := by
  refine ⟨h.gates (fun a ha => P.gate_supp_subset hν ha) fun a _ => P.gate_costLE hν a,
    h.gates (g := fun a => (P.gate hν a).adj.symm) (fun a ha => P.gate_supp_subset hν ha)
      fun a _ => (P.gate_costLE hν a).adj.symm, fun a ha w hw => ?_⟩
  rw [P.tail_eq_map hν ha]
  have hl := P.cons_after_sublist ha
  exact (h.sublist hl).gates (fun c hc => P.tailGate_supp hν (hl.subset hc) w)
    fun c _ => P.tailGate_costLE hν a c hw

end Tame

/-- **Layers of small gates**, for a sublist of `ls.flatten`. For `k` layers of diameter `r` use
`Layered.totalDiamLE`. -/
theorem TameList.of_layers {L q : ℕ} [NeZero L] {J : Type*} [IsEmpty J] (E : J → Finset (Site L)) (T : ℕ)
    {γ : Finset (Site L)} {s R : ℕ} {N : List (Gate (Site L) q)} {K : ℝ} {ls : List (List (Gate (Site L) q))}
    (h : TotalDiamLE Gate.supp ls R) (hN : N.Sublist ls.flatten) (hK : 0 ≤ K) (hγ : ∀ g ∈ N, g.supp ⊆ γ)
    (hcost : ∀ (A : Finset (Site L)) (d : ℕ), DiamLE A d → costOn Gate.supp logCost N A ≤ K * (d + s)) :
    TameList γ E T s N R K :=
  Tame.of_small E T hK hγ (ReachLE.of_layers h hN) (fun g _ => logCost_nonneg g) hcost

/-- Small gates with the property `AlongLines` for all sets, and with cones of radius at most `R`. -/
theorem AlongLines.tameList {L q : ℕ} [NeZero L] {N : List (Gate (Site L) q)} {K : ℝ} {s R : ℕ}
    (h : AlongLines N univ K s) (hK : 0 ≤ K) {γ : Finset (Site L)} (hγ : ∀ g ∈ N, g.supp ⊆ γ)
    (hR : ReachLE Gate.supp N R) (T : ℕ) : TameList γ (noEnds L) T s N R K :=
  Tame.of_small _ T hK hγ hR (fun g _ => logCost_nonneg g) fun A d hd =>
    (costOn_le_sum_hit N A).trans (h A (subset_univ A) d hd)

/-! ### Results -/

/-- There are tiles with a side `L / n` between `l / 18` and `l / 5`. -/
theorem LineLists.exists_tile_number {L l : ℕ} (h5 : 5 ≤ l) (hL : l ≤ L) :
    ∃ n : ℕ, 1 ≤ n ∧ l ≤ 18 * (L / n) ∧ 5 * (L / n) ≤ l := by
  obtain ⟨m, hm⟩ : ∃ m, m = l / 5 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = L / (m + 1) := ⟨_, rfl⟩
  have h1 : L < (k + 1) * (m + 1) := by
    have := Nat.lt_div_mul_add (a := L) (b := m + 1) (Nat.succ_pos m)
    rw [← hk] at this
    rwa [add_mul, one_mul]
  have h2 : L / (k + 1) < m + 1 := Nat.div_lt_of_lt_mul h1
  have h3 : L < (L / (k + 1) + 1) * (k + 1) := by
    have := Nat.lt_div_mul_add (a := L) (b := k + 1) (Nat.succ_pos k)
    rwa [add_mul, one_mul]
  have h4 : k * (m + 1) ≤ L := hk ▸ Nat.div_mul_le_self L (m + 1)
  refine ⟨k + 1, Nat.succ_pos k, ?_, by omega⟩
  generalize L / (k + 1) = ρ at *
  have h6 : m ≤ 2 * ρ := by
    rcases Nat.eq_zero_or_pos k with rfl | h7
    · rw [zero_add, mul_one] at h3; omega
    · by_contra hlt
      have h8 : 2 * (ρ + 1) ≤ m + 1 := by omega
      nlinarith
  omega

theorem AlongLines.mono_const {L q : ℕ} [NeZero L] {N : List (Gate (Site L) q)} {X : Finset (Site L)}
    {K K' s : ℝ} (h : AlongLines N X K s) (hs : 0 ≤ s) (hK : K ≤ K') : AlongLines N X K' s :=
  fun W hW d hd => (h W hW d hd).trans (by gcongr)

theorem ConeCost.mono_const {L q : ℕ} [NeZero L] {Ω : ℕ → Finset (Site L)} {W : Finset (Site L)}
    {N : List (Gate (Site L) q)} {c : Gate (Site L) q → ℝ} {κ κ' : ℝ} {l₀ l₁ : ℕ}
    (h : ConeCost Ω W N c κ l₀ l₁) (hκ : κ ≤ κ') : ConeCost Ω W N c κ' l₀ l₁ where
  le := h.le
  gate := h.gate
  near l hl hl' := (h.near l hl hl').trans (by gcongr)
  far := by
    refine h.far.imp (fun h1 => h1.trans (by gcongr)) (Or.imp_right ?_)
    rintro ⟨n, h1, h2, h3⟩
    exact ⟨n, h1, h2, fun X => (h3 X).trans (by gcongr)⟩

/-- **The total cost** of a list of positions whose regions all meet a set in `n` balls of radius `r`. -/
theorem Tame.sum_le {L : ℕ} [NeZero L] {J ι : Type*} {γ : Finset (Site L)} {E : J → Finset (Site L)} {T s : ℕ}
    {S : ι → Finset (Site L)} {c : ι → ℝ} {l : List ι} {R : ℕ} {K : ℝ} (h : Tame γ E T s S c l R K)
    {A : Finset (Site L)} {n r : ℕ} (hA : InBalls A n r) (hl : ∀ i ∈ l, ¬ Disjoint (S i) A) :
    (l.map c).sum ≤ n * (K * (2 * r + s)) := by
  rw [← costOn_eq_sum hl]; exact h.costOn_le hA

/-- **The total cost** of a list of positions with nonempty regions, if `γ` lies in `n` balls of radius `r`
and if there are at most `n₁` ends. -/
theorem Tame.sum_le_of_ends {L : ℕ} [NeZero L] {J ι : Type*} [Fintype J] {γ : Finset (Site L)}
    {E : J → Finset (Site L)} {T s : ℕ} {S : ι → Finset (Site L)} {c : ι → ℝ} {l : List ι} {R : ℕ} {K : ℝ}
    (h : Tame γ E T s S c l R K) (hl : ∀ i ∈ l, (S i).Nonempty) {n r n₁ : ℕ} (hγ : InBalls γ n r)
    (hE : #{j | (E j).Nonempty} ≤ n₁) : (l.map c).sum ≤ (n * (2 * r + s) + n₁ * s) * K := by
  have hK := h.nonneg
  have h1 := costOn_le_add_sum (A := univ) (B₀ := γ) (I := ({j | (E j).Nonempty} : Finset J))
    (B := fun j => thicken (E j) T) h.cost_nonneg fun i hi _ => by
      obtain ⟨x, hx⟩ := hl i hi
      rcases h.supp i hi with h2 | ⟨j, h2⟩
      · exact Or.inl (not_disjoint_iff.mpr ⟨x, hx, h2 hx⟩)
      · exact Or.inr ⟨j, (mem_filter_univ j).mpr ⟨x, h2 hx⟩,
          not_disjoint_iff.mpr ⟨x, hx, subset_thicken _ _ (h2 hx)⟩⟩
  rw [costOn_eq_sum fun i hi => not_disjoint_iff.mpr ⟨_, (hl i hi).choose_spec, mem_univ _⟩] at h1
  have h2 := sum_le_card_nsmul ({j | (E j).Nonempty} : Finset J) _ _ fun j _ => h.cost_end j
  rw [nsmul_eq_mul] at h2
  calc _ ≤ n * (K * (2 * r + s)) + #{j | (E j).Nonempty} * (K * s) :=
        h1.trans (add_le_add (h.costOn_le hγ) h2)
    _ ≤ n * (K * (2 * r + s)) + n₁ * (K * s) := by gcongr
    _ = _ := by ring

/-- The norm of a product of gates in terms of the total cost. -/
theorem LineLists.norm_le_exp_sum {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (N : List (Gate V q))
    {a : ℝ} (ha : (N.map logCost).sum ≤ a) : ‖gprod N‖ ≤ Real.exp a ∧ ‖ginv N‖ ≤ Real.exp a :=
  ⟨(norm_gprod_le_exp fun g _ => costLE_logCost g).trans (Real.exp_le_exp.mpr ha),
    (norm_ginv_le_exp fun g _ => costLE_logCost g).trans (Real.exp_le_exp.mpr ha)⟩

namespace TameList
variable {L q : ℕ} [NeZero L] {J : Type*} {γ : Finset (Site L)} {E : J → Finset (Site L)}
  {T s : ℕ} {N : List (Gate (Site L) q)} {R : ℕ} {K : ℝ}

/-- **The norm of the product.** If the supports of all gates meet a set in `n` balls of radius `r`, the
product and its inverse have norm at most `exp (n K (2 r + s))`. For a list with ends use
`Tame.sum_le_of_ends` and `LineLists.norm_le_exp_sum`. -/
theorem norm_le (h : TameList γ E T s N R K) {A : Finset (Site L)} {n r : ℕ} (hA : InBalls A n r)
    (hN : ∀ g ∈ N, ¬ Disjoint g.supp A) : ‖gprod N‖ ≤ Real.exp (n * (K * (2 * r + s))) ∧
      ‖ginv N‖ ≤ Real.exp (n * (K * (2 * r + s))) := norm_le_exp_sum N (Tame.sum_le h hA hN)

variable [Fintype J]

/-- **The gates near a cone.** Let `B₀` contain the points of `γ` at distance at most `R` from `Z`. The gates
that meet the cone of `Z` meet `B₀`, or they are near one of the ends within distance `R` of `Z`. -/
theorem costOn_cone_le (h : TameList γ E T s N R K) (hRT : R ≤ T) {Z B₀ : Finset (Site L)}
    (hB : γ ∩ thicken Z R ⊆ B₀) : costOn Gate.supp logCost N (cone N Z) ≤
      costOn Gate.supp logCost N B₀ + #{j | ¬ Disjoint (E j) (thicken Z R)} * (K * s) := by
  have h1 := costOn_le_add_sum (S := Gate.supp) (c := logCost) (l := N) (A := cone N Z) (B₀ := B₀)
    (I := ({j | ¬ Disjoint (E j) (thicken Z R)} : Finset J)) (B := fun j => thicken (E j) T)
    (fun g _ => logCost_nonneg g) fun g hg hd => by
      obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.mp hd
      rw [← reachOf_supp, mem_reachOf] at hxZ
      obtain ⟨y, hy, hxy⟩ := hxZ
      rcases h.reach y x hxy with h2 | ⟨j, h2, h3⟩
      · have h4 : x ∈ thicken Z R := mem_thicken.mpr ⟨y, hy, h2⟩
        rcases h.supp g hg with h5 | ⟨j, h5⟩
        · exact Or.inl (not_disjoint_iff.mpr ⟨x, hx, hB (mem_inter.mpr ⟨h5 hx, h4⟩)⟩)
        · exact Or.inr ⟨j, (mem_filter_univ j).mpr (not_disjoint_iff.mpr ⟨x, h5 hx, h4⟩),
            not_disjoint_iff.mpr ⟨x, hx, subset_thicken _ _ (h5 hx)⟩⟩
      · obtain ⟨e, he, h4⟩ := mem_thicken.mp h3
        refine Or.inr ⟨j, (mem_filter_univ j).mpr (not_disjoint_iff.mpr ⟨e, he, ?_⟩),
          not_disjoint_iff.mpr ⟨x, hx, thicken_mono Subset.rfl hRT h2⟩⟩
        exact mem_thicken.mpr ⟨y, hy, by rwa [Site.dist_comm]⟩
  refine h1.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun j _ => h.cost_end j

/-- **The cost of the similarity on any set** `Z`, see `norm_conj_le`. The points of `γ` within `R` of `Z` lie
in `n` balls of radius `r`, and at most `n₁` ends are within `R` of `Z`. -/
theorem costOn_cone_le_of_inBalls (h : TameList γ E T s N R K) (hRT : R ≤ T) {Z : Finset (Site L)}
    {n r n₁ : ℕ} (hZ : InBalls (γ ∩ thicken Z R) n r) (hE : #{j | ¬ Disjoint (E j) (thicken Z R)} ≤ n₁) :
    ((hit N Z).map logCost).sum ≤ costOn Gate.supp logCost N (cone N Z) ∧
      costOn Gate.supp logCost N (cone N Z) ≤ (n * (2 * r + s) + n₁ * s) * K := by
  have h1 := h.nonneg
  refine ⟨sum_hit_le_costOn N Z, (h.costOn_cone_le hRT Subset.rfl).trans ?_⟩
  calc _ ≤ n * (K * (2 * r + s)) + n₁ * (K * s) := by
        gcongr
        exact Tame.costOn_le h hZ
    _ = _ := by ring

/-- The same for a set of bounded diameter. -/
theorem costOn_cone_le_of_diamLE (h : TameList γ E T s N R K) (hRT : R ≤ T) {n : ℕ} {X : Finset (Site L)}
    (hE : EndsLE E R s n X) {W : Finset (Site L)} (hW : W ⊆ X) {d : ℕ} (hd : DiamLE W d) :
    costOn Gate.supp logCost N (cone N W) ≤ (2 * R + (1 + n) * (d + s)) * K := by
  have h1 := h.costOn_cone_le hRT (Z := W) (B₀ := thicken W R) inter_subset_right
  have h2 := h.cost _ _ (hd.thicken R)
  have h3 := mul_le_mul_of_nonneg_left (hE.mul_le hW hd) h.nonneg
  push_cast at h2
  linarith

/-- **Costs seen from sets of bounded diameter**, the hypothesis of `oriented_errors`. The radius `R` of the
cones is at most `a s`, and at most `n (1 + d / s)` ends are within `R` of a set of diameter `d` in `X`. If
there are at most `n` ends, see `EndsLE.of_card`. -/
theorem alongLines (h : TameList γ E T s N R K) (hRT : R ≤ T) {n a : ℕ} (hR : R ≤ a * s)
    {X : Finset (Site L)} (hE : EndsLE E R s n X) : AlongLines N X ((1 + 2 * a + n) * K) s :=
  fun W hW d hd => by
    have h1 := (sum_hit_le_costOn N W).trans (h.costOn_cone_le_of_diamLE hRT hE hW hd)
    have h2 : (R : ℝ) ≤ a * s := by exact_mod_cast hR
    have h3 : (R : ℝ) ≤ a * (d + s) := h2.trans (by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg d))
    have h4 := mul_le_mul_of_nonneg_right h3 h.nonneg
    linarith

/-- **Costs near a line**, for the neighborhoods of any set `S`. The length `s` and the radius `R` of the
cones are at most `a l₀`. The small gates satisfy the few-balls condition for the radii between `l₀ + R` and
`l₁ + R`, at most `n₁` ends are within `l₁ + R` of `S`, and at most `n₁ (1 + d / s)` ends are within `R` of a
set of diameter `d`. -/
theorem coneCost_thicken (h : TameList γ E T s N R K) (hRT : R ≤ T) {S : Finset (Site L)}
    (W : Finset (Site L)) {n₀ n₁ C a l₀ l₁ : ℕ} (hs : s ≤ a * l₀) (hR : R ≤ a * l₀) (hl : l₀ ≤ l₁)
    (h5 : 5 ≤ l₁) (hL : l₁ ≤ L) (hγ : FewBalls γ S n₀ C (l₀ + R) (l₁ + R))
    (hnear : #{j | ¬ Disjoint (E j) (thicken S (l₁ + R))} ≤ n₁) (hfar : EndsLE E R s n₁ univ) :
    ConeCost (thicken S) W N logCost ((n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2)) * K) l₀ l₁ := by
  have hK := h.nonneg
  set κ : ℝ := n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2) with hκ
  -- the neighborhoods of `S`
  have key : ∀ l, l₀ ≤ l → l ≤ l₁ → costOn Gate.supp logCost N (cone N (thicken S l)) ≤ κ * K * l :=
    fun l h1 h2 => by
    have h3 := (h.costOn_cone_le_of_inBalls hRT (Z := thicken S l) (n₁ := n₁)
      ((hγ (l + R) (by omega) (by omega)).mono (inter_subset_inter Subset.rfl (thicken_thicken_subset _ _ _))
        le_rfl le_rfl) ((card_le_card fun j hj => by
          rw [mem_filter_univ] at hj ⊢
          refine fun h7 => hj (disjoint_of_subset_right ?_ h7)
          exact (thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))).trans hnear)).2
    have h4 : (s : ℝ) ≤ a * l := by exact_mod_cast hs.trans (Nat.mul_le_mul_left a h1)
    have h5 : (R : ℝ) ≤ a * l := by exact_mod_cast hR.trans (Nat.mul_le_mul_left a h1)
    calc _ ≤ (n₀ * (2 * (C * (l + R) : ℕ) + s) + n₁ * s) * K := h3
      _ ≤ (n₀ * (2 * (C * (l + a * l)) + a * l) + n₁ * (a * l)) * K := by push_cast; gcongr
      _ = (n₀ * (2 * C * (a + 1) + a) + n₁ * a) * (K * l) := by ring
      _ ≤ κ * (K * l) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ 17 * n₁ * a + 2 * n₁ + 54 * a + 6 := by positivity
          rw [hκ]; linarith
      _ = _ := by ring
  refine ⟨hl, fun g _ => costLE_logCost g, fun l h1 h2 => (sum_hit_le_costOn N _).trans (key l h1 h2),
    Or.inr (Or.inr ?_)⟩
  -- the far cells
  obtain ⟨n, hn, h1, h2⟩ := exists_tile_number h5 hL
  refine ⟨n, by omega, h2, fun X => (sum_hit_le_costOn N X).trans ?_⟩
  have h3 : ∀ i : Fin n × Fin n, costOn Gate.supp logCost N (cone N (tileCell L n i)) ≤
      κ * K * (L / n : ℕ) := fun i => by
    have h4 := h.costOn_cone_le_of_diamLE hRT hfar (subset_univ (tileCell L n i))
      (tile_diamLE hn (i.1, i.2))
    generalize L / n = ρ at *
    have h6 : a * l₀ ≤ a * (18 * ρ) := Nat.mul_le_mul_left a (hl.trans h1)
    have h7 : (R : ℝ) ≤ a * (18 * ρ) := by exact_mod_cast hR.trans h6
    have h8 : (s : ℝ) ≤ a * (18 * ρ) := by exact_mod_cast hs.trans h6
    calc _ ≤ (2 * R + (1 + n₁) * ((2 * ρ : ℕ) + s)) * K := h4
      _ ≤ (2 * (a * (18 * ρ)) + (1 + n₁) * (2 * ρ + a * (18 * ρ))) * K := by push_cast; gcongr
      _ = (36 * a + (1 + n₁) * (18 * a + 2)) * (K * ρ) := by ring
      _ ≤ κ * (K * ρ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ n₀ * (2 * C * (a + 1) + a) := by positivity
          rw [hκ]; linarith
      _ = _ := by ring
  have h4 := costOn_le_add_sum (S := Gate.supp) (c := logCost) (l := N) (A := cone N X)
    (B₀ := cone N (thicken S l₁)) (I := cellsMeeting L n (X \ thicken S (l₁ / 2)))
    (B := fun i => cone N (tileCell L n i)) (fun g _ => logCost_nonneg g) fun g _ hd => by
      obtain ⟨x, hx, hxX⟩ := not_disjoint_iff.mp hd
      obtain ⟨y, hy, hxy⟩ := mem_cone.mp hxX
      by_cases hyS : y ∈ thicken S (l₁ / 2)
      · refine Or.inl (not_disjoint_iff.mpr ⟨x, hx, mem_cone.mpr ⟨y, ?_, hxy⟩⟩)
        exact thicken_mono Subset.rfl (Nat.div_le_self _ _) hyS
      · obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp
          (subset_biUnion_cellsMeeting hn _ (mem_sdiff.mpr ⟨hy, hyS⟩))
        exact Or.inr ⟨i, hi, not_disjoint_iff.mpr ⟨x, hx, mem_cone.mpr ⟨y, hyi, hxy⟩⟩⟩
  refine h4.trans (add_le_add (key l₁ hl le_rfl) ?_)
  refine (sum_le_card_nsmul _ _ _ fun i _ => h3 i).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm]

/-- **Costs near a line of gates**, the hypothesis of `CoreHam.line_locality` and
`CoreHam.line_locality_self`. Here `S₀` is any set, for instance the support of the evolved operator, and `γ`
contains the supports of the small gates of `N`. There are at most `n₁` end regions. The length `s` and the
radius `R` of the cones are at most `a l₀`. For the few-balls condition see `FewBalls.of_tips`,
`FewBalls.of_long` and `FewBalls.union_left`. It is needed only for radii larger than `R`, so lengths up to
`R` in these lemmas have the ratio `a = 1`. -/
theorem coneCost (h : TameList γ E T s N R K) (hRT : R ≤ T) {r₀ : ℕ} {b : ℝ} {B : Type*} [Fintype B]
    (P : CoreHam L q r₀ b B) {S₀ : Finset (Site L)} (W : Finset (Site L)) {n₀ n₁ C a l₀ l₁ : ℕ}
    (hs : s ≤ a * l₀) (hR : R ≤ a * l₀) (hl : l₀ ≤ l₁) (h5 : 5 ≤ l₁) (hL : l₁ ≤ L)
    (hγ : FewBalls γ (S₀ ∪ P.cores) n₀ C (l₀ + R) (l₁ + R)) (hE : #{j | (E j).Nonempty} ≤ n₁) :
    ConeCost (P.near S₀) W N logCost
      ((n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2)) * K) l₀ l₁ := by
  rw [show P.near S₀ = thicken (S₀ ∪ P.cores) from funext (near_eq_thicken P S₀)]
  refine h.coneCost_thicken hRT W hs hR hl h5 hL hγ ((card_le_card fun j hj => ?_).trans hE)
    (EndsLE.of_card hE _ _ _)
  rw [mem_filter_univ] at hj ⊢
  obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp hj
  exact ⟨x, hx⟩

/-- **The case without cores and without ends**, for instance for closed curves in the first pass. The set
`S₀` has diameter at most `C l₀`. -/
theorem coneCost_of_diamLE [IsEmpty J] (h : TameList γ E T s N R K) (hRT : R ≤ T) {r₀ : ℕ} {b : ℝ}
    {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B) (hP : P.cores = ∅) {S₀ : Finset (Site L)}
    (W : Finset (Site L)) {C a l₀ l₁ : ℕ} (hS₀ : DiamLE S₀ (C * l₀)) (hs : s ≤ a * l₀) (hR : R ≤ a * l₀)
    (hl : l₀ ≤ l₁) (h5 : 5 ≤ l₁) (hL : l₁ ≤ L) :
    ConeCost (P.near S₀) W N logCost ((2 * (C + 1) * (a + 1) + 55 * a + 6) * K) l₀ l₁ := by
  have hb : FewBalls γ (S₀ ∪ P.cores) 1 (C + 1) (l₀ + R) (l₁ + R) := by
    rw [hP, union_empty]
    exact FewBalls.of_diamLE (hS₀.mono (Nat.mul_le_mul_left C (Nat.le_add_right l₀ R))) γ _
  exact (h.coneCost hRT P W hs hR hl h5 hL hb (n₁ := 0) (by simp)).mono_const
    (le_of_eq (by push_cast; ring))

end TameList

/-! ### The restoration -/

namespace LineLists
variable {L r₀ : ℕ} [NeZero L] (G : Scales L r₀)

/-- The number of arcs of level `0` within distance `r` of a point. -/
theorem card_arc_image_le (x : ZMod L) (r : ℕ) :
    #(({y | cyc (x - y) ≤ r} : Finset (ZMod L)).image (arcIdx (G.num 0))) ≤ 2 * (r / G.s) + 3 := by
  refine (TorusGeometry.card_arcIdx_ball_le (G.num_pos 0) x r).trans ?_
  have h1 : G.num 0 * G.s ≤ L := by simpa [Scales.num] using G.le_L
  have h2 := Nat.lt_div_mul_add (a := r) G.s_pos
  have h3 : 2 * r * G.num 0 / L < 2 * (r / G.s) + 2 := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos L)]
    calc 2 * r * G.num 0 < 2 * (r / G.s * G.s + G.s) * G.num 0 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h2 two_pos) (G.num_pos 0)
      _ = (2 * (r / G.s) + 2) * (G.num 0 * G.s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  omega

omit [NeZero L] in
/-- The number of cells in terms of the numbers of arcs. -/
theorem card_idx_le_mul {X : Finset (Site L)} {A B : Finset ℕ}
    (h : ∀ x ∈ X, arcIdx (G.num 0) x.1 ∈ A ∧ arcIdx (G.num 0) x.2 ∈ B) :
    #(X.image (G.idx 0)) ≤ #A * #B := by
  rw [← card_product]
  exact card_le_card (image_subset_iff.mpr fun x hx => mem_product.mpr (h x hx))

end LineLists

namespace Scales
variable {L r₀ : ℕ} (G : Scales L r₀)

/-- **Few cells.** The sites of `Q` in a set of diameter `d` belong to at most `n (1 + d / s)` cells. This is
the hypothesis of `exists_alongLines_ratio`. It holds for the neighborhoods of radius `O(s)` of boundedly many
lines and closed curves. -/
def FewCells (Q : Finset (Site L)) (n : ℕ) : Prop :=
  ∀ (W : Finset (Site L)) (d : ℕ), DiamLE W d → #((W ∩ Q).image (G.idx 0)) ≤ n * (1 + d / G.s)

namespace FewCells
variable {G} {Q Q' : Finset (Site L)} {n n' : ℕ}

theorem mono (h : G.FewCells Q n) (hQ : Q' ⊆ Q) (hn : n ≤ n') : G.FewCells Q' n' := fun W d hd =>
  (card_le_card (image_subset_image (inter_subset_inter Subset.rfl hQ))).trans
    ((h W d hd).trans (Nat.mul_le_mul_right _ hn))

theorem union (h : G.FewCells Q n) (h' : G.FewCells Q' n') : G.FewCells (Q ∪ Q') (n + n') := fun W d hd => by
  rw [inter_union_distrib_left, image_union, add_mul]
  exact (card_union_le _ _).trans (add_le_add (h W d hd) (h' W d hd))

theorem biUnion {τ : Type*} {I : Finset τ} {Q : τ → Finset (Site L)} {n : τ → ℕ}
    (h : ∀ i ∈ I, G.FewCells (Q i) (n i)) : G.FewCells (I.biUnion Q) (∑ i ∈ I, n i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun W d _ => by simp
  | insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (h i (mem_insert_self i I)).union (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The cells of positions with sites in `Q`, the hypothesis `hline` of `Tame.of_cells`. -/
theorem positions (h : G.FewCells Q n) {ι : Type*} {l : List ι} {pos : ι → Site L} (hl : ∀ i ∈ l, pos i ∈ Q)
    (W : Finset (Site L)) (d : ℕ) (hd : DiamLE W d) :
    #((l.filter fun i => decide (pos i ∈ W)).map fun i => G.idx 0 (pos i)).toFinset ≤ n * (1 + d / G.s) := by
  refine (card_le_card fun k hk => ?_).trans (h W d hd)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
  exact mem_image_of_mem _ (mem_inter.mpr ⟨of_decide_eq_true h2, hl i h1⟩)

end FewCells

variable [NeZero L]

/-- **Cells along a horizontal or vertical line**: the sites with one coordinate within `a s` of a fixed
value. The boundary of a rectangle is covered by four such sets. -/
theorem fewCells_strip (y : ZMod L) (a : ℕ) :
    G.FewCells {x | cyc (y - x.2) ≤ a * G.s} (3 * (2 * a + 3)) ∧
      G.FewCells {x | cyc (y - x.1) ≤ a * G.s} (3 * (2 * a + 3)) := by
  have hy := card_arc_image_le G y (a * G.s)
  rw [Nat.mul_div_cancel _ G.s_pos] at hy
  constructor <;> intro W d hd <;> rcases W.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  · refine (card_idx_le_mul G fun x hx => ?_).trans ((Nat.mul_le_mul (card_arc_image_le G z.1 d) hy).trans ?_)
    · obtain ⟨h1, h2⟩ := mem_inter.mp hx
      exact ⟨mem_image_of_mem _ ((mem_filter_univ _).mpr ((Site.cyc_fst_le z x).trans (hd z hz x h1))),
        mem_image_of_mem _ ((mem_filter_univ _).mpr ((mem_filter_univ x).mp h2))⟩
    · nlinarith [Nat.zero_le (d / G.s)]
  · simp
  · refine (card_idx_le_mul G fun x hx => ?_).trans ((Nat.mul_le_mul hy (card_arc_image_le G z.2 d)).trans ?_)
    · obtain ⟨h1, h2⟩ := mem_inter.mp hx
      exact ⟨mem_image_of_mem _ ((mem_filter_univ _).mpr ((mem_filter_univ x).mp h2)),
        mem_image_of_mem _ ((mem_filter_univ _).mpr ((Site.cyc_snd_le z x).trans (hd z hz x h1)))⟩
    · nlinarith [Nat.zero_le (d / G.s)]

/-- **Cells along several lines**: the sites near the vertical lines at `y ∈ V` and the horizontal lines at
`y ∈ H`. -/
theorem fewCells_lines (V H : Finset (ZMod L)) (a : ℕ) :
    G.FewCells {x | (∃ y ∈ V, cyc (y - x.1) ≤ a * G.s) ∨ ∃ y ∈ H, cyc (y - x.2) ≤ a * G.s}
      ((#V + #H) * (3 * (2 * a + 3))) := by
  have h := (FewCells.biUnion (I := V) fun y _ => (G.fewCells_strip y a).2).union
    (FewCells.biUnion (I := H) fun y _ => (G.fewCells_strip y a).1)
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, ← add_mul] at h
  refine h.mono (fun x hx => ?_) le_rfl
  rcases (mem_filter_univ x).mp hx with ⟨y, hy, h1⟩ | ⟨y, hy, h1⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨y, hy, (mem_filter_univ x).mpr h1⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨y, hy, (mem_filter_univ x).mpr h1⟩)

/-- **Cells near a cut.** Let `C` be a set of terms, each with a site within `r₀` of one of the vertical lines
at `y ∈ V` or of one of the horizontal lines at `y ∈ H`, for instance the terms that cross lines or the
boundaries of rectangles. This gives the hypothesis of `exists_tameList_ratio`, with `ρ = 769 M ^ 2 s` and
`a = 770 M ^ 2`. -/
theorem fewCells_cut (V H : Finset (ZMod L)) {C : Finset (Finset (Site L))} (hC : ∀ Z ∈ C, DiamLE Z r₀ ∧
      ∃ z ∈ Z, (∃ y ∈ V, cyc (y - z.1) ≤ r₀) ∨ ∃ y ∈ H, cyc (y - z.2) ≤ r₀) {ρ a : ℕ}
    (hρ : ρ + 2 * r₀ ≤ a * G.s) : G.FewCells (nbhd (C.biUnion id) ρ) ((#V + #H) * (3 * (2 * a + 3))) := by
  refine (G.fewCells_lines V H a).mono (fun x hx => (mem_filter_univ x).mpr ?_) le_rfl
  obtain ⟨z', hz', h1⟩ := mem_nbhd.mp hx
  obtain ⟨Z, hZ, hz'⟩ := mem_biUnion.mp hz'
  obtain ⟨hd, z, hz, h2⟩ := hC Z hZ
  have h3 := hd z hz z' hz'
  have h4 := Site.dist_triangle z z' x
  refine h2.imp (fun ⟨y, hy, h5⟩ => ⟨y, hy, ?_⟩) fun ⟨y, hy, h5⟩ => ⟨y, hy, ?_⟩
  · have h6 : cyc (y - x.1) ≤ cyc (y - z.1) + cyc (z.1 - x.1) := cyc_sub_le _ _ _
    have h7 := Site.cyc_fst_le z x
    omega
  · have h6 : cyc (y - x.2) ≤ cyc (y - z.2) + cyc (z.2 - x.2) := cyc_sub_le _ _ _
    have h7 := Site.cyc_snd_le z x
    omega

variable {l : List (Finset (Site L))} (hl : l.Sublist G.order)
include hl

/-- Cones along the regions of the steps at level `0`. -/
theorem reachLE_region : ReachLE (G.region 0) l (388 * G.M * G.s) := fun Z =>
  (G.reached_region_subset hl Z).1.trans (thicken_mono Subset.rfl (by
    have h := G.side_zero_succ_le
    calc 388 * G.side 0 ≤ 388 * (G.M * G.s) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring))

/-- Cones along the patches of the right gates. -/
theorem reachLE_patch : ReachLE G.patch l (768 * G.M ^ 2 * G.s) := fun Z => (G.reached_patch_subset hl Z).1

variable {Q : Finset (Site L)} {n : ℕ} (hQ : G.FewCells Q n) (hlQ : ∀ Z ∈ l, anchor Z ∈ Q)
include hQ hlQ

/-- **The steps of the restoration at anchors along lines**, with their regions and costs at level `0`. The
anchors in the list `l` lie in a set `Q` with few cells. See `alongLines_steps` for the gates. -/
theorem tame_steps {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {γ : Finset (Site L)}
    (hγ : ∀ Z ∈ l, G.region 0 Z ⊆ γ) (T : ℕ) :
    Tame γ (noEnds L) T G.s (G.region 0) (fun Z => flowConst * ‖H.term Z‖) l (388 * G.M * G.s)
      (n * 3 * (flowConst * (324 * r₀ * G.M * b))) := by
  have hb := WeightedEvolution.strength_nonneg H
  have hκ := flowConst_nonneg
  refine (Tame.of_cells (noEnds L) T (pos := anchor) (cell := fun Z => G.idx 0 (anchor Z)) (n := n) (a := 1)
    G.s_pos (K := flowConst * (324 * r₀ * G.M * b)) (by positivity) hγ (G.reachLE_region hl)
    (fun Z hZ x hx => ?_) (fun Z _ => by positivity) (fun k => ?_) (hQ.positions hlQ)).mono_const
      (le_of_eq (by push_cast; ring))
  · rw [G.region_of_lt (G.mem_order.mp (hl.subset hZ)).1, len_zero] at hx
    have := mem_ball.mp hx
    omega
  · rw [List.sum_map_mul_left]
    exact (mul_le_mul_of_nonneg_left (G.sum_cell_le H hl k) hκ).trans_eq (by ring)

end Scales

/-- **The right gates of Lemma 13 at anchors along lines.** The anchors in the list `l` lie in a set `Q` with
few cells. The regions are the patches of radius `O(s)`. -/
theorem OrientedBase.exists_tame_right (r₀ M n : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {l : List (Finset (Site L))}, l.Sublist G.order →
        ∀ {Q : Finset (Site L)}, G.FewCells Q n → (∀ Z ∈ l, Scales.anchor Z ∈ Q) →
          ∀ {γ : Finset (Site L)}, (∀ Z ∈ l, G.patch Z ⊆ γ) → ∀ T : ℕ,
            Tame γ (noEnds L) T G.s G.patch (fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) l
              (768 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, n * (1 + 2 * (780 * M : ℕ)) * K, hC₀, by positivity, ?_⟩
  intro L q _ b H G hM hs l hl Q hQ hlQ γ hγ T
  have hb := WeightedEvolution.strength_nonneg H
  refine (Tame.of_cells (noEnds L) T (pos := Scales.anchor) (cell := fun Z => G.idx 0 (Scales.anchor Z))
    (n := n) (a := 780 * M) G.s_pos (K := K * (1 + b)) (by positivity) hγ (hM ▸ G.reachLE_patch hl)
    (fun Z _ x hx => ?_) (fun Z _ => logCost_nonneg _) (fun k => (h₁ H G hM hs).2 hl k)
    (hQ.positions hlQ)).mono_const (le_of_eq (by ring))
  refine (Scales.mem_ball.mp hx).trans ?_
  have h2 := G.side_zero_succ_le
  rw [hM] at h2
  calc 780 * G.side 0 ≤ 780 * (M * G.s) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **The right ratio of a cut** as a list of gates along lines, under the hypotheses of
`exists_alongLines_ratio`. The gates act within distance `O(s)` of the deleted terms. If other lists have
ends, use `Tame.withEnds`. -/
theorem OrientedBase.exists_tameList_ratio (r₀ M n : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H' H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        G.FewCells (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) n →
          ∀ T : ℕ, TameList (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) (noEnds L) T G.s (G.ratioList H' H C)
            (1536 * M ^ 2 * G.s) (κ * (1 + b)) := by
  obtain ⟨C₀, κ, hC₀, hκ, h₁⟩ := exists_tame_right r₀ M n
  refine ⟨C₀, 2 * κ, hC₀, by positivity, ?_⟩
  intro L q _ b H' H G hM hs C hC hline T
  set r := (G.tiltRule (q := q)).reach C with hr
  have hr' : r.Sublist G.order := Layout.reach_sublist _ _
  have hzone : ∀ Z ∈ r, G.patch Z ⊆ nbhd (C.biUnion id) (769 * M ^ 2 * G.s) := fun Z hZ => by
    have h2 := (G.zone_subset (q := q) hC rapid_A).2
    rw [hM] at h2
    rw [← G.tiltRule_region (q := q) (hr'.subset hZ)]
    exact (Layout.region_subset_zone hZ).trans h2
  have hsupp : ∀ H : Interaction L q r₀ b, ∀ Z ∈ r, (G.tiltRule.gate (G.ops H) Z).supp ⊆ G.patch Z :=
    fun H Z hZ => (G.tiltRule.gate_supp (G.ops H) Z (hr'.subset hZ)).trans
      (G.tiltRule_region (hr'.subset hZ)).subset
  have h2 := fun H : Interaction L q r₀ b => (h₁ H G hM hs hr' hline
    (fun Z hZ => hzone Z hZ (G.anchor_mem_patch Z)) hzone T).gates (hsupp H) fun Z _ => costLE_logCost _
  have h3 := (h2 H').ratio (h2 H) (EndsApart.of_isEmpty _ _)
  have e : 768 * M ^ 2 * G.s + 768 * M ^ 2 * G.s = 1536 * M ^ 2 * G.s := by ring
  have e' : κ * (1 + b) + κ * (1 + b) = 2 * κ * (1 + b) := by ring
  rwa [e, e'] at h3

end GibbsDepth
