import LocalExpectations.BranchVector
import GibbsDepth.OrientedBase

/-!
# The change of a product of layers

Let two products consist of the same number of layers, and let the gates correspond to each other, with the
same supports. This file writes the first product as an explicit list of small gates times the second product.

* `changeLayers`: the list. The change `g g'⁻¹` of one gate is moved to the left through the gates of the
  second product in the layers before it. The changes of one layer commute, but their supports overlap.
  `tileLayers` multiplies those that belong to one tile, and sorts the tiles by sixteen colors.
* `gprod_changeLayers`: the identity. It is exact and needs only that the supports are equal.
* `layer_changeLayers`: the supports in one layer are disjoint and have a bounded diameter.
* `size_changeLayers`: the sizes, in terms of the changes of single gates and of the costs of the gates.
* `agree_changeLayers`: every gate depends only on the data inside its support. The relation `Agree` says that
  two gates have the same support, and that they are equal if the data agree there.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### Commuting gates in sixteen layers -/

section Tiles
variable {L q : ℕ} [NeZero L]

/-- The gates of `l` whose supports have their anchor in the tile `t`, multiplied into one gate. The torus is
cut into `n * n` tiles. -/
def tileGate (n : ℕ) (l : List (Gate (Site L) q)) (t : ℕ × ℕ) : Gate (Site L) q :=
  Gate.ofList (l.filter fun g => decide (tileIdx n (Scales.anchor g.supp) = t))

/-- **Commuting gates in sixteen layers**, one for each colour of the tiles. -/
def tileLayers [NeZero q] (n : ℕ) (l : List (Gate (Site L) q)) : List (List (Gate (Site L) q)) :=
  BranchVector.colorLayers (fun t => finProdFinEquiv (tileColor 1 n t)) (tileIndices n) (tileGate n l)

namespace RoundingLayers

theorem length_tileLayers [NeZero q] (n : ℕ) (l : List (Gate (Site L) q)) : (tileLayers n l).length = 16 :=
  BranchVector.length_colorLayers _ _ _

theorem commute_tileGate {n : ℕ} {l : List (Gate (Site L) q)}
    (h : ∀ g ∈ l, ∀ g' ∈ l, Commute g.op g'.op) (t t' : ℕ × ℕ) :
    Commute (tileGate n l t).op (tileGate n l t').op := by
  change Commute (gprod _) (gprod _)
  refine commute_gprod fun g hg => (commute_gprod fun g' hg' => ?_).symm
  exact h g (List.mem_filter.mp hg).1 g' (List.mem_filter.mp hg').1

/-- The product of commuting gates does not change. -/
theorem gprod_tileLayers [NeZero q] {n : ℕ} (hn : 1 ≤ n) {l : List (Gate (Site L) q)}
    (h : ∀ g ∈ l, ∀ g' ∈ l, Commute g.op g'.op) : gprod (tileLayers n l).flatten = gprod l := by
  rw [tileLayers, BranchVector.gprod_colorLayers _ _ _ fun t t' _ => commute_tileGate h t t']
  have h₁ := gprod_eq_flatMap_blocks (fun g : Gate (Site L) q => tileIdx n (Scales.anchor g.supp))
    (tileIndices n).toList (nodup_toList _) id l (fun g _ => mem_toList.mpr (tileIdx_mem hn _))
    (List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun hg hg' _ _ => h _ hg _ hg')
      (List.pairwise_of_forall fun _ _ => trivial))
  rw [List.map_id] at h₁
  rw [h₁, List.flatMap, gprod_flatten, List.map_map]
  simp only [List.map_id]
  rfl

/-- The support of the gate of a tile lies in a neighborhood of the tile. -/
theorem tileGate_supp {n D : ℕ} {l : List (Gate (Site L) q)} (hD : ∀ g ∈ l, DiamLE g.supp D) (t : ℕ × ℕ) :
    (tileGate n l t).supp ⊆ thicken (tile L n t) D := by
  change suppUnion Gate.supp _ ⊆ _
  rw [suppUnion_subset_iff]
  intro g hg x hx
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hg
  exact mem_thicken.mpr ⟨Scales.anchor g.supp, mem_tile.mpr (of_decide_eq_true h₂),
    hD g h₁ x hx _ (Scales.anchor_mem ⟨x, hx⟩)⟩

theorem tileGate_supp_of_notMem {n : ℕ} (hn : 1 ≤ n) {l : List (Gate (Site L) q)} {t : ℕ × ℕ}
    (ht : t ∉ tileIndices n) : (tileGate n l t).supp = ∅ := by
  change suppUnion Gate.supp _ = ∅
  rw [List.filter_eq_nil_iff.mpr fun g _ => by
    simp only [decide_eq_true_eq]
    rintro rfl
    exact ht (tileIdx_mem hn _)]
  rfl

/-- **The layers of the tiles.** The supports of one layer are disjoint, and their diameters are bounded. -/
theorem layer_tileLayers [NeZero q] {n D : ℕ} (hn : 1 ≤ n) (hn' : n = 1 ∨ 2 * D ≤ L / n)
    {l : List (Gate (Site L) q)} (hD : ∀ g ∈ l, DiamLE g.supp D) {m : List (Gate (Site L) q)}
    (hm : m ∈ tileLayers n l) :
    DisjointLayer m ∧ ∀ g ∈ m, DiamLE g.supp (2 * (L / n) + 2 * D) ∧ ∃ t, g = tileGate n l t := by
  obtain ⟨h₁, h₂⟩ := BranchVector.mem_colorLayers hm fun t t' hne hc => by
    by_cases ht : t ∈ tileIndices n
    swap
    · rw [tileGate_supp_of_notMem hn ht]; exact disjoint_empty_left _
    by_cases ht' : t' ∈ tileIndices n
    swap
    · rw [tileGate_supp_of_notMem hn ht']; exact disjoint_empty_right _
    rcases hn' with rfl | hn'
    · refine absurd ?_ hne
      rw [mem_tileIndices, Nat.lt_one_iff, Nat.lt_one_iff] at ht ht'
      exact Prod.ext (ht.1.trans ht'.1.symm) (ht.2.trans ht'.2.symm)
    · exact disjoint_of_subset_left (tileGate_supp hD t) (disjoint_of_subset_right (tileGate_supp hD t')
        (disjoint_thicken_tile hn hne (finProdFinEquiv.injective hc) (by rwa [one_mul])))
  refine ⟨h₁, fun g hg => ?_⟩
  obtain ⟨t, -, rfl⟩ := h₂ g hg
  exact ⟨GateCalculus.diamLE_mono ((tile_diamLE hn t).thicken D) (tileGate_supp hD t) le_rfl, t, rfl⟩

end RoundingLayers

end Tiles

/-! ### The change of a product of layers -/

section Changes
variable {L q : ℕ} [NeZero L]

/-- The changes `g g'⁻¹` between two layers, moved to the left through the gates in `P`. -/
def movedChanges (P m m' : List (Gate (Site L) q)) : List (Gate (Site L) q) :=
  List.zipWith (fun g g' => Gate.push P (g.mul g'.symm)) m m'

/-- **The change of a product of layers.** The gates of `ls` and `ls'` correspond to each other. Every change
`g g'⁻¹` is moved to the left through the gates of `ls'` in the layers before it, and the changes of one layer
are sorted by `tileLayers`. The list `P` contains the gates of `ls'` that were used already. -/
def changeLayers [NeZero q] (n : ℕ) : List (Gate (Site L) q) → List (List (Gate (Site L) q)) →
    List (List (Gate (Site L) q)) → List (List (Gate (Site L) q))
  | P, m :: ls, m' :: ls' => tileLayers n (movedChanges P m m') ++ changeLayers n (P ++ m') ls ls'
  | _, _, _ => []

namespace RoundingLayers

/-- Two gates with the same support. -/
def Same (g g' : Gate (Site L) q) : Prop := g.supp = g'.supp

/-- Two gates with the same support and a small relative change. -/
structure Near (δ : ℝ) (g g' : Gate (Site L) q) : Prop where
  supp_eq : g.supp = g'.supp
  size_le : (g.mul g'.symm).size ≤ δ

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l')
    {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

variable {P m m' : List (Gate (Site L) q)} {ls ls' : List (List (Gate (Site L) q))}

theorem mem_zipWith {α β γ : Type*} {f : α → β → γ} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {c : γ} (hc : c ∈ List.zipWith f l l') :
    ∃ a ∈ l, ∃ b ∈ l', R a b ∧ c = f a b := by
  induction h with
  | nil => exact absurd hc List.not_mem_nil
  | cons h _ ih =>
    rw [List.zipWith_cons_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, h, rfl⟩
    · obtain ⟨a, ha, b, hb, h⟩ := ih hc
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩

/-- Every moved change belongs to a pair of gates. -/
theorem mem_movedChanges {R : Gate (Site L) q → Gate (Site L) q → Prop} (h : List.Forall₂ R m m')
    {g : Gate (Site L) q} (hg : g ∈ movedChanges P m m') :
    ∃ g₁ ∈ m, ∃ g₂ ∈ m', R g₁ g₂ ∧ g = Gate.push P (g₁.mul g₂.symm) := mem_zipWith h hg

/-- The product of the changes of one layer. -/
theorem gprod_zipWith (h : List.Forall₂ Same m m') (hd : DisjointLayer m') :
    gprod (List.zipWith (fun g g' => g.mul g'.symm) m m') = gprod m * ginv m' := by
  induction h with
  | nil => simp
  | @cons g g' m m' hg hm ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hd
    have h₃ : Commute g'.inv (gprod m) := commute_gprod fun g₁ hg₁ => by
      obtain ⟨g₂, hg₂, h₄⟩ := forall₂_exists_left hm hg₁
      exact Gate.commute_inv_op (h₄ ▸ h₁ g₂ hg₂)
    have h₄ : Commute g'.inv (ginv m') := commute_ginv fun g₂ hg₂ => Gate.commute_inv_op (h₁ g₂ hg₂)
    rw [List.zipWith_cons_cons, gprod_cons, ih h₂, gprod_cons, ginv_cons, Gate.mul_op]
    change g.op * g'.inv * _ = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g'.inv, h₃.eq, Matrix.mul_assoc (gprod m), h₄.eq]
    simp only [Matrix.mul_assoc]

theorem gprod_movedChanges (h : List.Forall₂ Same m m') (hd : DisjointLayer m') :
    gprod (movedChanges P m m') = gprod P * (gprod m * ginv m') * ginv P := by
  have h₁ : movedChanges P m m' =
      (List.zipWith (fun g g' => g.mul g'.symm) m m').map (Gate.push P) := by
    rw [List.map_zipWith]; rfl
  rw [h₁, gprod_map_push, gprod_zipWith h hd]

theorem disjointLayer_left (h : List.Forall₂ Same m m') (hd : DisjointLayer m') : DisjointLayer m := by
  induction h with
  | nil => exact disjointLayer_nil
  | cons hg hm ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hd
    refine List.pairwise_cons.mpr ⟨fun g₁ hg₁ => ?_, ih h₂⟩
    obtain ⟨g₂, hg₂, h₃⟩ := forall₂_exists_left hm hg₁
    rw [show _ = _ from hg, show _ = _ from h₃]
    exact h₁ g₂ hg₂

/-- The moved changes of one layer commute. -/
theorem commute_movedChanges (h : List.Forall₂ Same m m') (hd : DisjointLayer m') :
    ∀ g ∈ movedChanges P m m', ∀ g' ∈ movedChanges P m m', Commute g.op g'.op := by
  have key : (List.zipWith (fun g g' : Gate (Site L) q => g.mul g'.symm) m m').Pairwise
      fun g g' => Disjoint g.supp g'.supp := by
    induction h with
    | nil => exact List.Pairwise.nil
    | @cons g g' m m' hg hm ih =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hd
      rw [List.zipWith_cons_cons]
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih h₂⟩
      obtain ⟨g₁, -, g₂, hg₂, h₃, rfl⟩ := mem_zipWith hm hc
      change Disjoint (g.supp ∪ g'.supp) (g₁.supp ∪ g₂.supp)
      rw [show g.supp = g'.supp from hg, show g₁.supp = g₂.supp from h₃, union_self, union_self]
      exact h₁ g₂ hg₂
  intro g hg g' hg'
  have e : movedChanges P m m' = (List.zipWith (fun g g' => g.mul g'.symm) m m').map (Gate.push P) := by
    rw [List.map_zipWith]; rfl
  rw [e] at hg hg'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hg'
  by_cases hcc : c = c'
  · rw [hcc]
  · refine Gate.commute_push ?_ P
    have h₁ := List.Pairwise.forall (R := fun g g' : Gate (Site L) q => Disjoint g.supp g'.supp)
      (fun _ _ h => h.symm) key hc hc' hcc
    exact Gate.commute h₁

/-- **The change of a product of layers**, exactly. -/
theorem gprod_changeLayers [NeZero q] {n : ℕ} (hn : 1 ≤ n) (h : List.Forall₂ (List.Forall₂ Same) ls ls')
    (hd : ∀ m' ∈ ls', DisjointLayer m') (P : List (Gate (Site L) q)) :
    gprod P * gprod ls.flatten = gprod (changeLayers n P ls ls').flatten * (gprod P * gprod ls'.flatten) := by
  induction h generalizing P with
  | nil => simp [changeLayers]
  | @cons m m' ls ls' hm hls ih =>
    have hm' := hd m' List.mem_cons_self
    have ih := ih (fun l hl => hd l (List.mem_cons_of_mem _ hl)) (P ++ m')
    rw [changeLayers, List.flatten_append, gprod_append, gprod_tileLayers hn (commute_movedChanges hm hm'),
      gprod_movedChanges hm hm', List.flatten_cons, List.flatten_cons, gprod_append, gprod_append]
    rw [gprod_append, Matrix.mul_assoc (gprod P) (gprod m'), Matrix.mul_assoc (gprod P) (gprod m')] at ih
    rw [Matrix.mul_assoc _ (gprod (changeLayers n (P ++ m') ls ls').flatten), ← ih]
    simp only [Matrix.mul_assoc, ginv_mul_gprod_mul]

theorem length_changeLayers [NeZero q] (n : ℕ) (h : List.Forall₂ (List.Forall₂ Same) ls ls')
    (P : List (Gate (Site L) q)) : (changeLayers n P ls ls').length = ls'.length * 16 := by
  induction h generalizing P with
  | nil => rfl
  | cons _ _ ih =>
    rw [changeLayers, List.length_append, length_tileLayers, ih, List.length_cons]
    ring

end RoundingLayers

end Changes

/-! ### The supports of the changes -/

section Changes
variable {L q : ℕ} [NeZero L]

namespace RoundingLayers
variable {δ : ℝ} {P m m' : List (Gate (Site L) q)} {ls ls' Ps : List (List (Gate (Site L) q))} {n D k : ℕ}

theorem supp_mul_symm {g g' : Gate (Site L) q} (h : Same g g') : (g.mul g'.symm).supp = g'.supp := by
  change g.supp ∪ g'.supp = _
  rw [show g.supp = g'.supp from h, union_self]

/-- The support of a moved change. -/
theorem supp_moved (hP : Layered k D Ps) {g g' : Gate (Site L) q} (h : Same g g') :
    (Gate.push Ps.flatten (g.mul g'.symm)).supp ⊆ nbhd g'.supp (k * D) := by
  change cone Ps.flatten.reverse (g.mul g'.symm).supp ⊆ _
  rw [supp_mul_symm h]
  exact hP.cone_reverse_subset_nbhd _

theorem diam_moved (hP : Layered k D Ps) {g g' : Gate (Site L) q} (h : Same g g') (hg : DiamLE g'.supp D) :
    DiamLE (Gate.push Ps.flatten (g.mul g'.symm)).supp ((2 * k + 1) * D) :=
  GateCalculus.diamLE_mono (hg.nbhd (k * D)) (supp_moved hP h) (le_of_eq (by ring))

theorem layered_left (hP : Layered k D (Ps ++ ls')) : Layered k D Ps := by
  refine ⟨le_trans ?_ hP.1, fun l hl => hP.2 l (List.mem_append_left _ hl)⟩
  rw [List.length_append]
  exact Nat.le_add_right _ _

theorem layered_shift (hP : Layered k D (Ps ++ m' :: ls')) : Layered k D ((Ps ++ [m']) ++ ls') := by
  rwa [List.append_assoc, List.singleton_append]

/-- **The layers of the changes** have disjoint supports of bounded diameter. -/
theorem layer_changeLayers [NeZero q] (hn : 1 ≤ n) (hn' : n = 1 ∨ 2 * ((2 * k + 1) * D) ≤ L / n)
    (h : List.Forall₂ (List.Forall₂ Same) ls ls') (hP : Layered k D (Ps ++ ls')) :
    ∀ m ∈ changeLayers n Ps.flatten ls ls', DisjointLayer m ∧
      ∀ g ∈ m, DiamLE g.supp (2 * (L / n) + 2 * ((2 * k + 1) * D)) := by
  induction h generalizing Ps with
  | nil => exact fun m hm => absurd hm List.not_mem_nil
  | @cons m₁ m' ls ls' hm hls ih =>
    intro m hmem
    rw [changeLayers, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨h₁, h₂⟩ := layer_tileLayers hn hn' (fun g hg => by
        obtain ⟨g₁, -, g₂, hg₂, h₃, rfl⟩ := mem_movedChanges hm hg
        exact diam_moved (layered_left hP) h₃
          ((hP.2 m' (List.mem_append_right _ List.mem_cons_self)).2 g₂ hg₂)) hmem
      exact ⟨h₁, fun g hg => (h₂ g hg).1⟩
    · have e : Ps.flatten ++ m' = (Ps ++ [m']).flatten := by
        rw [List.flatten_append, List.flatten_singleton]
      rw [e] at hmem
      exact ih (layered_shift hP) m hmem

/-! ### The sizes -/

theorem nonempty_of_mem_hit {l : List (Gate (Site L) q)} {Z : Finset (Site L)} {g : Gate (Site L) q}
    (hg : g ∈ hit l Z) : g.supp.Nonempty := by
  induction l generalizing Z with
  | nil => exact absurd hg List.not_mem_nil
  | cons g' l ih =>
    by_cases h : Disjoint g'.supp Z
    · rw [hit_cons_of_disjoint h] at hg; exact ih hg
    · rw [hit_cons_of_not_disjoint h] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h
        exact ⟨x, hx⟩
      · exact ih hg

/-- The total cost of the gates through which a change moves. -/
def moveCost (k D : ℕ) (K : ℝ) : ℝ := (k * ((2 * D + 1) ^ 2 * (2 * (k * D) + 1) ^ 2) : ℕ) * K

theorem size_moved {K : ℝ} (hK : 0 ≤ K) (hP : Layered k D Ps)
    (hc : ∀ g ∈ Ps.flatten, g.supp.Nonempty → g.CostLE K) {g g' : Gate (Site L) q} (h : Near δ g g')
    (hg : DiamLE g'.supp D) :
    (Gate.push Ps.flatten (g.mul g'.symm)).size ≤ δ * Real.exp (2 * moveCost k D K) := by
  have h₁ : ∀ g₁ ∈ hit Ps.flatten.reverse (g.mul g'.symm).supp, g₁.CostLE K := fun g₁ hg₁ =>
    hc g₁ (List.mem_reverse.mp (mem_of_mem_hit hg₁)) (nonempty_of_mem_hit hg₁)
  refine (Gate.size_push_le (c := fun _ => K) h₁).trans ?_
  refine mul_le_mul h.size_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    ((Gate.size_nonneg _).trans h.size_le)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, supp_mul_symm h.supp_eq, moveCost]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hK
  rw [List.reverse_flatten]
  refine (hP.reverse.length_hit_le _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  exact EvoAux.card_le_of_diamLE hg

/-- The number of pairs of gates whose change is assigned to one tile. -/
theorem length_filter_moved (hP : Layered k D Ps) (hm : List.Forall₂ (Near δ) m m') (hd : DisjointLayer m')
    (hD : ∀ g ∈ m', DiamLE g.supp D) (hE : (m'.filter fun g => decide (g.supp = ∅)).length ≤ 1) (t : ℕ × ℕ)
    (hn : 1 ≤ n) :
    ((movedChanges Ps.flatten m m').filter fun g => decide (tileIdx n (Scales.anchor g.supp) = t)).length ≤
      (2 * (2 * (L / n) + 2 * ((2 * k + 1) * D)) + 1) ^ 2 + 1 := by
  set Z := thicken (tile L n t) ((2 * k + 1) * D) with hZ
  have hcard : #Z ≤ (2 * (2 * (L / n) + 2 * ((2 * k + 1) * D)) + 1) ^ 2 :=
    EvoAux.card_le_of_diamLE ((tile_diamLE hn t).thicken _)
  -- count the second gates
  have key : ∀ {m m' : List (Gate (Site L) q)}, List.Forall₂ (Near δ) m m' → (∀ g ∈ m', DiamLE g.supp D) →
      ((movedChanges Ps.flatten m m').filter fun g => decide (tileIdx n (Scales.anchor g.supp) = t)).length ≤
        (m'.filter fun g => decide (g.supp = ∅)).length +
          (m'.filter fun g => decide (g.supp.Nonempty ∧ ¬ Disjoint g.supp Z)).length := by
    intro m m' hm hD
    induction hm with
    | nil => exact Nat.zero_le _
    | @cons g g' m m' hg hm ih =>
      have ih := ih fun g₁ hg₁ => hD g₁ (List.mem_cons_of_mem _ hg₁)
      have e : movedChanges Ps.flatten (g :: m) (g' :: m') =
          Gate.push Ps.flatten (g.mul g'.symm) :: movedChanges Ps.flatten m m' := rfl
      rw [e]
      by_cases ht : tileIdx n (Scales.anchor (Gate.push Ps.flatten (g.mul g'.symm)).supp) = t
      swap
      · rw [List.filter_cons_of_neg (by simpa using ht)]
        refine ih.trans (Nat.add_le_add ?_ ?_)
        · exact (List.Sublist.filter _ (List.sublist_cons_self _ _)).length_le
        · exact (List.Sublist.filter _ (List.sublist_cons_self _ _)).length_le
      rw [List.filter_cons_of_pos (by simpa using ht), List.length_cons]
      by_cases he : g'.supp = ∅
      · rw [List.filter_cons_of_pos (by simpa using he), List.length_cons]
        have h₁ := (List.Sublist.filter
          (fun g : Gate (Site L) q => decide (g.supp.Nonempty ∧ ¬ Disjoint g.supp Z))
          (List.sublist_cons_self g' m')).length_le
        omega
      · have hne : g'.supp.Nonempty := nonempty_iff_ne_empty.mpr he
        have h₂ : ¬ Disjoint g'.supp Z := by
          obtain ⟨x, hx⟩ := hne
          have hx' : x ∈ (Gate.push Ps.flatten (g.mul g'.symm)).supp :=
            subset_cone _ _ (by rw [supp_mul_symm hg.supp_eq]; exact hx)
          refine not_disjoint_iff.mpr ⟨x, hx, mem_thicken.mpr ⟨_, mem_tile.mpr ht, ?_⟩⟩
          exact diam_moved hP hg.supp_eq (hD g' List.mem_cons_self) x hx' _ (Scales.anchor_mem ⟨x, hx'⟩)
        rw [List.filter_cons_of_neg (by simpa using he), List.filter_cons_of_pos (by simpa using ⟨hne, h₂⟩),
          List.length_cons]
        omega
  refine (key hm hD).trans ?_
  have h₃ : (m'.filter fun g => decide (g.supp.Nonempty ∧ ¬ Disjoint g.supp Z)).length ≤ #Z :=
    length_le_card_of_pairwise_disjoint (S := Gate.supp) (hd.filter _) fun g hg =>
      (of_decide_eq_true (List.mem_filter.mp hg).2).2
  omega

/-- **The sizes of the changes.** The number `δ` bounds the changes of single gates, and `K` the costs of the
gates through which they move. -/
theorem size_changeLayers [NeZero q] {K : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hn : 1 ≤ n)
    (hn' : n = 1 ∨ 2 * ((2 * k + 1) * D) ≤ L / n) (h : List.Forall₂ (List.Forall₂ (Near δ)) ls ls')
    (hP : Layered k D (Ps ++ ls')) (hc : ∀ g ∈ (Ps ++ ls').flatten, g.supp.Nonempty → g.CostLE K)
    (hE : ∀ m' ∈ ls', (m'.filter fun g => decide (g.supp = ∅)).length ≤ 1) :
    ∀ g ∈ (changeLayers n Ps.flatten ls ls').flatten, g.size ≤
      Real.exp (((2 * (2 * (L / n) + 2 * ((2 * k + 1) * D)) + 1) ^ 2 + 1 : ℕ) *
        (δ * Real.exp (2 * moveCost k D K))) - 1 := by
  induction h generalizing Ps with
  | nil => exact fun m hm => absurd hm List.not_mem_nil
  | @cons m₁ m' ls ls' hm hls ih =>
    intro g hg
    rw [changeLayers, List.flatten_append, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp hg
      have hP' := layered_left hP
      have hd := hP.2 m' (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨-, h₂⟩ := layer_tileLayers hn hn' (fun g hg => by
        obtain ⟨g₁, -, g₂, hg₂, h₃, rfl⟩ := mem_movedChanges hm hg
        exact diam_moved hP' h₃.supp_eq (hd.2 g₂ hg₂)) hl
      obtain ⟨-, t, rfl⟩ := h₂ g hg
      refine (Gate.size_ofList_le _).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      have h₃ : ∀ x ∈ ((movedChanges Ps.flatten m₁ m').filter fun g =>
          decide (tileIdx n (Scales.anchor g.supp) = t)).map Gate.size,
          x ≤ δ * Real.exp (2 * moveCost k D K) := fun x hx => by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
        obtain ⟨g₁, -, g₂, hg₂, h₄, rfl⟩ := mem_movedChanges hm (List.mem_filter.mp hc').1
        exact size_moved hK hP' (fun g' hg' => hc g' (by
          rw [List.flatten_append]; exact List.mem_append_left _ hg')) h₄ (hd.2 g₂ hg₂)
      refine (List.sum_le_card_nsmul _ _ h₃).trans ?_
      rw [List.length_map, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (mul_nonneg hδ (Real.exp_pos _).le)
      exact length_filter_moved hP' hm hd.1 hd.2 (hE m' List.mem_cons_self) t hn
    · have e : Ps.flatten ++ m' = (Ps ++ [m']).flatten := by
        rw [List.flatten_append, List.flatten_singleton]
      rw [e] at hg
      refine ih (layered_shift hP) (fun g hg => hc g ?_) (fun l hl => hE l (List.mem_cons_of_mem _ hl)) g hg
      rwa [List.append_assoc, List.singleton_append] at hg

end RoundingLayers

end Changes

/-! ### Locality -/

section Local
variable {L q : ℕ} [NeZero L]

/-- **Two gates that agree if the data agree.** They have the same support, and they are equal if the
condition `A` holds for their support. In the applications `A S` says that two interactions have the same
terms in `S`. -/
def Agree (A : Finset (Site L) → Prop) (g g₁ : Gate (Site L) q) : Prop :=
  g.supp = g₁.supp ∧ (A g.supp → g = g₁)

namespace RoundingLayers
variable {A : Finset (Site L) → Prop} {g g₁ g' g₁' : Gate (Site L) q} {l l₁ : List (Gate (Site L) q)}
  {ls ls₁ ls' ls₁' : List (List (Gate (Site L) q))}

theorem agree_symm (h : Agree A g g₁) : Agree A g.symm g₁.symm :=
  ⟨h.1, fun hA => by rw [h.2 hA]⟩

theorem agree_adj (h : Agree A g g₁) : Agree A g.adj g₁.adj :=
  ⟨h.1, fun hA => by rw [h.2 hA]⟩

theorem agree_mul (hA : ∀ S T, S ⊆ T → A T → A S) (h : Agree A g g₁) (h' : Agree A g' g₁') :
    Agree A (g.mul g') (g₁.mul g₁') := by
  refine ⟨?_, fun h₁ => ?_⟩
  · change g.supp ∪ g'.supp = g₁.supp ∪ g₁'.supp
    rw [h.1, h'.1]
  · rw [h.2 (hA _ _ subset_union_left h₁), h'.2 (hA _ _ subset_union_right h₁)]

theorem supp_eq_of_agree (h : List.Forall₂ (Agree A) l l₁) : l.map Gate.supp = l₁.map Gate.supp := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]

theorem eq_of_agree (h : List.Forall₂ (Agree A) l l₁) (hl : ∀ g ∈ l, A g.supp) : l = l₁ := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [h.2 (hl _ List.mem_cons_self), ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]

/-- The gates that hit a set are the same if the data agree on the cone. -/
theorem hit_eq_of_agree (hA : ∀ S T, S ⊆ T → A T → A S) (h : List.Forall₂ (Agree A) l l₁)
    (Z : Finset (Site L))
    (hZ : A (cone l Z)) : hit l Z = hit l₁ Z := by
  induction h generalizing Z with
  | nil => rfl
  | @cons g g₁ l l₁ h _ ih =>
    by_cases hd : Disjoint g.supp Z
    · rw [hit_cons_of_disjoint hd, hit_cons_of_disjoint (h.1 ▸ hd)]
      rw [cone_cons_of_disjoint hd] at hZ
      exact ih Z hZ
    · rw [hit_cons_of_not_disjoint hd, hit_cons_of_not_disjoint (h.1 ▸ hd), ← h.1]
      rw [cone_cons_of_not_disjoint hd] at hZ
      rw [ih _ hZ, h.2 (hA _ _ (subset_union_right.trans (subset_cone _ _)) hZ)]

theorem agree_reverse (h : List.Forall₂ (Agree A) l l₁) : List.Forall₂ (Agree A) l.reverse l₁.reverse :=
  List.rel_reverse h

theorem gate_ext {g g₁ : Gate (Site L) q} (h : g.supp = g₁.supp) (h' : g.op = g₁.op) : g = g₁ := by
  have h₂ := Gate.inv_eq_of_op_eq h'
  cases g; cases g₁
  simp only at h h' h₂
  subst h; subst h'; subst h₂
  rfl

/-- A moved gate depends only on the data in its support. -/
theorem agree_push (hA : ∀ S T, S ⊆ T → A T → A S) (h : List.Forall₂ (Agree A) l l₁) (hg : Agree A g g₁) :
    Agree A (Gate.push l g) (Gate.push l₁ g₁) := by
  have h₁ : cone l.reverse g.supp = cone l₁.reverse g₁.supp := by
    rw [hg.1]
    refine cone_congr ?_
    rw [List.map_reverse, List.map_reverse, supp_eq_of_agree h]
  refine ⟨h₁, fun h₂ => ?_⟩
  change A (cone l.reverse g.supp) at h₂
  have h₃ := hg.2 (hA _ _ (subset_cone _ _) h₂)
  subst h₃
  refine gate_ext h₁ ?_
  rw [Gate.push_op, Gate.push_op, conj_eq_hit_reverse l g.supp_op, conj_eq_hit_reverse l₁ g.supp_op,
    hit_eq_of_agree hA (agree_reverse h) _ h₂]

theorem agree_conj (hA : ∀ S T, S ⊆ T → A T → A S) (h : List.Forall₂ (Agree A) l l₁) (hg : Agree A g g₁) :
    Agree A (Gate.conj l g) (Gate.conj l₁ g₁) := by
  have h₁ : cone l g.supp = cone l₁ g₁.supp := by
    rw [hg.1]
    exact cone_congr (supp_eq_of_agree h)
  refine ⟨h₁, fun h₂ => ?_⟩
  change A (cone l g.supp) at h₂
  have h₃ := hg.2 (hA _ _ (subset_cone _ _) h₂)
  subst h₃
  refine gate_ext h₁ ?_
  rw [Gate.conj_op, Gate.conj_op, conj_eq_hit l g.supp_op, conj_eq_hit l₁ g.supp_op,
    hit_eq_of_agree hA h _ h₂]

theorem suppUnion_eq_of_agree (h : List.Forall₂ (Agree A) l l₁) :
    suppUnion Gate.supp l = suppUnion Gate.supp l₁ := by
  rw [suppUnion, suppUnion, supp_eq_of_agree h]

theorem agree_ofList (hA : ∀ S T, S ⊆ T → A T → A S) (h : List.Forall₂ (Agree A) l l₁) :
    Agree A (Gate.ofList l) (Gate.ofList l₁) := by
  refine ⟨suppUnion_eq_of_agree h, fun h₁ => ?_⟩
  rw [eq_of_agree h fun g hg => hA _ _ (subset_suppUnion hg) h₁]

/-- The product of a list as a gate on a given set. -/
theorem agree_group (hA : ∀ S T, S ⊆ T → A T → A S) {Z : Finset (Site L)} (h : List.Forall₂ (Agree A) l l₁)
    (hl : ∀ g ∈ l, g.supp ⊆ Z) (hl₁ : ∀ g ∈ l₁, g.supp ⊆ Z) :
    Agree A (Gate.group Z l hl) (Gate.group Z l₁ hl₁) := by
  refine ⟨rfl, fun h₁ => gate_ext rfl ?_⟩
  change gprod l = gprod l₁
  rw [eq_of_agree h fun g hg => hA _ _ (hl g hg) h₁]

/-- A selection by the supports preserves the relation. -/
theorem agree_filter (h : List.Forall₂ (Agree A) l l₁) (p : Finset (Site L) → Bool) :
    List.Forall₂ (Agree A) (l.filter fun g => p g.supp) (l₁.filter fun g => p g.supp) := by
  induction h with
  | nil => exact .nil
  | @cons g g₁ l l₁ h _ ih =>
    by_cases hp : p g.supp = true
    · have hp₁ : p g₁.supp = true := h.1 ▸ hp
      rw [List.filter_cons_of_pos (p := fun g : Gate (Site L) q => p g.supp) hp,
        List.filter_cons_of_pos (p := fun g : Gate (Site L) q => p g.supp) hp₁]
      exact .cons h ih
    · have hp₁ : ¬ p g₁.supp = true := h.1 ▸ hp
      rw [List.filter_cons_of_neg (p := fun g : Gate (Site L) q => p g.supp) hp,
        List.filter_cons_of_neg (p := fun g : Gate (Site L) q => p g.supp) hp₁]
      exact ih

theorem agree_tileLayers [NeZero q] (hA : ∀ S T, S ⊆ T → A T → A S) (n : ℕ)
    (h : List.Forall₂ (Agree A) l l₁) :
    List.Forall₂ (List.Forall₂ (Agree A)) (tileLayers n l) (tileLayers n l₁) := by
  rw [tileLayers, tileLayers, BranchVector.colorLayers, BranchVector.colorLayers, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  intro c _
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun t _ => agree_ofList hA (agree_filter h fun S => decide (tileIdx n (Scales.anchor S) = t))

theorem agree_zipWith {f : Gate (Site L) q → Gate (Site L) q → Gate (Site L) q}
    {f₁ : Gate (Site L) q → Gate (Site L) q → Gate (Site L) q}
    (hf : ∀ g g₁ g' g₁', Agree A g g₁ → Agree A g' g₁' → Agree A (f g g') (f₁ g₁ g₁'))
    {m m₁ m' m₁' : List (Gate (Site L) q)} (h : List.Forall₂ (Agree A) m m₁)
    (h' : List.Forall₂ (Agree A) m' m₁') :
    List.Forall₂ (Agree A) (List.zipWith f m m') (List.zipWith f₁ m₁ m₁') := by
  induction h generalizing m' m₁' with
  | nil => rw [List.zipWith_nil_left, List.zipWith_nil_left]; exact .nil
  | cons hg _ ih =>
    cases h' with
    | nil => rw [List.zipWith_nil_right, List.zipWith_nil_right]; exact .nil
    | cons hg' h' =>
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons]
      exact .cons (hf _ _ _ _ hg hg') (ih h')

/-- **The changes are local.** A gate depends only on the data in its support. -/
theorem agree_changeLayers [NeZero q] (hA : ∀ S T, S ⊆ T → A T → A S) (n : ℕ)
    (h : List.Forall₂ (List.Forall₂ (Agree A)) ls ls₁) (h' : List.Forall₂ (List.Forall₂ (Agree A)) ls' ls₁')
    {P P₁ : List (Gate (Site L) q)} (hP : List.Forall₂ (Agree A) P P₁) :
    List.Forall₂ (List.Forall₂ (Agree A)) (changeLayers n P ls ls') (changeLayers n P₁ ls₁ ls₁') := by
  induction h generalizing ls' ls₁' P P₁ with
  | nil => simp only [changeLayers]; exact .nil
  | cons hm _ ih =>
    cases h' with
    | nil => simp only [changeLayers]; exact .nil
    | cons hm' h' =>
      rw [changeLayers, changeLayers]
      refine List.rel_append (agree_tileLayers hA n ?_) (ih h' (List.rel_append hP hm'))
      exact agree_zipWith (fun g g₁ g' g₁' hg hg' =>
        agree_push hA hP (agree_mul hA hg (agree_symm hg'))) hm hm'

end RoundingLayers

end Local

end LocalExpectations
