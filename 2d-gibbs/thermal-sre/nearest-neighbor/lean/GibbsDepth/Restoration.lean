import GibbsDepth.FlowProducts
import GibbsDepth.TorusGeometry
import GibbsDepth.GateCalculus
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Sequential restoration of the interactions, Section 7

`H : Interaction L q r₀ b` stands for `K = βH` with `b = βJ`. The terms that cross the boundaries of the
initial cells are restored one at a time, in an order that does not depend on `H`.

* `Scales`: the lengths `r_j = M^j s = Scales.len j` and `l_j = Scales.side j` of Eq. (86), and the nested
  tiles `Scales.idx j`.
* `Scales.lev Z`: the stage of a term, the least level at which its support lies in one tile. `Scales.order`
  sorts the crossing supports by `Scales.code`: first the stage, and then the colors of the tiles that
  contain the anchor, starting with the largest tiles, see `Scales.code_eq`.
* `Scales.ham`, `Scales.steps`, `Scales.Uamp`, `Scales.Vamp`: the steps of the comparison at level `j` and
  their products. `Scales.exact_relation` and `Scales.exp_neg_energy` are Eqs. (89) and (91).
* `Scales.stepGate`: a step as a gate on its region `Scales.region`, for either kernel.
* `Scales.sum_crossing_le`: the strength of the crossing terms near a region.

**The chain lemma of Section 7.3.** The terms of stages after `i` are grouped into blocks by their stage and
their tile of level `i`.

* `Scales.card_pre_le`: in a region smaller than a tile of level `i + 1` the prefixes of the codes down to
  level `i` take at most `192 = 12 · 16` values, for `16` colors. If the terms of stage `i` are included the
  bound is `256`.
* `Scales.length_chain_le`, `Scales.chain_of_terms`: hence a chain meets at most that many blocks.
* `Scales.exists_height`, `Scales.pairwise_height`: the form in which this is used. Every block has a height
  below `192` or `256`. If the enlarged tiles of a term and of a later term meet, they belong to one block,
  or the later block is higher.
* `Scales.cone_subset_of_zone`: cones through the terms of stages after `i` have radius `O(l_i)`.
* `Restoration.blockLayers`: the blocks of one height form a layer with disjoint supports.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace Restoration

/-- Sums of terms are Hermitian. -/
theorem isHermitian_sum {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)
    (A : Finset (Finset (Site L))) : (∑ Y ∈ A, H.term Y).IsHermitian :=
  EvoAux.isHermitian_sum fun Y _ => H.hermitian Y

/-- The bound on the strength at a site is nonnegative. -/
theorem strength_nonneg {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) : 0 ≤ b :=
  (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0)

/-- Four arcs that are pairwise equal or adjacent form at most one adjacent pair. -/
theorem clique {N k₁ k₂ k₃ k₄ : ℕ} (hN : 4 ≤ N) (h₁ : k₁ < N) (h₂ : k₂ < N) (h₃ : k₃ < N)
    (h₄ : k₄ < N) (h₁₂ : k₁ ≠ k₂) (h₃₄ : k₃ ≠ k₄) (a₁₂ : arcDist N k₁ k₂ ≤ 1)
    (a₁₃ : arcDist N k₁ k₃ ≤ 1) (a₁₄ : arcDist N k₁ k₄ ≤ 1) (a₂₃ : arcDist N k₂ k₃ ≤ 1)
    (a₂₄ : arcDist N k₂ k₄ ≤ 1) : (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃) := by
  rw [arcDist_le_one_iff h₁ h₂] at a₁₂
  rw [arcDist_le_one_iff h₁ h₃] at a₁₃
  rw [arcDist_le_one_iff h₁ h₄] at a₁₄
  rw [arcDist_le_one_iff h₂ h₃] at a₂₃
  rw [arcDist_le_one_iff h₂ h₄] at a₂₄
  rcases a₁₂ with a₁₂ | a₁₂ | a₁₂ | a₁₂ | a₁₂ <;> rcases a₁₃ with a₁₃ | a₁₃ | a₁₃ | a₁₃ | a₁₃ <;>
    rcases a₁₄ with a₁₄ | a₁₄ | a₁₄ | a₁₄ | a₁₄ <;> omega

/-- A chain with steps of length at most `t` stays within `m t` of its start after `m` steps. -/
theorem dist_le_of_isChain {L : ℕ} {ι : Type*} {f : ι → Site L} {t : ℕ} {a : ι} {c : List ι}
    (h : (a :: c).IsChain fun a b => Site.dist (f a) (f b) ≤ t) :
    ∀ b ∈ a :: c, Site.dist (f a) (f b) ≤ c.length * t := by
  induction c generalizing a with
  | nil =>
    intro b hb
    rw [List.mem_singleton.mp hb, Site.dist_self]
    exact Nat.zero_le _
  | cons a' c ih =>
    intro b hb
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [Site.dist_self]; exact Nat.zero_le _
    · have h₁ := ih h.2 b hb
      have h₂ := Site.dist_triangle (f a) (f a') (f b)
      rw [List.length_cons, add_mul, one_mul]
      omega

/-- Combine a relation between consecutive entries with a relation between all pairs. -/
theorem isChain_of_pairwise {ι : Type*} {R S T : ι → ι → Prop} {l : List ι} (h : l.IsChain R)
    (h' : l.Pairwise S) (H : ∀ a b, a ∈ l → b ∈ l → R a b → S a b → T a b) : l.IsChain T := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      rw [List.isChain_cons_cons] at h ⊢
      rw [List.pairwise_cons] at h'
      exact ⟨H a b (by simp) (by simp) h.1 (h'.1 b (by simp)),
        ih h.2 h'.2 fun x y hx hy => H x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)⟩

/-- If all chains of a relation on a set have at most `N` members, its elements have heights below `N`
that increase along the relation. -/
theorem exists_height {κ : Type*} (A : κ → Prop) (R : κ → κ → Prop) {N : ℕ} (hN : 0 < N)
    (h : ∀ c : List κ, (∀ a ∈ c, A a) → c.IsChain R → c.length ≤ N) :
    ∃ f : κ → ℕ, (∀ a, f a < N) ∧ ∀ a b, A a → A b → R a b → f a < f b := by
  classical
  let P (a : κ) (m : ℕ) : Prop := ∃ c : List κ, (∀ x ∈ c, A x) ∧ (c ++ [a]).IsChain R ∧ c.length = m
  have h₁ : ∀ a m, A a → P a m → m + 1 ≤ N := by
    rintro a m ha ⟨c, h₁, h₂, rfl⟩
    have := h _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h₁ x hx
      · rwa [List.mem_singleton.mp hx]) h₂
    simpa using this
  have h₀ : ∀ a, P a 0 := fun a => ⟨[], by simp, by simp, rfl⟩
  have hs : ∀ a, P a (Nat.findGreatest (P a) N) := fun a => Nat.findGreatest_spec (Nat.zero_le N) (h₀ a)
  refine ⟨fun a => if A a then Nat.findGreatest (P a) N else 0, fun a => ?_, fun a b ha hb hab => ?_⟩
  · dsimp only
    split_ifs with ha
    · exact h₁ a _ ha (hs a)
    · exact hN
  · simp only [if_pos ha, if_pos hb]
    obtain ⟨c, h₂, h₃, h₄⟩ := hs a
    have h₅ := h₁ a _ ha (hs a)
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_findGreatest h₅ ⟨c ++ [a], ?_, ?_, ?_⟩)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h₂ x hx
      · rwa [List.mem_singleton.mp hx]
    · rw [List.isChain_append]
      refine ⟨h₃, by simp, fun x hx y hy => ?_⟩
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq, List.head?_cons] at hx hy
      rw [← hx, ← hy]
      exact hab
    · rw [List.length_append, h₄, List.length_singleton]

/-- In a list without repetitions the entries before `Z` are found by `takeWhile`. -/
theorem takeWhile_eq {ι : Type*} [DecidableEq ι] {l₁ l₂ : List ι} {Z : ι}
    (h : (l₁ ++ Z :: l₂).Nodup) : (l₁ ++ Z :: l₂).takeWhile (fun Y => decide (Y ≠ Z)) = l₁ := by
  rw [List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp), List.append_nil]
  intro Y hY
  have := List.disjoint_of_nodup_append h hY
  simpa using fun h => this (List.mem_cons.mpr (Or.inl h))

theorem exactSteps_eq_map {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    (f : ι → Matrix n n ℂ) (l : List ι) (hl : l.Nodup) (K₀ : Matrix n n ℂ) :
    exactSteps K₀ (l.map f) =
      l.map fun Z => (K₀ + ∑ Y ∈ (l.takeWhile fun Y => decide (Y ≠ Z)).toFinset, f Y, f Z) := by
  induction l generalizing K₀ with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, exactSteps, ih hl.2, List.map_cons, List.takeWhile_cons_of_neg (by simp)]
    simp only [List.toFinset_nil, sum_empty, add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun Z hZ => ?_
    have h₁ : a ≠ Z := fun h => hl.1 (h ▸ hZ)
    rw [List.takeWhile_cons_of_pos (by simpa using h₁), List.toFinset_cons, sum_insert, add_assoc]
    rw [List.mem_toFinset]
    exact fun h => hl.1 ((List.takeWhile_sublist _).subset h)

/-- A part of the Hamiltonian that commutes with the rest and with the slope does not change the
generator. -/
theorem stepGen_add_eq {n : Type*} [Fintype n] [DecidableEq n] (ν : ℝ → ℂ)
    {K R P : Matrix n n ℂ} (h : Commute R K) (hP : Commute R P) :
    stepGen ν (K + R) P = stepGen ν K P := by
  funext w
  have e : ∀ t, evo (K + R + (w : ℂ) • P) t P = evo (K + (w : ℂ) • P) t P := fun t => by
    rw [add_right_comm]
    exact evo_add_eq_left t (h.add_right (hP.smul_right _)) hP
  simp only [stepGen, flowGen, timeInt, e]

theorem gibbsRoot_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) : (gibbsRoot K)ᴴ = gibbsRoot K := by
  rw [gibbsRoot, ← Matrix.exp_conjTranspose, conjTranspose_smul, hK.eq]
  simp

theorem gibbsRoot_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) : gibbsRoot K * gibbsRoot K = NormedSpace.exp (-K) := by
  rw [gibbsRoot, ← EvoAux.exp_smul_add, show (-(1 / 2) + -(1 / 2) : ℂ) = -1 by norm_num, neg_one_smul]

/-! ### Blocks of steps -/

section Blocks
variable {L q : ℕ} [NeZero L] {ι κ : Type*} [DecidableEq κ] {l : List ι} {g : ι → Gate (Site L) q}
  {β : ι → κ}
  {W : κ → Finset (Site L)} {f : κ → ℕ} {N D : ℕ}

omit [DecidableEq κ] in
/-- **Cones of blocks.** The positions of a list are grouped into blocks, and all gates of a block lie in
one set of diameter at most `D`. If two sets meet, then the two positions belong to one block or the
later block is higher. If all heights are below `N`, cones have radius at most `N D`. -/
theorem cone_subset (hf : ∀ b, f b < N) (hD : ∀ b, DiamLE (W b) D)
    (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i))
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ f (β i) < f (β j))
    (Z : Finset (Site L)) : cone (l.map g) Z ⊆ thicken Z (N * D) := by
  have key : ∀ (l : List ι) (C : Finset (Site L)), (∀ i ∈ l, (g i).supp ⊆ W (β i)) →
      l.Pairwise (fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ f (β i) < f (β j)) →
      (∀ x ∈ C, x ∈ Z ∨ ∃ b, x ∈ W b ∧ W b ⊆ thicken Z ((f b + 1) * D) ∧
        ∀ j ∈ l, ¬ Disjoint (W b) (W (β j)) → b = β j ∨ f b < f (β j)) →
      ∀ x ∈ cone (l.map g) C, x ∈ Z ∨ ∃ b, x ∈ W b ∧ W b ⊆ thicken Z ((f b + 1) * D) := by
    intro l
    induction l with
    | nil =>
      intro C _ _ hC x hx
      exact (hC x hx).imp_right fun ⟨b, h₁, h₂, _⟩ => ⟨b, h₁, h₂⟩
    | cons i l ih =>
      intro C hW h hC x hx
      rw [List.pairwise_cons] at h
      have hWl := fun j hj => hW j (List.mem_cons_of_mem i hj)
      rw [List.map_cons] at hx
      by_cases hd : Disjoint (g i).supp C
      · rw [cone_cons_of_disjoint hd] at hx
        refine ih C hWl h.2 (fun y hy => (hC y hy).imp_right ?_) x hx
        rintro ⟨b, h₁, h₂, h₃⟩
        exact ⟨b, h₁, h₂, fun j hj => h₃ j (List.mem_cons_of_mem i hj)⟩
      · rw [cone_cons_of_not_disjoint hd] at hx
        refine ih _ hWl h.2 (fun y hy => ?_) x hx
        rcases mem_union.mp hy with hy | hy
        · refine (hC y hy).imp_right ?_
          rintro ⟨b, h₁, h₂, h₃⟩
          exact ⟨b, h₁, h₂, fun j hj => h₃ j (List.mem_cons_of_mem i hj)⟩
        · right
          refine ⟨β i, hW i List.mem_cons_self hy, ?_, fun j hj => h.1 j hj⟩
          obtain ⟨z, hz, hzC⟩ := not_disjoint_iff.mp hd
          have hz' := hW i List.mem_cons_self hz
          rcases hC z hzC with h₁ | ⟨b, h₁, h₂, h₃⟩
          · refine ((hD (β i)).subset_thicken (not_disjoint_iff.mpr ⟨z, hz', h₁⟩)).trans
              (thicken_mono Subset.rfl ?_)
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          · have h₄ : ¬ Disjoint (W b) (W (β i)) := not_disjoint_iff.mpr ⟨z, h₁, hz'⟩
            rcases h₃ i List.mem_cons_self h₄ with h₅ | h₅
            · rw [← h₅]; exact h₂
            · refine ((hD (β i)).subset_thicken (Z := thicken Z ((f b + 1) * D))
                (not_disjoint_iff.mpr ⟨z, hz', h₂ h₁⟩)).trans
                ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl ?_))
              calc (f b + 1) * D + D = (f b + 1 + 1) * D := by ring
                _ ≤ (f (β i) + 1) * D := Nat.mul_le_mul_right _ (by omega)
  intro x hx
  rcases key l Z hW h (fun y hy => Or.inl hy) x hx with h₁ | ⟨b, h₁, h₂⟩
  · exact subset_thicken _ _ h₁
  · exact thicken_mono Subset.rfl (Nat.mul_le_mul_right _ (hf b)) (h₂ h₁)

/-- The product of the gates of one block, in their order, as one gate on the set of the block. -/
def blockGate (l : List ι) (g : ι → Gate (Site L) q) (β : ι → κ)
    (W : κ → Finset (Site L)) (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i)) (b : κ) : Gate (Site L) q :=
  Gate.group (W b) ((l.filter fun i => decide (β i = b)).map g) fun g' hg' => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hi
    rw [← of_decide_eq_true h₂]
    exact hW i h₁

/-- The blocks of height `a`, without repetitions. -/
def blocksAt (l : List ι) (β : ι → κ) (f : κ → ℕ) (a : ℕ) : List κ :=
  (l.map β).dedup.filter fun b => decide (f b = a)

/-- The gates of the blocks, sorted into `N` layers by the heights of the blocks. -/
def blockLayers (l : List ι) (g : ι → Gate (Site L) q) (β : ι → κ)
    (W : κ → Finset (Site L)) (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i)) (f : κ → ℕ) (N : ℕ) :
    List (List (Gate (Site L) q)) :=
  (List.range N).map fun a => (blocksAt l β f a).map (blockGate l g β W hW)

theorem mem_blocksAt {a : ℕ} {b : κ} :
    b ∈ blocksAt l β f a ↔ (∃ i ∈ l, β i = b) ∧ f b = a := by
  rw [blocksAt, List.mem_filter, List.mem_dedup, List.mem_map, decide_eq_true_eq]

/-- Every gate of the layers belongs to one block. -/
theorem mem_blockLayers {hW : ∀ i ∈ l, (g i).supp ⊆ W (β i)}
    {g' : Gate (Site L) q} (h : g' ∈ (blockLayers l g β W hW f N).flatten) :
    ∃ b, (∃ i ∈ l, β i = b) ∧ f b < N ∧ g' = blockGate l g β W hW b := by
  obtain ⟨m, hm, h⟩ := List.mem_flatten.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  obtain ⟨h₁, h₂⟩ := mem_blocksAt.mp hb
  exact ⟨b, h₁, h₂ ▸ List.mem_range.mp ha, rfl⟩

/-- **Layers of blocks.** The blocks of one height have disjoint sets. -/
theorem layered_blockLayers (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i))
    (hD : ∀ b, DiamLE (W b) D)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ f (β i) < f (β j)) :
    Layered N D (blockLayers l g β W hW f N) := by
  refine ⟨by simp [blockLayers], fun m hm => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
  refine ⟨?_, fun g' hg' => ?_⟩
  · refine List.pairwise_map.mpr ?_
    have h₁ : (blocksAt l β f a).Nodup := (List.nodup_dedup _).filter _
    refine List.Pairwise.imp_of_mem (fun {b b'} hb hb' hne => ?_) h₁
    obtain ⟨⟨i, hi, rfl⟩, h₂⟩ := mem_blocksAt.mp hb
    obtain ⟨⟨j, hj, rfl⟩, h₃⟩ := mem_blocksAt.mp hb'
    change Disjoint (W (β i)) (W (β j))
    by_contra hd
    -- one of the two positions comes first
    let r (i j : ι) : Prop :=
      ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ f (β i) < f (β j)
    have h₄ := List.Pairwise.forall (R := fun i j => r i j ∨ r j i) (fun i j h => h.symm)
      (h.imp fun h => Or.inl h)
    have hij : i ≠ j := fun e => hne (congrArg β e)
    rcases h₄ hi hj hij with h₅ | h₅
    · rcases h₅ hd with h₆ | h₆
      · exact hne h₆
      · omega
    · rcases h₅ (fun h => hd h.symm) with h₆ | h₆
      · exact hne h₆.symm
      · omega
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg'
    exact hD b

/-- **The product of the blocks**, taken in the order of their heights, is the original product. -/
theorem gprod_blockLayers (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i))
    (hf : ∀ b, f b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ f (β i) < f (β j)) :
    gprod (blockLayers l g β W hW f N).flatten = gprod (l.map g) := by
  have h₁ : gprod ((levelLayers (fun i => f (β i)) N l).flatten.map g) = gprod (l.map g) := by
    refine gprod_levelLayers (fun i _ => hf _) (h.imp_of_mem fun {i j} hi hj hij hlt => ?_)
    refine Gate.commute (disjoint_of_subset_left (hW i hi) (disjoint_of_subset_right (hW j hj) ?_))
    by_contra hd
    rcases hij hd with h₂ | h₂
    · rw [h₂] at hlt; exact lt_irrefl _ hlt
    · omega
  rw [← h₁, List.map_flatten, gprod_flatten, gprod_flatten, blockLayers, levelLayers, List.map_map,
    List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp]
  rw [gprod_eq_flatMap_blocks β (blocksAt l β f a) ((List.nodup_dedup _).filter _) g]
  · unfold blockGate
    rw [gprod_map_group]
    refine congrArg gprod (List.flatMap_congr fun b hb => ?_)
    have h₂ := (mem_blocksAt.mp hb).2
    rw [List.filter_filter]
    refine congrArg _ (List.filter_congr fun i _ => ?_)
    by_cases h₃ : β i = b
    · simp [h₃, h₂]
    · simp [h₃]
  · intro i hi
    obtain ⟨h₂, h₃⟩ := List.mem_filter.mp hi
    exact mem_blocksAt.mpr ⟨⟨i, h₂, rfl⟩, of_decide_eq_true h₃⟩
  · refine (h.sublist List.filter_sublist).imp_of_mem fun {i j} hi hj hij hne => ?_
    obtain ⟨h₂, h₃⟩ := List.mem_filter.mp hi
    obtain ⟨h₄, h₅⟩ := List.mem_filter.mp hj
    have h₃ := of_decide_eq_true h₃
    have h₅ := of_decide_eq_true h₅
    refine Gate.commute (disjoint_of_subset_left (hW i h₂) (disjoint_of_subset_right (hW j h₄) ?_))
    by_contra hd
    rcases hij hd with h₆ | h₆
    · exact hne h₆
    · omega

end Blocks

end Restoration

open Restoration

/-! ### The lengths of Eq. (86) -/

/-- The lengths of Eq. (86) on the torus of side `L`, for interactions of range `r₀`: the cell size
`s`, the ratio `M` of successive lengths and the top level `p`, which is the largest integer with
`M ^ p * s ≤ L`. If `L < M s` there is one cell and `p = 0`. -/
structure Scales (L r₀ : ℕ) where
  M : ℕ
  s : ℕ
  p : ℕ
  hM : 10000 ≤ M
  hs : 1000 * (r₀ + 1) ≤ s
  le_L : M ^ p * s ≤ L
  lt_L : L < M ^ (p + 1) * s

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀)

/-- The number of arcs per axis at level `j`. -/
def num (j : ℕ) : ℕ := G.M ^ (G.p - j)

/-- The length `r_j = M^j s`. -/
def len (j : ℕ) : ℕ := G.M ^ j * G.s

/-- The side `l_j` of a tile at level `j`, up to rounding. -/
def side (j : ℕ) : ℕ := L / G.num j

/-- The index of the level-`j` tile that contains `x`. -/
def idx (j : ℕ) (x : Site L) : ℕ × ℕ := tileIdx (G.num j) x

theorem M_pos : 0 < G.M := lt_of_lt_of_le (by norm_num) G.hM

theorem s_pos : 0 < G.s := lt_of_lt_of_le (by omega) G.hs

theorem num_pos (j : ℕ) : 1 ≤ G.num j := Nat.one_le_pow _ _ G.M_pos

theorem num_le (j : ℕ) : G.num j ≤ L := by
  refine (Nat.pow_le_pow_right G.M_pos (Nat.sub_le _ _)).trans (le_trans ?_ G.le_L)
  exact Nat.le_mul_of_pos_right _ G.s_pos

theorem num_succ {j : ℕ} (hj : j + 1 ≤ G.p) : G.num j = G.num (j + 1) * G.M := by
  rw [num, num, ← pow_succ]
  congr 1
  omega

theorem num_top : G.num G.p = 1 := by simp [num]

theorem num_of_le {j : ℕ} (hj : G.p ≤ j) : G.num j = 1 := by simp [num, Nat.sub_eq_zero_of_le hj]

theorem le_num {j : ℕ} (hj : j + 1 ≤ G.p) : G.M ≤ G.num j := by
  rw [G.num_succ hj]; exact Nat.le_mul_of_pos_left _ (G.num_pos _)

theorem len_pos (j : ℕ) : 0 < G.len j := Nat.mul_pos (Nat.pow_pos G.M_pos) G.s_pos

theorem len_zero : G.len 0 = G.s := by simp [len]

theorem len_succ (j : ℕ) : G.len (j + 1) = G.M * G.len j := by rw [len, len, pow_succ]; ring

theorem s_le_len (j : ℕ) : G.s ≤ G.len j := Nat.le_mul_of_pos_left _ (Nat.pow_pos G.M_pos)

theorem len_mono {i j : ℕ} (h : i ≤ j) : G.len i ≤ G.len j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.M_pos h)

theorem len_le_side {j : ℕ} (hj : j ≤ G.p) : G.len j ≤ G.side j := by
  rw [side, Nat.le_div_iff_mul_le (G.num_pos j)]
  refine le_trans (le_of_eq ?_) G.le_L
  rw [len, num, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hj]

theorem side_lt {j : ℕ} (hj : j ≤ G.p) : G.side j < G.M * G.len j := by
  rw [side, Nat.div_lt_iff_lt_mul (G.num_pos j)]
  refine G.lt_L.trans_le (le_of_eq ?_)
  have : G.M ^ (G.p + 1) = G.M * (G.M ^ j * G.M ^ (G.p - j)) := by
    rw [← pow_add, Nat.add_sub_cancel' hj, pow_succ']
  rw [this, len, num]; ring

theorem mul_side_le {j : ℕ} (hj : j + 1 ≤ G.p) : G.M * G.side j ≤ G.side (j + 1) := by
  rw [side, side, Nat.le_div_iff_mul_le (G.num_pos _), G.num_succ hj]
  calc G.M * (L / (G.num (j + 1) * G.M)) * G.num (j + 1)
      = L / (G.num (j + 1) * G.M) * (G.num (j + 1) * G.M) := by ring
    _ ≤ L := Nat.div_mul_le_self _ _

theorem side_mono {i j : ℕ} (h : i ≤ j) : G.side i ≤ G.side j := by
  refine Nat.div_le_div_left ?_ (G.num_pos j)
  exact Nat.pow_le_pow_right G.M_pos (by omega)

theorem s_le_side (j : ℕ) : G.s ≤ G.side j := by
  have h := G.len_le_side (Nat.zero_le G.p)
  rw [G.len_zero] at h
  exact h.trans (G.side_mono (Nat.zero_le j))

theorem side_pos (j : ℕ) : 0 < G.side j := G.s_pos.trans_le (G.s_le_side j)

theorem side_top : G.side G.p = L := by rw [side, num_top, Nat.div_one]

/-! #### Nesting -/

theorem arc_of_succ {j : ℕ} (hj : j + 1 ≤ G.p) (u : ZMod L) :
    arcIdx (G.num (j + 1)) u = arcIdx (G.num j) u / G.M := by
  rw [G.num_succ hj, arcIdx_mul_div G.M_pos]

variable [NeZero L]

theorem arc_of_top_le {j : ℕ} (hj : G.p ≤ j) (u : ZMod L) : arcIdx (G.num j) u = 0 := by
  have h := arcIdx_lt (G.num_pos j) u
  rw [G.num_of_le hj] at h ⊢
  omega

/-- The partitions are nested, for one coordinate. -/
theorem arc_eq_of_le {i j : ℕ} (hij : i ≤ j) {u v : ZMod L}
    (h : arcIdx (G.num i) u = arcIdx (G.num i) v) : arcIdx (G.num j) u = arcIdx (G.num j) v := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hij ih =>
    by_cases hj : j + 1 ≤ G.p
    · rw [G.arc_of_succ hj, G.arc_of_succ hj, ih]
    · rw [G.arc_of_top_le (by omega), G.arc_of_top_le (by omega)]

/-- The partitions are nested. -/
theorem idx_eq_of_le {i j : ℕ} (hij : i ≤ j) {x y : Site L} (h : G.idx i x = G.idx i y) :
    G.idx j x = G.idx j y :=
  Prod.ext (G.arc_eq_of_le hij (Prod.ext_iff.mp h).1) (G.arc_eq_of_le hij (Prod.ext_iff.mp h).2)

theorem idx_of_top_le {j : ℕ} (hj : G.p ≤ j) (x : Site L) : G.idx j x = (0, 0) :=
  Prod.ext (G.arc_of_top_le hj _) (G.arc_of_top_le hj _)


/-! ### Levels, anchors and the order of restoration -/

/-- All sites of `Z` lie in one tile of level `j`. -/
def Inside (j : ℕ) (Z : Finset (Site L)) : Prop := ∀ x ∈ Z, ∀ y ∈ Z, G.idx j x = G.idx j y

instance (j : ℕ) (Z : Finset (Site L)) : Decidable (G.Inside j Z) := by
  unfold Inside; infer_instance

theorem Inside.mono {i j : ℕ} {Z : Finset (Site L)} (h : G.Inside i Z) (hij : i ≤ j) :
    G.Inside j Z := fun x hx y hy => G.idx_eq_of_le hij (h x hx y hy)

theorem inside_top (Z : Finset (Site L)) : G.Inside G.p Z := fun x _ y _ => by
  rw [G.idx_of_top_le le_rfl, G.idx_of_top_le le_rfl]

theorem exists_inside (Z : Finset (Site L)) : ∃ j, G.Inside j Z := ⟨_, G.inside_top Z⟩

/-- The stage of a term: the least level at which its support lies in one tile. -/
def lev (Z : Finset (Site L)) : ℕ := Nat.find (G.exists_inside Z)

theorem inside_lev (Z : Finset (Site L)) : G.Inside (G.lev Z) Z := Nat.find_spec (G.exists_inside Z)

theorem lev_le_iff {j : ℕ} {Z : Finset (Site L)} : G.lev Z ≤ j ↔ G.Inside j Z :=
  ⟨fun h => (G.inside_lev Z).mono G h, fun h => Nat.find_min' (G.exists_inside Z) h⟩

theorem lev_le_top (Z : Finset (Site L)) : G.lev Z ≤ G.p := G.lev_le_iff.mpr (G.inside_top Z)

theorem lev_empty : G.lev ∅ = 0 :=
  Nat.le_zero.mp (G.lev_le_iff.mpr fun x hx => absurd hx (notMem_empty x))

theorem nonempty_of_lev_pos {Z : Finset (Site L)} (h : 0 < G.lev Z) : Z.Nonempty := by
  rcases Z.eq_empty_or_nonempty with rfl | h'
  · rw [G.lev_empty] at h; exact absurd h (lt_irrefl 0)
  · exact h'

omit [NeZero L] in
/-- A fixed site of every nonempty support. -/
def anchor (Z : Finset (Site L)) : Site L := if h : Z.Nonempty then h.choose else 0

omit [NeZero L] in
theorem anchor_mem {Z : Finset (Site L)} (h : Z.Nonempty) : anchor Z ∈ Z := by
  rw [anchor, dif_pos h]; exact h.choose_spec

/-- All sites of a term lie in the tile of its anchor at the level of the term. -/
theorem idx_eq_anchor {j : ℕ} {Z : Finset (Site L)} (hj : G.lev Z ≤ j) {x : Site L} (hx : x ∈ Z) :
    G.idx j x = G.idx j (anchor Z) :=
  G.lev_le_iff.mp hj x hx _ (anchor_mem ⟨x, hx⟩)

/-- A term crosses a boundary of the previous level. -/
theorem exists_idx_ne {j : ℕ} {Z : Finset (Site L)} (hj : j < G.lev Z) :
    ∃ x ∈ Z, G.idx j x ≠ G.idx j (anchor Z) := by
  by_contra h
  push Not at h
  refine absurd (G.lev_le_iff.mpr fun x hx y hy => ?_) (not_le.mpr hj)
  rw [h x hx, h y hy]

/-- Sixteen colors for the tiles of level `j`, as a number. -/
def tint (j : ℕ) (x : Site L) : ℕ :=
  4 * arcColor 1 (G.num j) (arcIdx (G.num j) x.1) + arcColor 1 (G.num j) (arcIdx (G.num j) x.2)

omit [NeZero L] in
theorem tint_lt (j : ℕ) (x : Site L) : G.tint j x < 16 := by
  have h₁ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) x.1)
  have h₂ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) x.2)
  rw [tint]
  omega

omit [NeZero L] in
theorem tint_congr {j : ℕ} {x y : Site L} (h : G.idx j x = G.idx j y) : G.tint j x = G.tint j y := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  have h₁ : arcIdx (G.num j) x.1 = arcIdx (G.num j) y.1 := h₁
  have h₂ : arcIdx (G.num j) x.2 = arcIdx (G.num j) y.2 := h₂
  rw [tint, tint, h₁, h₂]

/-- Different tiles of one color are farther apart than the side of a tile. -/
theorem side_lt_dist {j : ℕ} {x y : Site L} (hne : G.idx j x ≠ G.idx j y)
    (h : G.tint j x = G.tint j y) : G.side j < Site.dist x y := by
  have h₁ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) x.1)
  have h₂ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) x.2)
  have h₃ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) y.1)
  have h₄ := arcColor_lt 1 (G.num j) (arcIdx (G.num j) y.2)
  rw [tint, tint] at h
  have h₅ : arcColor 1 (G.num j) (arcIdx (G.num j) x.1) =
      arcColor 1 (G.num j) (arcIdx (G.num j) y.1) := by omega
  have h₆ : arcColor 1 (G.num j) (arcIdx (G.num j) x.2) =
      arcColor 1 (G.num j) (arcIdx (G.num j) y.2) := by omega
  have := lt_dist_of_tileColor (j := 1) (G.num_pos j) hne (Prod.ext (Fin.ext h₅) (Fin.ext h₆))
  rwa [one_mul] at this

/-- The digits of the restoration order down to level `i`, for a term of stage `σ` with anchor `x`. The
leading digit is the stage, and the colors of the tiles follow, starting with the largest tiles. -/
def pre (i σ : ℕ) (x : Site L) : ℕ :=
  ∑ a ∈ range (G.p + 1 - i), G.tint (i + a) x * 16 ^ a + σ * 16 ^ (G.p + 1 - i)

/-- The position of a term in the order of restoration. -/
def code (Z : Finset (Site L)) : ℕ := G.pre 0 (G.lev Z) (anchor Z)

theorem code_eq (Z : Finset (Site L)) : G.code Z =
    G.lev Z * 16 ^ (G.p + 1) + ∑ i ∈ range (G.p + 1), G.tint i (anchor Z) * 16 ^ i := by
  simp only [code, pre, zero_add, Nat.sub_zero]
  rw [add_comm]

omit [NeZero L] in
theorem pre_eq {i : ℕ} (hi : i ≤ G.p) (σ : ℕ) (x : Site L) :
    G.pre i σ x = G.tint i x + 16 * G.pre (i + 1) σ x := by
  have e : G.p + 1 - i = (G.p + 1 - (i + 1)) + 1 := by omega
  rw [pre, pre, e, sum_range_succ', pow_succ]
  simp only [pow_zero, mul_one, add_zero, mul_add, mul_sum]
  have : ∀ a, G.tint (i + (a + 1)) x * 16 ^ (a + 1) = 16 * (G.tint (i + 1 + a) x * 16 ^ a) := fun a => by
    rw [show i + (a + 1) = i + 1 + a by ring, pow_succ]; ring
  simp only [this]
  ring

omit [NeZero L] in
theorem pre_div {i : ℕ} (hi : i ≤ G.p) (σ : ℕ) (x : Site L) : G.pre i σ x / 16 = G.pre (i + 1) σ x := by
  have := G.tint_lt i x
  rw [G.pre_eq hi]
  omega

omit [NeZero L] in
theorem pre_mod {i : ℕ} (hi : i ≤ G.p) (σ : ℕ) (x : Site L) : G.pre i σ x % 16 = G.tint i x := by
  have := G.tint_lt i x
  rw [G.pre_eq hi]
  omega

omit [NeZero L] in
theorem pre_top (σ : ℕ) (x : Site L) : G.pre (G.p + 1) σ x = σ := by simp [pre]

omit [NeZero L] in
/-- Shorter prefixes are monotone in longer ones. -/
theorem pre_mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ G.p + 1) {σ σ' : ℕ} {x x' : Site L}
    (h : G.pre i σ x ≤ G.pre i σ' x') : G.pre k σ x ≤ G.pre k σ' x' := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k hik ih =>
    rw [← G.pre_div (by omega), ← G.pre_div (by omega)]
    exact Nat.div_le_div_right (ih (by omega))

/-- The prefix down to level `i` depends only on the stage and on the tile of level `i`. -/
theorem pre_congr {i σ : ℕ} {x y : Site L} (h : G.idx i x = G.idx i y) : G.pre i σ x = G.pre i σ y := by
  rw [pre, pre]
  congr 1
  exact sum_congr rfl fun a _ => by rw [G.tint_congr (G.idx_eq_of_le (Nat.le_add_right i a) h)]

omit [NeZero L] in
/-- The prefix determines the stage and the color. -/
theorem eq_of_pre_eq {i σ σ' : ℕ} (hi : i ≤ G.p) {x x' : Site L} (h : G.pre i σ x = G.pre i σ' x') :
    σ = σ' ∧ G.tint i x = G.tint i x' := by
  constructor
  · have h₁ := G.pre_mono (hi.trans (Nat.le_succ _)) le_rfl h.le
    have h₂ := G.pre_mono (hi.trans (Nat.le_succ _)) le_rfl h.ge
    rw [G.pre_top, G.pre_top] at h₁ h₂
    exact le_antisymm h₁ h₂
  · rw [← G.pre_mod hi σ x, h, G.pre_mod hi]

/-- The supports of diameter at most `r₀` that do not fit in a cell. -/
def crossing : Finset (Finset (Site L)) := {Z | 0 < G.lev Z ∧ ∀ x ∈ Z, ∀ y ∈ Z, Site.dist x y ≤ r₀}

/-- The common order of restoration, Section 7.1. It does not depend on the Hamiltonian. -/
def order : List (Finset (Site L)) :=
  G.crossing.toList.mergeSort fun Y Z => decide (G.code Y ≤ G.code Z)

theorem mem_crossing {Z : Finset (Site L)} : Z ∈ G.crossing ↔ 0 < G.lev Z ∧ DiamLE Z r₀ :=
  mem_filter_univ Z

theorem mem_order {Z : Finset (Site L)} : Z ∈ G.order ↔ 0 < G.lev Z ∧ DiamLE Z r₀ := by
  rw [order, (List.mergeSort_perm _ _).mem_iff, mem_toList, mem_crossing]

theorem nodup_order : G.order.Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr G.crossing.nodup_toList

theorem order_toFinset : G.order.toFinset = G.crossing := by
  ext Z; rw [List.mem_toFinset, mem_order, mem_crossing]

theorem sorted_order : G.order.Pairwise fun Y Z => G.code Y ≤ G.code Z := by
  have h := List.pairwise_mergeSort (le := fun Y Z => decide (G.code Y ≤ G.code Z))
    (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; exact h₁.trans h₂)
    (fun a b => by simpa using le_total (G.code a) (G.code b)) G.crossing.toList
  exact h.imp fun h => by simpa using h

/-- Later terms have later stages. -/
theorem lev_le_of_code_le {Y Z : Finset (Site L)} (h : G.code Y ≤ G.code Z) : G.lev Y ≤ G.lev Z := by
  have := G.pre_mono (Nat.zero_le (G.p + 1)) le_rfl h
  rwa [G.pre_top, G.pre_top] at this


/-! ### The chain lemma -/

/-- The coordinate `u` is within `r₀` of a boundary of level `σ` that is not a boundary of level
`σ + 1`. -/
def Cross (σ : ℕ) (u : ZMod L) : Prop := ∃ v, cyc (u - v) ≤ r₀ ∧
  arcIdx (G.num (σ + 1)) u = arcIdx (G.num (σ + 1)) v ∧ arcIdx (G.num σ) u ≠ arcIdx (G.num σ) v

/-- Boundaries that disappear at different levels are at least one tile apart. -/
theorem side_lt_of_cross {σ σ' : ℕ} (h : σ < σ') (hσ : σ + 1 ≤ G.p) {u u' : ZMod L}
    (hu : G.Cross σ u) (hu' : G.Cross σ' u') : G.side σ < cyc (u - u') + 2 * r₀ := by
  by_contra hle
  obtain ⟨v, h₁, h₂, h₃⟩ := hu
  obtain ⟨v', h₁', h₂', h₃'⟩ := hu'
  have h₄ : arcIdx (G.num (σ + 1)) u' ≠ arcIdx (G.num (σ + 1)) v' := fun h₅ => h₃' (G.arc_eq_of_le h h₅)
  have h₅ : arcIdx (G.num σ) u' ≠ arcIdx (G.num σ) v' := fun h₆ =>
    h₄ (G.arc_eq_of_le (Nat.le_succ σ) h₆)
  have key : ∀ a b : ZMod L, cyc (a - b) ≤ G.side σ →
      arcDist (G.num σ) (arcIdx (G.num σ) a) (arcIdx (G.num σ) b) ≤ 1 := fun a b hab =>
    arcDist_le_of_cyc_le (G.num_pos σ) (by rw [one_mul]; exact hab)
  have t₁ := cyc_sub_le u' u v
  have t₂ := cyc_sub_le u u' v'
  have t₃ := cyc_sub_le v u v'
  have t₄ := cyc_sub_comm u u'
  have t₅ := cyc_sub_comm v u
  have t₆ := cyc_sub_le v u u'
  have hN : 4 ≤ G.num σ := le_trans (by norm_num) (G.hM.trans (G.le_num hσ))
  have hlt := fun a => arcIdx_lt (L := L) (G.num_pos σ) a
  rcases clique hN (hlt u) (hlt v) (hlt u') (hlt v') h₃ h₅ (key _ _ (by omega))
    (key _ _ (by omega)) (key _ _ (by omega)) (key _ _ (by omega)) (key _ _ (by omega)) with
    ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · refine h₄ ?_
    rw [← G.arc_eq_of_le (Nat.le_succ σ) e₁, ← G.arc_eq_of_le (Nat.le_succ σ) e₂]
    exact h₂
  · refine h₄ ?_
    rw [← G.arc_eq_of_le (Nat.le_succ σ) e₁, ← G.arc_eq_of_le (Nat.le_succ σ) e₂]
    exact h₂.symm

/-- The site `x` can be the anchor of a term of stage `σ`: it is within `r₀` of a site in the same tile
of level `σ` and in another tile of level `σ - 1`. -/
def Crosses (σ : ℕ) (x : Site L) : Prop :=
  ∃ z, Site.dist x z ≤ r₀ ∧ G.idx σ x = G.idx σ z ∧ G.idx (σ - 1) x ≠ G.idx (σ - 1) z

theorem crosses_anchor {Z : Finset (Site L)} (hZ : Z ∈ G.crossing) : G.Crosses (G.lev Z) (anchor Z) := by
  obtain ⟨h₁, h₂⟩ := G.mem_crossing.mp hZ
  obtain ⟨z, hz, h₃⟩ := G.exists_idx_ne (j := G.lev Z - 1) (Z := Z) (by omega)
  exact ⟨z, h₂ _ (anchor_mem ⟨z, hz⟩) z hz, (G.idx_eq_anchor le_rfl hz).symm, h₃.symm⟩

omit [NeZero L] in
theorem Crosses.cross {σ : ℕ} {x : Site L} (h : G.Crosses (σ + 1) x) : G.Cross σ x.1 ∨ G.Cross σ x.2 := by
  obtain ⟨z, h₁, h₂, h₃⟩ := h
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp h₂
  rw [Nat.add_sub_cancel] at h₃
  by_cases h₄ : arcIdx (G.num σ) x.1 = arcIdx (G.num σ) z.1
  · refine Or.inr ⟨z.2, (Site.cyc_snd_le x z).trans h₁, e₂, fun h₅ => h₃ (Prod.ext h₄ h₅)⟩
  · exact Or.inl ⟨z.1, (Site.cyc_fst_le x z).trans h₁, e₁, h₄⟩

/-- **Counting.** In a region smaller than a tile of level `i + 1` the prefixes down to level `i` take
at most `64` values for each stage in `[lo, i + 1]`, and at most `128` values for all later stages
together. Indeed a prefix is determined by the stage, the tile of level `i + 1` and one color. Later
stages need boundaries that disappear at different levels, and for each direction only one of them can
be near the region. -/
theorem card_pre_le {i lo d : ℕ} (hi : i + 1 ≤ G.p) (hlo : lo ≤ i + 2) {x₀ : Site L}
    (hd : 2 * d + 2 * r₀ < G.side (i + 1)) (A : Finset (ℕ × Site L))
    (hA : ∀ a ∈ A, Site.dist x₀ a.2 ≤ d ∧ lo ≤ a.1 ∧ a.1 ≤ G.p ∧ (i + 2 ≤ a.1 → G.Crosses a.1 a.2)) :
    #(A.image fun a => G.pre i a.1 a.2) ≤ (i + 4 - lo) * 64 := by
  classical
  let S (f : Site L → ZMod L) : Finset ℕ :=
    {σ ∈ A.image Prod.fst | i + 2 ≤ σ ∧ ∃ a ∈ A, a.1 = σ ∧ G.Cross (σ - 1) (f a.2)}
  have hS : ∀ f : Site L → ZMod L, (∀ x y, cyc (f x - f y) ≤ Site.dist x y) → #(S f) ≤ 1 := by
    intro f hf
    refine card_le_one.mpr fun σ hσ σ' hσ' => ?_
    obtain ⟨-, h₁, a, ha, e, h₂⟩ := mem_filter.mp hσ
    obtain ⟨-, h₁', a', ha', e', h₂'⟩ := mem_filter.mp hσ'
    have ht := Site.dist_triangle a.2 x₀ a'.2
    have ht' := Site.dist_triangle a'.2 x₀ a.2
    have hs := Site.dist_comm a.2 x₀
    have hs' := Site.dist_comm a'.2 x₀
    have b := (hA a ha).1
    have b' := (hA a' ha').1
    have c := (hA a ha).2.2.1
    have c' := (hA a' ha').2.2.1
    rcases lt_trichotomy σ σ' with h | h | h
    · have h₃ := G.side_lt_of_cross (σ := σ - 1) (σ' := σ' - 1) (by omega) (by omega) h₂ h₂'
      have h₄ := G.side_mono (i := i + 1) (j := σ - 1) (by omega)
      have h₅ := hf a.2 a'.2
      omega
    · exact h
    · have h₃ := G.side_lt_of_cross (σ := σ' - 1) (σ' := σ - 1) (by omega) (by omega) h₂' h₂
      have h₄ := G.side_mono (i := i + 1) (j := σ' - 1) (by omega)
      have h₅ := hf a'.2 a.2
      omega
  let P : Finset (ℕ × ℕ) := ({y | Site.dist x₀ y ≤ d} : Finset (Site L)).image (G.idx (i + 1))
  have hP : #P ≤ 4 := by
    have h₁ : 2 * d * G.num (i + 1) / L = 0 := Nat.div_eq_of_lt (by
      calc 2 * d * G.num (i + 1) < G.side (i + 1) * G.num (i + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (G.num_pos _)
        _ ≤ L := Nat.div_mul_le_self _ _)
    have h₂ := card_tileIdx_ball_le (G.num_pos (i + 1)) x₀ d
    rw [h₁] at h₂
    exact h₂
  let T : Finset (ℕ × (ℕ × ℕ) × ℕ) := (Ico lo (i + 2) ∪ (S Prod.fst ∪ S Prod.snd)) ×ˢ P ×ˢ range 16
  have hT : #T ≤ (i + 4 - lo) * 64 := by
    have h₁ : #(Ico lo (i + 2) ∪ (S Prod.fst ∪ S Prod.snd)) ≤ i + 4 - lo := by
      refine (card_union_le _ _).trans ?_
      have h₂ := card_union_le (S Prod.fst) (S Prod.snd)
      have h₃ := hS Prod.fst Site.cyc_fst_le
      have h₄ := hS Prod.snd Site.cyc_snd_le
      rw [Nat.card_Ico]
      omega
    rw [card_product, card_product, card_range]
    calc _ ≤ (i + 4 - lo) * (4 * 16) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ hP)
      _ = _ := by ring
  refine (Finset.card_le_card_of_forall_subsingleton
    (fun b c => ∃ a ∈ A, G.pre i a.1 a.2 = b ∧ (a.1, G.idx (i + 1) a.2, G.tint i a.2) = c)
    (fun b hb => ?_) (fun c _ => ?_)).trans hT
  · obtain ⟨a, ha, e⟩ := mem_image.mp hb
    refine ⟨_, ?_, a, ha, e, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hA a ha
    refine mem_product.mpr ⟨?_, mem_product.mpr ⟨mem_image.mpr ⟨a.2, (mem_filter_univ _).mpr h₁, rfl⟩,
      mem_range.mpr (G.tint_lt _ _)⟩⟩
    by_cases h₅ : a.1 < i + 2
    · exact mem_union_left _ (mem_Ico.mpr ⟨h₂, h₅⟩)
    · have h₆ : i + 2 ≤ a.1 := by omega
      have h₇ := h₄ h₆
      rw [show a.1 = a.1 - 1 + 1 by omega] at h₇
      refine mem_union_right _ ?_
      rcases h₇.cross with h₈ | h₈
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ ha, h₆, a, ha, rfl, h₈⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ ha, h₆, a, ha, rfl, h₈⟩)
  · rintro b ⟨-, a, -, e₁, e₂⟩ b' ⟨-, a', -, e₁', e₂'⟩
    rw [← e₂', Prod.ext_iff, Prod.ext_iff] at e₂
    obtain ⟨h₁, h₂, h₃⟩ := e₂
    simp only at h₁ h₂ h₃
    have hip : i ≤ G.p := by omega
    rw [← e₁, ← e₁', G.pre_eq hip a.1 a.2, G.pre_eq hip a'.1 a'.2, h₃, h₁, G.pre_congr h₂]

/-- **The chain lemma.** A chain of stages and anchors with steps of length at most `5 l_i`, along which
the prefix down to level `i` increases strictly, has at most `64 (i + 4 - lo)` members if all its
stages are at least `lo`. This is `192` for stages after `i` and `256` for stages from `i` on. -/
theorem length_chain_le {i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1)
    (c : List (ℕ × Site L)) (hc : ∀ a ∈ c, lo ≤ a.1 ∧ a.1 ≤ G.p ∧ (i + 2 ≤ a.1 → G.Crosses a.1 a.2))
    (h : c.IsChain fun a b => Site.dist a.2 b.2 ≤ 5 * G.side i ∧ G.pre i a.1 a.2 < G.pre i b.1 b.2) :
    c.length ≤ (i + 4 - lo) * 64 := by
  classical
  set N := (i + 4 - lo) * 64 with hN
  have hN₁ : N ≤ 256 := by omega
  have hN₂ : 1 ≤ N := by omega
  have hinc : ∀ c' : List (ℕ × Site L), c'.IsChain (fun a b => Site.dist a.2 b.2 ≤ 5 * G.side i ∧
      G.pre i a.1 a.2 < G.pre i b.1 b.2) →
      (c'.map fun a => G.pre i a.1 a.2).Pairwise (· < ·) := fun c' hc' => by
    rw [← List.isChain_iff_pairwise, List.isChain_map]
    exact hc'.imp fun _ _ h => h.2
  rcases Nat.lt_or_ge i G.p with hip | hip
  · -- the first `N + 1` members lie in a small region
    set c' := c.take (N + 1) with hc'
    have h₁ : c'.IsChain fun a b => Site.dist a.2 b.2 ≤ 5 * G.side i ∧
        G.pre i a.1 a.2 < G.pre i b.1 b.2 := h.take _
    have h₂ : c'.length ≤ N := by
      rcases hce : c' with _ | ⟨a₀, c''⟩
      · exact Nat.zero_le _
      rw [← hce]
      have h₃ : ∀ b ∈ c', Site.dist a₀.2 b.2 ≤ N * (5 * G.side i) := by
        intro b hb
        rw [hce] at hb h₁
        have h₄ := dist_le_of_isChain (f := Prod.snd) (t := 5 * G.side i)
          (h₁.imp fun _ _ h => h.1) b hb
        refine h₄.trans (Nat.mul_le_mul_right _ ?_)
        have h₅ : c'.length ≤ N + 1 := by rw [hc', List.length_take]; exact min_le_left _ _
        rw [hce, List.length_cons] at h₅
        omega
      have hside := G.mul_side_le (j := i) hip
      have hM := Nat.mul_le_mul_right (G.side i) G.hM
      have hr := G.hs.trans (G.s_le_side i)
      have h₄ := G.card_pre_le (i := i) (lo := lo) (d := N * (5 * G.side i)) (x₀ := a₀.2) hip (by omega)
        (by
          have := Nat.mul_le_mul_right (5 * G.side i) hN₁
          omega) c'.toFinset (fun a ha => by
            have ha' := List.mem_toFinset.mp ha
            exact ⟨h₃ a ha', hc a (List.mem_of_mem_take ha')⟩)
      have h₅ : #(c'.toFinset.image fun a => G.pre i a.1 a.2) = c'.length := by
        have h₆ : (c'.map fun a => G.pre i a.1 a.2).Nodup := (hinc c' h₁).imp fun h => h.ne
        rw [← List.length_map (f := fun a : ℕ × Site L => G.pre i a.1 a.2),
          ← List.toFinset_card_of_nodup h₆]
        congr 1
        ext; simp
      rwa [h₅] at h₄
    rw [hc', List.length_take] at h₂
    omega
  · -- at the top level all prefixes agree
    have hip : i = G.p := le_antisymm hi hip
    rcases c with _ | ⟨a, _ | ⟨b, c⟩⟩
    · exact Nat.zero_le _
    · exact hN₂
    · exfalso
      rw [List.isChain_cons_cons] at h
      have ha := hc a (by simp)
      have hb := hc b (by simp)
      have e : a.1 = b.1 := by omega
      have h₁ := h.1.2
      rw [e, G.pre_congr (y := b.2) (by rw [G.idx_of_top_le hip.ge, G.idx_of_top_le hip.ge])] at h₁
      exact lt_irrefl _ h₁

/-! #### Heights -/

/-- The stage of a term and its tile at level `i`. Terms with the same block are grouped. -/
def block (i : ℕ) (Z : Finset (Site L)) : ℕ × (ℕ × ℕ) := (G.lev Z, G.idx i (anchor Z))

/-- The tile with index `k` at level `i`, enlarged by `l_i / 8`. -/
def zone (i : ℕ) (k : ℕ × ℕ) : Finset (Site L) := thicken (tile L (G.num i) k) (G.side i / 8)

theorem mem_zone_self (i : ℕ) (x : Site L) : x ∈ G.zone i (G.idx i x) :=
  subset_thicken _ _ (mem_tile_self _ x)

theorem zone_diamLE (i : ℕ) (k : ℕ × ℕ) : DiamLE (G.zone i k) (3 * G.side i) :=
  ((tile_diamLE (G.num_pos i) k).thicken _).mono (by rw [← side]; omega)

/-- Two zones that meet contain sites of the two tiles at distance at most `l_i / 4`. -/
theorem exists_of_not_disjoint_zone {i : ℕ} {k k' : ℕ × ℕ} (h : ¬ Disjoint (G.zone i k) (G.zone i k')) :
    ∃ y y', G.idx i y = k ∧ G.idx i y' = k' ∧ Site.dist y y' ≤ G.side i := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  obtain ⟨y, hy, h₁⟩ := mem_thicken.mp hx
  obtain ⟨y', hy', h₂⟩ := mem_thicken.mp hx'
  refine ⟨y, y', mem_tile.mp hy, mem_tile.mp hy', ?_⟩
  have h₃ := Site.dist_triangle y x y'
  rw [Site.dist_comm y x] at h₃
  omega

theorem dist_le_of_not_disjoint_zone {i : ℕ} {x x' : Site L}
    (h : ¬ Disjoint (G.zone i (G.idx i x)) (G.zone i (G.idx i x'))) :
    Site.dist x x' ≤ 5 * G.side i := by
  obtain ⟨y, y', h₁, h₂, h₃⟩ := G.exists_of_not_disjoint_zone h
  have h₄ := tile_diamLE (G.num_pos i) (G.idx i x) x (mem_tile_self _ x) y (mem_tile.mpr h₁)
  have h₅ := tile_diamLE (G.num_pos i) (G.idx i x') y' (mem_tile.mpr h₂) x' (mem_tile_self _ x')
  rw [← side] at h₄ h₅
  have h₆ := Site.dist_triangle x y x'
  have h₇ := Site.dist_triangle y y' x'
  omega

/-- Terms with the same prefix down to level `i` whose zones meet belong to one block. -/
theorem block_eq_of_pre_eq {i : ℕ} (hi : i ≤ G.p) {Y Z : Finset (Site L)}
    (h : G.pre i (G.lev Y) (anchor Y) = G.pre i (G.lev Z) (anchor Z))
    (hYZ : ¬ Disjoint (G.zone i (G.idx i (anchor Y))) (G.zone i (G.idx i (anchor Z)))) :
    G.block i Y = G.block i Z := by
  obtain ⟨h₁, h₂⟩ := G.eq_of_pre_eq hi h
  refine Prod.ext h₁ (by_contra fun h₃ => ?_)
  obtain ⟨y, y', h₄, h₅, h₆⟩ := G.exists_of_not_disjoint_zone hYZ
  refine absurd (G.side_lt_dist (j := i) (x := y) (y := y') ?_ ?_) (not_lt.mpr h₆)
  · rw [h₄, h₅]; exact h₃
  · rw [G.tint_congr h₄, G.tint_congr h₅]; exact h₂

/-- **Heights of the blocks.** Restore the terms of stages at least `lo`, where `lo` is `i` or `i + 1`,
and group them by their stage and their tile of level `i`. The blocks have heights below
`64 (i + 4 - lo)`, which is `256` or `192`. If the zones of a term and of a later term meet, the terms
belong to one block, or the later block is higher. -/
theorem exists_height {i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1) :
    ∃ f : ℕ × (ℕ × ℕ) → ℕ, (∀ b, f b < (i + 4 - lo) * 64) ∧
      ∀ Y ∈ G.crossing, ∀ Z ∈ G.crossing, lo ≤ G.lev Y → lo ≤ G.lev Z → G.code Y ≤ G.code Z →
        ¬ Disjoint (G.zone i (G.idx i (anchor Y))) (G.zone i (G.idx i (anchor Z))) →
        G.block i Y = G.block i Z ∨ f (G.block i Y) < f (G.block i Z) := by
  classical
  let A (b : ℕ × (ℕ × ℕ)) : Prop := ∃ Z ∈ G.crossing, lo ≤ G.lev Z ∧ G.block i Z = b
  let R (b b' : ℕ × (ℕ × ℕ)) : Prop := ¬ Disjoint (G.zone i b.2) (G.zone i b'.2) ∧
    ∃ Y Z, G.block i Y = b ∧ G.block i Z = b' ∧
      G.pre i (G.lev Y) (anchor Y) < G.pre i (G.lev Z) (anchor Z)
  obtain ⟨f, h₁, h₂⟩ := Restoration.exists_height A R (N := (i + 4 - lo) * 64) (by omega) (by
    intro c hc hR
    -- replace every block by the anchor of one of its terms
    let t (b : ℕ × (ℕ × ℕ)) : Site L := if hb : A b then anchor hb.choose else 0
    have ht : ∀ b, A b → G.idx i (t b) = b.2 ∧ lo ≤ b.1 ∧ b.1 ≤ G.p ∧ G.Crosses b.1 (t b) := by
      intro b hb
      obtain ⟨h₁, h₂, h₃⟩ := hb.choose_spec
      have e : t b = anchor hb.choose := dif_pos hb
      have h₄ : G.lev hb.choose = b.1 := congrArg Prod.fst h₃
      rw [e, ← h₄]
      exact ⟨congrArg Prod.snd h₃, h₂, G.lev_le_top _, G.crosses_anchor h₁⟩
    have h₃ := G.length_chain_le hi hlo hlo' (c.map fun b => (b.1, t b)) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨-, h₁, h₂, h₃⟩ := ht b (hc b hb)
      exact ⟨h₁, h₂, fun _ => h₃⟩) (by
      rw [List.isChain_map]
      refine List.IsChain.imp_of_mem_imp (fun b b' hb hb' hbb => ?_) hR
      obtain ⟨h₁, Y, Z, rfl, rfl, h₂⟩ := hbb
      have e₁ := (ht _ (hc _ hb)).1
      have e₂ := (ht _ (hc _ hb')).1
      constructor
      · refine G.dist_le_of_not_disjoint_zone ?_
        rw [e₁, e₂]
        exact h₁
      · change G.pre i (G.lev Y) (t (G.block i Y)) < G.pre i (G.lev Z) (t (G.block i Z))
        rwa [G.pre_congr e₁, G.pre_congr e₂])
    rwa [List.length_map] at h₃)
  refine ⟨f, h₁, fun Y hY Z hZ hY' hZ' hYZ hd => ?_⟩
  have h₃ := G.pre_mono (Nat.zero_le i) (hi.trans (Nat.le_succ _)) hYZ
  rcases h₃.lt_or_eq with h₄ | h₄
  · exact Or.inr (h₂ _ _ ⟨Y, hY, hY', rfl⟩ ⟨Z, hZ, hZ', rfl⟩ ⟨hd, Y, Z, rfl, rfl, h₄⟩)
  · exact Or.inl (G.block_eq_of_pre_eq hi h₄ hd)

/-! ### Present terms and restricted Hamiltonians -/

/-- The terms that are inside a cell. They are present from the beginning. The empty support, which
carries a multiple of the identity, is one of them. -/
def internal : Finset (Finset (Site L)) := {Z | G.lev Z = 0}

theorem mem_internal {Z : Finset (Site L)} : Z ∈ G.internal ↔ G.lev Z = 0 := mem_filter_univ Z

/-- The terms restored before `Z`. -/
def before (Z : Finset (Site L)) : Finset (Finset (Site L)) :=
  (G.order.takeWhile fun Y => decide (Y ≠ Z)).toFinset

/-- The terms that are present when `Z` is restored. -/
def present (Z : Finset (Site L)) : Finset (Finset (Site L)) := G.internal ∪ G.before Z

theorem code_le_of_mem_before {Y Z : Finset (Site L)} (hZ : Z ∈ G.order) (hY : Y ∈ G.before Z) :
    Y ∈ G.order ∧ G.code Y ≤ G.code Z := by
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hZ
  rw [before, e, takeWhile_eq (e ▸ G.nodup_order), List.mem_toFinset] at hY
  have h := G.sorted_order
  rw [e, List.pairwise_append] at h
  exact ⟨by rw [e]; exact List.mem_append_left _ hY, h.2.2 Y hY Z List.mem_cons_self⟩

/-- When a term of stage `σ` is restored, only terms of stages up to `σ` are present. -/
theorem lev_le_of_mem_present {Y Z : Finset (Site L)} (hZ : Z ∈ G.order) (hY : Y ∈ G.present Z) :
    G.lev Y ≤ G.lev Z := by
  rcases mem_union.mp hY with h | h
  · rw [G.mem_internal.mp h]; exact Nat.zero_le _
  · exact G.lev_le_of_code_le (G.code_le_of_mem_before hZ h).2

theorem notMem_present {Z : Finset (Site L)} (hZ : Z ∈ G.order) : Z ∉ G.present Z := by
  intro h
  rcases mem_union.mp h with h | h
  · have h₁ := (G.mem_order.mp hZ).1
    rw [G.mem_internal.mp h] at h₁
    exact lt_irrefl _ h₁
  · obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hZ
    have hn := e ▸ G.nodup_order
    rw [before, e, takeWhile_eq hn, List.mem_toFinset] at h
    exact List.disjoint_of_nodup_append hn h List.mem_cons_self

/-- The region of the step that restores `Z` at comparison level `j`. For a stage up to `j` it is the
whole tile of that stage, and for a later stage it is a ball of radius `r_j / 100`. -/
def region (j : ℕ) (Z : Finset (Site L)) : Finset (Site L) :=
  if G.lev Z ≤ j then tile L (G.num (G.lev Z)) (G.idx (G.lev Z) (anchor Z))
  else thicken {anchor Z} (G.len j / 100)

theorem region_of_le {j : ℕ} {Z : Finset (Site L)} (h : G.lev Z ≤ j) :
    G.region j Z = tile L (G.num (G.lev Z)) (G.idx (G.lev Z) (anchor Z)) := if_pos h

theorem region_of_lt {j : ℕ} {Z : Finset (Site L)} (h : j < G.lev Z) :
    G.region j Z = thicken {anchor Z} (G.len j / 100) := if_neg (not_le.mpr h)

omit G in
theorem mem_ball {x y : Site L} {r : ℕ} : y ∈ thicken {x} r ↔ Site.dist y x ≤ r := by
  rw [mem_thicken]; simp

omit [NeZero L] in
theorem r₀_le_len (j : ℕ) : 1000 * (r₀ + 1) ≤ G.len j := G.hs.trans (G.s_le_len j)

/-- The support of a term lies in the region of its step. -/
theorem subset_region (j : ℕ) {Z : Finset (Site L)} (hZ : DiamLE Z r₀) : Z ⊆ G.region j Z := by
  intro x hx
  rcases Nat.lt_or_ge j (G.lev Z) with h | h
  · rw [G.region_of_lt h, mem_ball]
    have h₁ := hZ x hx _ (anchor_mem ⟨x, hx⟩)
    have h₂ := G.r₀_le_len j
    omega
  · rw [G.region_of_le h, mem_tile]
    exact G.idx_eq_anchor le_rfl hx

/-- A present term is contained in the tile of the restored term at its stage, or misses it. -/
theorem disjoint_of_not_subset {Y Z : Finset (Site L)} (hZ : Z ∈ G.order) (hY : Y ∈ G.present Z)
    (h : ¬ Y ⊆ tile L (G.num (G.lev Z)) (G.idx (G.lev Z) (anchor Z))) :
    Disjoint Y (tile L (G.num (G.lev Z)) (G.idx (G.lev Z) (anchor Z))) := by
  obtain ⟨y, hy, h₁⟩ := not_subset.mp h
  refine disjoint_left.mpr fun x hx hx' => h₁ ?_
  rw [mem_tile] at hx' ⊢
  rw [← hx']
  exact G.lev_le_iff.mp (G.lev_le_of_mem_present hZ hY) y hy x hx

/-! ### The steps, and the two products -/

section Steps
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-- The real-time Hamiltonian of the step that restores `Z` at comparison level `j`: the terms that are
present and contained in the region of the step. -/
def ham (j : ℕ) (Z : Finset (Site L)) : Op (Site L) q :=
  ∑ Y ∈ G.present Z with Y ⊆ G.region j Z, H.term Y

/-- The steps of the comparison at level `j`, in the order of restoration. -/
def steps (j : ℕ) : List (Op (Site L) q × Op (Site L) q) :=
  G.order.map fun Z => (G.ham H j Z, H.term Z)

/-- The product of the unitary factors of the comparison at level `j`. -/
def Uamp (j : ℕ) : Op (Site L) q := flowU (G.steps H j)

/-- The product of the right factors of the comparison at level `j`, called `V^[j]` in Eq. (91). -/
def Vamp (j : ℕ) : Op (Site L) q := flowV (G.steps H j)

/-- The inverse of `Vamp`. -/
def Vinv (j : ℕ) : Op (Site L) q := flowVi (G.steps H j)

/-- The Hamiltonian inside the cells. -/
def cellHam : Op (Site L) q := ∑ Z ∈ G.internal, H.term Z

/-- The product of the cell roots, `S(0)`. -/
def cellRoot : Op (Site L) q := gibbsRoot (G.cellHam H)

theorem ham_isHermitian (j : ℕ) (Z : Finset (Site L)) : (G.ham H j Z).IsHermitian :=
  isHermitian_sum H _

theorem supportedOn_ham (j : ℕ) (Z : Finset (Site L)) : SupportedOn (G.region j Z) (G.ham H j Z) :=
  SupportedOn.sum fun Y hY => (H.support Y).mono (mem_filter.mp hY).2

theorem supportedOn_term (j : ℕ) {Z : Finset (Site L)} (hZ : DiamLE Z r₀) :
    SupportedOn (G.region j Z) (H.term Z) := (H.support Z).mono (G.subset_region j hZ)

theorem steps_hermitian (j : ℕ) : HermitianSteps (G.steps H j) := by
  intro s hs
  obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨G.ham_isHermitian H j Z, H.hermitian Z⟩

theorem Uamp_mem_unitary (j : ℕ) : G.Uamp H j ∈ unitary (Op (Site L) q) :=
  flowU_mem_unitary (G.steps_hermitian H j)

theorem Vamp_mul_Vinv (j : ℕ) : G.Vamp H j * G.Vinv H j = 1 := flowV_mul_flowVi (G.steps_hermitian H j)

theorem Vinv_mul_Vamp (j : ℕ) : G.Vinv H j * G.Vamp H j = 1 := flowVi_mul_flowV (G.steps_hermitian H j)

/-! #### The exact steps -/

theorem exactSteps_eq : exactSteps (G.cellHam H) (G.order.map H.term) =
    G.order.map fun Z => (∑ Y ∈ G.present Z, H.term Y, H.term Z) := by
  rw [exactSteps_eq_map _ _ G.nodup_order]
  refine List.map_congr_left fun Z _ => ?_
  rw [present, sum_union, before, cellHam]
  refine disjoint_left.mpr fun Y hY hY' => ?_
  rw [before, List.mem_toFinset] at hY'
  have h₁ := (G.mem_order.mp ((List.takeWhile_sublist _).subset hY')).1
  rw [G.mem_internal.mp hY] at h₁
  exact lt_irrefl _ h₁

/-- All terms are restored at the end. -/
theorem cellHam_add_sum : G.cellHam H + (G.order.map H.term).sum = H.energy := by
  have h₁ : (G.order.map H.term).sum = ∑ Z ∈ G.crossing, H.term Z := by
    rw [← G.order_toFinset, List.sum_toFinset _ G.nodup_order]
  have h₂ : Disjoint G.internal G.crossing := disjoint_left.mpr fun Z h h' => by
    have := (G.mem_crossing.mp h').1
    rw [G.mem_internal.mp h] at this
    exact lt_irrefl _ this
  rw [h₁, cellHam, ← sum_union h₂, Interaction.energy]
  refine sum_subset (subset_univ _) fun Z _ hZ => by_contra fun h => hZ ?_
  rcases Nat.eq_zero_or_pos (G.lev Z) with h₃ | h₃
  · exact mem_union_left _ (G.mem_internal.mpr h₃)
  · exact mem_union_right _ (G.mem_crossing.mpr ⟨h₃, H.range Z h⟩)

/-- At every comparison level from its stage on, the step of a term has the exact propagators. -/
theorem stepGen_exact (ν : ℝ → ℂ) {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.order) (hj : G.lev Z ≤ j) :
    stepGen ν (∑ Y ∈ G.present Z, H.term Y) (H.term Z) = stepGen ν (G.ham H j Z) (H.term Z) := by
  set R := G.region j Z with hR
  have h₁ : SupportedOn Rᶜ (∑ Y ∈ G.present Z with ¬ Y ⊆ R, H.term Y) := SupportedOn.sum fun Y hY => by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hY
    refine (H.support Y).compl_of_disjoint ?_
    rw [hR, G.region_of_le hj] at h₂ ⊢
    exact G.disjoint_of_not_subset hZ h₁ h₂
  rw [← sum_filter_add_sum_filter_not (G.present Z) (fun Y => Y ⊆ R)]
  exact stepGen_add_eq ν (h₁.commute (G.supportedOn_ham H j Z) disjoint_compl_left)
    (h₁.commute (G.supportedOn_term H j (G.mem_order.mp hZ).2) disjoint_compl_left)

theorem Uamp_top : G.Uamp H G.p = flowU (exactSteps (G.cellHam H) (G.order.map H.term)) := by
  rw [exactSteps_eq, Uamp, steps, flowU, flowU, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun Z hZ => ?_)
  simp only [Function.comp, stepU, G.stepGen_exact H _ hZ (G.lev_le_top Z)]

theorem Vamp_top : G.Vamp H G.p = flowV (exactSteps (G.cellHam H) (G.order.map H.term)) := by
  rw [exactSteps_eq, Vamp, steps, flowV, flowV, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun Z hZ => ?_)
  simp only [Function.comp, stepV, G.stepGen_exact H _ hZ (G.lev_le_top Z)]

/-- **Eq. (89) for the whole schedule.** `U e^{-K/2} = S(0) V` at the top level. -/
theorem exact_relation : G.Uamp H G.p * gibbsRoot H.energy = G.cellRoot H * G.Vamp H G.p := by
  rw [Uamp_top, Vamp_top, ← G.cellHam_add_sum H]
  exact exact_product (isHermitian_sum H _) fun P hP => by
    obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hP
    exact H.hermitian Z

theorem cellRoot_isHermitian : (G.cellRoot H)ᴴ = G.cellRoot H :=
  gibbsRoot_isHermitian (isHermitian_sum H _)

/-- **Eq. (91).** `e^{-K} = (V^[p])† S(0)² V^[p]`. -/
theorem exp_neg_energy : NormedSpace.exp (-H.energy) =
    (G.Vamp H G.p)ᴴ * (G.cellRoot H * G.cellRoot H) * G.Vamp H G.p := by
  have hU : (G.Uamp H G.p)ᴴ * G.Uamp H G.p = 1 := (G.Uamp_mem_unitary H G.p).1
  have hE : H.energy.IsHermitian := isHermitian_sum H _
  calc NormedSpace.exp (-H.energy)
      = (gibbsRoot H.energy)ᴴ * ((G.Uamp H G.p)ᴴ * G.Uamp H G.p) * gibbsRoot H.energy := by
        rw [hU, Matrix.mul_one, gibbsRoot_isHermitian hE, gibbsRoot_mul_self]
    _ = (G.Uamp H G.p * gibbsRoot H.energy)ᴴ * (G.Uamp H G.p * gibbsRoot H.energy) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [exact_relation, conjTranspose_mul, cellRoot_isHermitian]; simp only [Matrix.mul_assoc]

end Steps

/-! ### The steps as gates -/

section StepGates
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The generator of the step that restores `Z` at comparison level `j`, for one of the two kernels. -/
def gen (ν : ℝ → ℂ) (j : ℕ) (Z : Finset (Site L)) : ℝ → Op (Site L) q :=
  stepGen ν (G.ham H j Z) (H.term Z)

include hν in
theorem continuous_gen (j : ℕ) (Z : Finset (Site L)) : Continuous (G.gen H ν j Z) :=
  continuous_stepGen hν (G.ham_isHermitian H j Z) (H.hermitian Z)

/-- The support of every term lies in the region of its step. Terms that vanish are no exception. -/
theorem supportedOn_term' (j : ℕ) (Z : Finset (Site L)) : SupportedOn (G.region j Z) (H.term Z) := by
  by_cases h : H.term Z = 0
  · rw [h]; exact supportedOn_zero _
  · exact G.supportedOn_term H j (H.range Z h)

/-- **The support of a step**, for the unitary and for the right factor. -/
def stepGate (j : ℕ) (Z : Finset (Site L)) : Gate (Site L) q where
  supp := G.region j Z
  op := prop (G.gen H ν j Z) 1
  inv := propInv (G.gen H ν j Z) 1
  supp_op := supportedOn_step hν (G.ham_isHermitian H j Z) (H.hermitian Z) (G.supportedOn_ham H j Z)
    (G.supportedOn_term' H j Z) 1
  supp_inv := (supportedOn_step hν (G.ham_isHermitian H j Z) (H.hermitian Z) (G.supportedOn_ham H j Z)
    (G.supportedOn_term' H j Z) 1).of_mul_eq_one (prop_mul_propInv (G.continuous_gen H hν j Z) 1)
  op_inv := prop_mul_propInv (G.continuous_gen H hν j Z) 1
  inv_op := propInv_mul_prop (G.continuous_gen H hν j Z) 1

/-- The product of the steps of the comparison at level `j`, for one of the two kernels. -/
def amp (j : ℕ) : Op (Site L) q := gprod (G.order.map (G.stepGate H hν j))

/-- Its inverse. -/
def ampInv (j : ℕ) : Op (Site L) q := ginv (G.order.map (G.stepGate H hν j))

theorem Uamp_eq (j : ℕ) : G.Uamp H j = G.amp H rapid_A j := by
  rw [Uamp, steps, flowU, amp, gprod, List.map_map, List.map_map]; rfl

theorem Vamp_eq (j : ℕ) : G.Vamp H j = G.amp H rapid_F j := by
  rw [Vamp, steps, flowV, amp, gprod, List.map_map, List.map_map]; rfl

theorem Vinv_eq (j : ℕ) : G.Vinv H j = G.ampInv H rapid_F j := by
  rw [Vinv, steps, flowVi, ampInv, ginv, ← List.map_reverse, ← List.map_reverse, List.map_map,
    List.map_map]; rfl

theorem stepGate_isUnitary (j : ℕ) (Z : Finset (Site L)) : (G.stepGate H rapid_A j Z).IsUnitary :=
  stepU_mem_unitary (G.ham_isHermitian H j Z) (H.hermitian Z)

/-! #### Regions and zones -/

/-- At a stage from `j` on, the region of a step of level `j` lies in the zone of the tile of its
anchor. -/
theorem region_subset_zone {j : ℕ} (hj : j ≤ G.p) {Z : Finset (Site L)} (h : j ≤ G.lev Z) :
    G.region j Z ⊆ G.zone j (G.idx j (anchor Z)) := by
  rcases h.eq_or_lt with h | h
  · rw [G.region_of_le h.ge, ← h]
    exact subset_thicken _ _
  · rw [G.region_of_lt h]
    have := G.len_le_side hj
    exact thicken_mono (singleton_subset_iff.mpr (mem_tile_self _ _)) (by omega)

/-- The two regions of a step that are compared at level `j`, enlarged by `600 l_j`, lie in the zone of
the tile of level `j + 1`. -/
theorem thicken_region_subset {j : ℕ} (hj : j + 1 ≤ G.p) {Z : Finset (Site L)} (h : j < G.lev Z) :
    thicken (G.region j Z ∪ G.region (j + 1) Z) (600 * G.side j) ⊆
      G.zone (j + 1) (G.idx (j + 1) (anchor Z)) := by
  have h₁ := G.len_le_side hj
  have h₂ := G.mul_side_le hj
  have h₃ := Nat.mul_le_mul_right (G.side j) G.hM
  have h₄ := G.len_mono (Nat.le_succ j)
  have h₅ : G.region j Z ∪ G.region (j + 1) Z ⊆
      thicken (tile L (G.num (j + 1)) (G.idx (j + 1) (anchor Z))) (G.len (j + 1) / 100) := by
    refine union_subset ?_ ?_
    · rw [G.region_of_lt h]
      exact thicken_mono (singleton_subset_iff.mpr (mem_tile_self _ _)) (Nat.div_le_div_right h₄)
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h₆ | h₆
      · rw [G.region_of_le h₆.ge, ← h₆]
        exact subset_thicken _ _
      · rw [G.region_of_lt h₆]
        exact thicken_mono (singleton_subset_iff.mpr (mem_tile_self _ _)) le_rfl
  refine (thicken_mono h₅ le_rfl).trans ((thicken_thicken_subset _ _ _).trans
    (thicken_mono Subset.rfl ?_))
  omega

end StepGates

/-! ### The strength of the crossing terms -/

/-- The sites within `r₀` of another tile of level `j`. -/
def strip (j : ℕ) : Finset (Site L) := {x | ∃ y, G.idx j y ≠ G.idx j x ∧ Site.dist x y ≤ r₀}

/-- The anchor of a term of stage after `j` is near a boundary of level `j`. -/
theorem anchor_mem_strip {j : ℕ} {Z : Finset (Site L)} (hZ : DiamLE Z r₀) (h : j < G.lev Z) :
    anchor Z ∈ G.strip j := by
  obtain ⟨y, hy, hne⟩ := G.exists_idx_ne h
  exact (mem_filter_univ _).mpr ⟨y, hne, hZ _ (anchor_mem ⟨y, hy⟩) y hy⟩

/-- A region of diameter `d` contains at most `O(r₀ d² / l_j)` sites near boundaries of level `j`. -/
theorem card_strip_le {j d : ℕ} {W : Finset (Site L)} (hW : DiamLE W d) :
    #(W ∩ G.strip j) ≤ 9 * (1 + d / G.side j) ^ 2 * (4 * r₀ * (G.side j + 1)) := by
  classical
  have h₁ : W ∩ G.strip j ⊆ (W.image (G.idx j)).biUnion fun k =>
      {x ∈ tile L (G.num j) k | ∃ y ∉ tile L (G.num j) k, Site.dist x y ≤ r₀} := by
    intro x hx
    obtain ⟨hx, h⟩ := mem_inter.mp hx
    obtain ⟨y, h₁, h₂⟩ := (mem_filter_univ _).mp h
    refine mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, mem_filter.mpr ⟨mem_tile_self _ x, y, ?_, h₂⟩⟩
    rw [mem_tile]
    exact h₁
  have h₂ : #(W.image (G.idx j)) ≤ 9 * (1 + d / G.side j) ^ 2 := by
    have h := card_tileIdx_thicken_le (G.num_pos j) (G.side_pos j) le_rfl hW 0
    rw [zero_add] at h
    exact (card_le_card (image_subset_image (subset_thicken W 0))).trans h
  refine (card_le_card h₁).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun k _ => card_tile_boundary_le (G.num_pos j) k r₀).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₂

section Strength
variable {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

omit G in
/-- The terms with anchors in a region have total strength at most `b` for each site. -/
theorem sum_anchor_le {A : Finset (Finset (Site L))} (hA : ∀ Z ∈ A, Z.Nonempty) (W : Finset (Site L)) :
    ∑ Z ∈ A with anchor Z ∈ W, ‖H.term Z‖ ≤ #W * b := by
  classical
  calc ∑ Z ∈ A with anchor Z ∈ W, ‖H.term Z‖
      = ∑ x ∈ W, ∑ Z ∈ A with anchor Z = x, ‖H.term Z‖ := by
        rw [← sum_biUnion]
        · refine sum_congr ?_ fun _ _ => rfl
          ext Z; simp [and_comm]
        · intro x _ y _ hxy
          exact disjoint_left.mpr fun Z h h' => hxy
            ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
    _ ≤ ∑ x ∈ W, b := by
        refine sum_le_sum fun x _ => le_trans ?_ (H.strength x)
        refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _
        obtain ⟨h₁, rfl⟩ := mem_filter.mp hZ
        exact mem_filter.mpr ⟨mem_univ _, anchor_mem (hA Z h₁)⟩
    _ = #W * b := by rw [sum_const, nsmul_eq_mul]

/-- **The strength of the crossing terms, by anchors.** -/
theorem sum_crossing_anchor_le {j d : ℕ} {W : Finset (Site L)} (hW : DiamLE W d) :
    ∑ Z ∈ G.crossing with j < G.lev Z ∧ anchor Z ∈ W, ‖H.term Z‖ ≤
      (9 * (1 + d / G.side j) ^ 2 * (4 * r₀ * (G.side j + 1)) : ℕ) * b := by
  classical
  have h₁ := sum_anchor_le H (A := {Z ∈ G.crossing | j < G.lev Z}) (fun Z hZ =>
    G.nonempty_of_lev_pos (Nat.zero_lt_of_lt (mem_filter.mp hZ).2)) (W ∩ G.strip j)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
    (h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.card_strip_le hW)) (strength_nonneg H)))
  obtain ⟨h₂, h₃, h₄⟩ := mem_filter.mp hZ
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₂, h₃⟩,
    mem_inter.mpr ⟨h₄, G.anchor_mem_strip (G.mem_crossing.mp h₂).2 h₃⟩⟩

/-- **The strength of the crossing terms.** Let `W` have diameter `d ≥ l_j`. The terms of stages after
`j` whose regions at level `j` meet `W` have total strength at most `648 r₀ b d² / l_j`. -/
theorem sum_crossing_le {j d : ℕ} {W : Finset (Site L)} (hj : j ≤ G.p) (hW : DiamLE W d)
    (hd : G.side j ≤ d) :
    ∑ Z ∈ G.crossing with j < G.lev Z ∧ ¬ Disjoint (G.region j Z) W, ‖H.term Z‖ ≤
      648 * r₀ * b * (d : ℝ) ^ 2 / G.side j := by
  classical
  have hs : (0 : ℝ) < G.side j := by exact_mod_cast G.side_pos j
  have hb := (strength_nonneg H)
  have hlen := G.len_le_side hj
  have h₁ := G.sum_crossing_anchor_le H (j := j) (hW.thicken (G.len j / 100))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
    (h₁.trans ?_)
  · obtain ⟨h₂, h₃, h₄⟩ := mem_filter.mp hZ
    refine mem_filter.mpr ⟨h₂, h₃, ?_⟩
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h₄
    rw [G.region_of_lt h₃, mem_ball, Site.dist_comm] at hx
    exact mem_thicken.mpr ⟨x, hx', hx⟩
  · have h₂ : ((d + 2 * (G.len j / 100)) / G.side j : ℕ) ≤ (2 * (d : ℝ) / G.side j) := by
      refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ hs.le)
      exact_mod_cast (by omega : d + 2 * (G.len j / 100) ≤ 2 * d)
    have h₃ : (1 : ℝ) ≤ d / G.side j := by
      rw [one_le_div hs]; exact_mod_cast hd
    have h₄ : (1 : ℝ) ≤ G.side j := by exact_mod_cast G.side_pos j
    push_cast
    calc _ ≤ 9 * (d / G.side j + 2 * (d : ℝ) / G.side j) ^ 2 * (4 * r₀ * (G.side j + G.side j)) * b := by
          gcongr
      _ = _ := by field_simp; ring

end Strength

/-! ### Heights along the order, and cones -/

/-- The heights of the blocks of level `i`, for the terms of stages at least `lo`, chosen once and for
all. -/
def height (i lo : ℕ) : ℕ × (ℕ × ℕ) → ℕ :=
  if h : i ≤ G.p ∧ i ≤ lo ∧ lo ≤ i + 1 then (G.exists_height h.1 h.2.1 h.2.2).choose else fun _ => 0

theorem height_lt {i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1) (b : ℕ × (ℕ × ℕ)) :
    G.height i lo b < (i + 4 - lo) * 64 := by
  rw [height, dif_pos ⟨hi, hlo, hlo'⟩]
  exact (G.exists_height hi hlo hlo').choose_spec.1 b

/-- The heights increase along every sublist of the order. -/
theorem pairwise_height {i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist G.order) (h : ∀ Z ∈ l, lo ≤ G.lev Z) :
    l.Pairwise fun Y Z => ¬ Disjoint (G.zone i (G.block i Y).2) (G.zone i (G.block i Z).2) →
      G.block i Y = G.block i Z ∨ G.height i lo (G.block i Y) < G.height i lo (G.block i Z) := by
  refine (G.sorted_order.sublist hl).imp_of_mem fun {Y Z} hY hZ hYZ hd => ?_
  rw [height, dif_pos ⟨hi, hlo, hlo'⟩]
  exact (G.exists_height hi hlo hlo').choose_spec.2 Y (G.mem_crossing.mpr (G.mem_order.mp (hl.subset hY)))
    Z (G.mem_crossing.mpr (G.mem_order.mp (hl.subset hZ))) (h Y hY) (h Z hZ) hYZ hd

/-- **Cones along the order.** Take any gates at the positions of a sublist of the order. If the stages
are at least `lo`, which is `i` or `i + 1`, and every gate lies in the zone of the level-`i` tile of its
anchor, then all cones have radius at most `192 (i + 4 - lo) l_i`, in both directions of the list. -/
theorem cone_subset_of_zone {q i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist G.order) (h : ∀ Z ∈ l, lo ≤ G.lev Z)
    {g : Finset (Site L) → Gate (Site L) q} (hg : ∀ Z ∈ l, (g Z).supp ⊆ G.zone i (G.block i Z).2)
    (W : Finset (Site L)) :
    cone (l.map g) W ⊆ thicken W ((i + 4 - lo) * 64 * (3 * G.side i)) ∧
      cone (l.map g).reverse W ⊆ thicken W ((i + 4 - lo) * 64 * (3 * G.side i)) := by
  have hf := G.height_lt hi hlo hlo'
  have hp := G.pairwise_height hi hlo hlo' hl h
  refine ⟨cone_subset (β := G.block i) (W := fun b => G.zone i b.2) hf (fun b => G.zone_diamLE i b.2) hg
    hp W, ?_⟩
  rw [← List.map_reverse]
  refine cone_subset (β := G.block i) (W := fun b => G.zone i b.2)
    (f := fun b => (i + 4 - lo) * 64 - 1 - G.height i lo b) (fun b => by have := hf b; dsimp only; omega)
    (fun b => G.zone_diamLE i b.2) (fun Z hZ => hg Z (List.mem_reverse.mp hZ)) ?_ W
  rw [List.pairwise_reverse]
  refine hp.imp fun {Y Z} h₁ hd => ?_
  rcases h₁ fun h => hd h.symm with h₂ | h₂
  · exact Or.inl h₂.symm
  · have h₃ := hf (G.block i Z)
    right
    dsimp only
    omega

/-- **The chain lemma, for chains of terms.** Take a chain of terms in the order of restoration with stages
at least `lo`, which is `i` or `i + 1`. Attach to each term a set in the zone of the level-`i` tile of its
anchor, and let consecutive sets intersect. Then the prefixes of the codes increase weakly, the blocks take
at most `64 (i + 4 - lo)` values, which is `192` or `256`, and all sets lie within `192 (i + 4 - lo) l_i` of
the first one. -/
theorem chain_of_terms {i lo : ℕ} (hi : i ≤ G.p) (hlo : i ≤ lo) (hlo' : lo ≤ i + 1)
    {Z₀ : Finset (Site L)} {c : List (Finset (Site L))} (hc : (Z₀ :: c).Sublist G.order)
    (h : ∀ Z ∈ Z₀ :: c, lo ≤ G.lev Z) {A : Finset (Site L) → Finset (Site L)}
    (hA : ∀ Z ∈ Z₀ :: c, A Z ⊆ G.zone i (G.block i Z).2)
    (hchain : (Z₀ :: c).IsChain fun Y Z => ¬ Disjoint (A Y) (A Z)) :
    ((Z₀ :: c).Pairwise fun Y Z => G.lev Y ≤ G.lev Z ∧ G.code Y / 16 ^ i ≤ G.code Z / 16 ^ i) ∧
      #((Z₀ :: c).map (G.block i)).toFinset ≤ (i + 4 - lo) * 64 ∧
      ∀ Z ∈ Z₀ :: c, A Z ⊆ thicken (A Z₀) ((i + 4 - lo) * 64 * (3 * G.side i)) := by
  refine ⟨(G.sorted_order.sublist hc).imp fun h => ⟨G.lev_le_of_code_le h, Nat.div_le_div_right h⟩, ?_, ?_⟩
  · -- along the chain the blocks are equal or their heights increase
    have h₁ : (Z₀ :: c).IsChain fun Y Z => G.block i Y = G.block i Z ∨
        G.height i lo (G.block i Y) < G.height i lo (G.block i Z) := by
      exact isChain_of_pairwise hchain (G.pairwise_height hi hlo hlo' hc h) fun Y Z hY hZ h₁ h₂ =>
        h₂ fun hd => h₁ (disjoint_of_subset_left (hA Y hY) (disjoint_of_subset_right (hA Z hZ) hd))
    have : IsTrans (Finset (Site L)) fun Y Z => G.block i Y = G.block i Z ∨
        G.height i lo (G.block i Y) < G.height i lo (G.block i Z) := ⟨fun X Y Z h₁ h₂ => by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (h₁ ▸ h₂)
      · exact Or.inr (h₂ ▸ h₁)
      · exact Or.inr (h₁.trans h₂)⟩
    have h₂ := List.isChain_iff_pairwise.mp h₁
    refine (card_le_card_of_injOn (G.height i lo) (t := range ((i + 4 - lo) * 64)) (fun b _ =>
      mem_coe.mpr (mem_range.mpr (G.height_lt hi hlo hlo' b))) ?_).trans_eq (card_range _)
    intro b hb b' hb' e
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
    have h₃ := List.Pairwise.forall (R := fun Y Z => (G.block i Y = G.block i Z ∨
      G.height i lo (G.block i Y) < G.height i lo (G.block i Z)) ∨ (G.block i Z = G.block i Y ∨
      G.height i lo (G.block i Z) < G.height i lo (G.block i Y))) (fun _ _ h => h.symm)
      (h₂.imp fun h => Or.inl h)
    by_contra hne
    rcases h₃ hY hZ (fun h => hne (congrArg _ h)) with (h₄ | h₄) | (h₄ | h₄)
    · exact hne h₄
    · omega
    · exact hne h₄.symm
    · omega
  · -- the chain is contained in the cone of its first set
    have hcone : ∀ (l : List (Finset (Site L))) (Y : Finset (Site L)) (C : Finset (Site L)), A Y ⊆ C →
        (Y :: l).IsChain (fun Y Z => ¬ Disjoint (A Y) (A Z)) → ∀ Z ∈ Y :: l,
          A Z ⊆ cone (l.map fun Z => (Gate.idle (A Z) : Gate (Site L) 0)) C := by
      intro l
      induction l with
      | nil =>
        intro Y C hC _ Z hZ
        rw [List.mem_singleton.mp hZ]; exact hC
      | cons X l ih =>
        intro Y C hC hl Z hZ
        rw [List.isChain_cons_cons] at hl
        have h₁ : ¬ Disjoint (A X) C := fun hd => hl.1 (disjoint_of_subset_left hC hd.symm)
        rw [List.map_cons, cone_cons_of_not_disjoint h₁]
        rcases List.mem_cons.mp hZ with rfl | hZ
        · exact (hC.trans subset_union_left).trans (subset_cone _ _)
        · exact ih X (C ∪ A X) subset_union_right hl.2 Z hZ
    intro Z hZ
    have hc' : c.Sublist G.order := (List.sublist_cons_self _ _).trans hc
    exact (hcone c Z₀ (A Z₀) Subset.rfl hchain Z hZ).trans (G.cone_subset_of_zone hi hlo hlo' hc'
      (fun Y hY => h Y (List.mem_cons_of_mem _ hY)) (fun Y hY => hA Y (List.mem_cons_of_mem _ hY)) _).1

end Scales

end GibbsDepth
