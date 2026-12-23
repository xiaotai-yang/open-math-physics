import GibbsDepth.BlockGrouping
import GibbsDepth.GateBlocks

/-!
# Products of tile gates

Lemma 2 for invertible gates, with explicit blocks and with work space. A product of layers of invertible
local gates is exactly a product of four colors of gates on tiles. Tiles of one color have distance more than
`g`, for any given `g`, and there are many sites far from all of them. For the total diameter `ρ` of the
layers the sides of the tiles are at most `48 (1 + ρ + g)`.

* `IsTileGate l t`: the gate `t` is a product of gates of the list `l` times the inverse of a product of some
  of these gates, and all of them lie within the support of `t`. So the norms, costs and blocks of `t` follow
  from those of the gates within the tile, `gatesWithin l t.supp`: `IsTileGate.norm_op_sub_one_le`,
  `IsTileGate.size_le`, `IsTileGate.costLE`, `IsTileGate.exists_blockGate`.
* `TileRegions g R Rs`: the regions of the tiles of one color, with the gap `g`, sides at most `R`, and free
  sites in every large box. `TileRegions.pairwise_disjoint_nbhd` and `TileRegions.card_free_nbhd` are the
  conditions on the tiles in `CircuitState.tiles_poly` (KnownWord.lean). `TileRegions.exists_work` gives a box
  around every tile with any number of work sites, and `TileRegions.exists_rounds` divides the tiles into
  rounds such that the boxes of one round are disjoint.
* `exists_tile_products`: **the main theorem**. The regions depend only on `L`, `ρ` and `g`, and not on the
  gates. `exists_tile_layers` is the version for one list of layers.
* `exists_site_layers`: commuting gates with overlapping supports, one for every site, form layers. So the
  noise gates of `MakingRoom.noisy_resolution` can be used in the main theorem.

**The proof.** A gate belongs to the tile of one site of its support. Insert the gates tile by tile, at their
original positions in the list. Inserting the gates of one tile multiplies the product by the ratio of the new
and the old product. In this ratio all gates cancel, except for those that are reached from the inserted gates
(`ratio_filter_eq_left`), and these gates lie within distance `2 ρ` of the tile. The tiles form a checkerboard
with an even number of rows and columns, and the color of a tile consists of the parities of its row and its
column. So the rows of the other parity are free.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

universe u

namespace GibbsDepth

/-! ### Explicit tile gates -/

section Explicit
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {l l' : List (Gate V q)} {g t : Gate V q}
  {Q : Finset V}

/-- The gates of a list whose supports lie in the region `Q`. -/
def gatesWithin (l : List (Gate V q)) (Q : Finset V) : List (Gate V q) :=
  l.filter fun g => decide (g.supp ⊆ Q)

theorem mem_gatesWithin : g ∈ gatesWithin l Q ↔ g ∈ l ∧ g.supp ⊆ Q := by
  rw [gatesWithin, List.mem_filter, decide_eq_true_iff]

theorem gatesWithin_sublist (l : List (Gate V q)) (Q : Finset V) : (gatesWithin l Q).Sublist l :=
  List.filter_sublist

/-- A sublist whose supports lie in `Q` is a sublist of the gates within `Q`. -/
theorem sublist_gatesWithin (h : l'.Sublist l) (hQ : ∀ g ∈ l', g.supp ⊆ Q) :
    l'.Sublist (gatesWithin l Q) := by
  have h₁ := h.filter fun g => decide (g.supp ⊆ Q)
  rwa [List.filter_eq_self.mpr fun g hg => decide_eq_true (hQ g hg)] at h₁

/-- **Explicit tile gates.** The gate `t` is a product of gates of the list `l`, in their order, times the
inverse of the product of some of these gates. All these gates have supports in the support of `t`. -/
def IsTileGate (l : List (Gate V q)) (t : Gate V q) : Prop :=
  ∃ l₁ l₂ : List (Gate V q), l₁.Sublist (gatesWithin l t.supp) ∧ l₂.Sublist l₁ ∧
    t.op = gprod l₁ * ginv l₂ ∧ t.inv = gprod l₂ * ginv l₁

theorem IsTileGate.mono (h : IsTileGate l t) (hl : l.Sublist l') : IsTileGate l' t := by
  obtain ⟨l₁, l₂, h₁, h₂⟩ := h
  exact ⟨l₁, l₂, h₁.trans (hl.filter _), h₂⟩

end Explicit

namespace TileProducts

/-- The gates in the tiles `ks`. Adding a tile multiplies the product by an explicit gate. -/
theorem exists_tile_gates_filter {L q : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))} {ρ : ℕ}
    (h : TotalDiamLE Gate.supp ls ρ) {κ : Type*} [DecidableEq κ] (τ : Gate (Site L) q → κ)
    (Q : κ → Finset (Site L)) (hQ : ∀ g ∈ ls.flatten, nbhd g.supp ρ ⊆ Q (τ g)) (ks : List κ) :
    ∃ T : List (Gate (Site L) q), T.map Gate.supp = ks.map Q ∧ (∀ t ∈ T, IsTileGate ls.flatten t) ∧
      gprod (ls.flatten.filter fun g => decide (τ g ∈ ks)) = gprod T := by
  classical
  induction ks with
  | nil =>
    refine ⟨[], rfl, fun t ht => absurd ht List.not_mem_nil, ?_⟩
    rw [List.filter_eq_nil_iff.mpr fun g _ => by simp]
  | cons k ks ih =>
    obtain ⟨T, hT, hT', e⟩ := ih
    -- the gates of the new tile and the gates that they reach
    set p : Gate (Site L) q → Bool := fun g => decide (τ g ∈ ks) with hp
    set p' : Gate (Site L) q → Bool := fun g => decide (τ g ∈ k :: ks) with hp'
    set r := reachedRev Gate.supp (fun g => τ g = k) ls.flatten ∅ with hr
    have h₁ : gprod (ls.flatten.filter p') * ginv (ls.flatten.filter p) =
        gprod (r.filter p') * ginv (r.filter p) := by
      have := (ratio_filter_eq_left (S := Gate.supp) (D := fun g => τ g = k) (G := id) (G' := id)
        (l := ls.flatten) (p := p) (p' := p') (fun _ _ _ => Subset.rfl) (fun _ _ _ => Subset.rfl)
        fun g _ hg => ⟨by simp [hp, hp', hg], fun _ => rfl⟩).1
      simpa only [List.map_id] using this
    have h₂ : ∀ g ∈ r, g.supp ⊆ Q k := fun g hg x hx => by
      have h₃ := h.suppUnion_reachedRev_subset (D := fun g => τ g = k) (mem_suppUnion.mpr ⟨g, hg, hx⟩)
      obtain ⟨y, hy, h₄⟩ := mem_nbhd.mp h₃
      obtain ⟨g', hg', hy⟩ := mem_suppUnion.mp hy
      obtain ⟨hg', h₅⟩ := List.mem_filter.mp hg'
      have h₅ : τ g' = k := by simpa using h₅
      exact h₅ ▸ hQ g' hg' (mem_nbhd.mpr ⟨y, hy, h₄⟩)
    have h₃ : (r.filter p).Sublist (r.filter p') := List.monotone_filter_right r fun g hg => by
      simp only [hp, hp', decide_eq_true_eq] at hg ⊢
      exact List.mem_cons_of_mem k hg
    have h₄ : ∀ m : List (Gate (Site L) q), m.Sublist r → ∀ g ∈ m, g.supp ⊆ Q k := fun m hm g hg =>
      h₂ g (hm.subset hg)
    let t : Gate (Site L) q :=
      { supp := Q k
        op := gprod (r.filter p') * ginv (r.filter p)
        inv := gprod (r.filter p) * ginv (r.filter p')
        supp_op := (supportedOn_gprod (h₄ _ List.filter_sublist)).mul
          (supportedOn_ginv (h₄ _ List.filter_sublist))
        supp_inv := (supportedOn_gprod (h₄ _ List.filter_sublist)).mul
          (supportedOn_ginv (h₄ _ List.filter_sublist))
        op_inv := by rw [← mul_assoc, mul_ginv_mul_gprod, gprod_mul_ginv]
        inv_op := by rw [← mul_assoc, mul_ginv_mul_gprod, gprod_mul_ginv] }
    refine ⟨t :: T, by rw [List.map_cons, List.map_cons, hT], fun t' ht' => ?_, ?_⟩
    · rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨_, _, sublist_gatesWithin (List.filter_sublist.trans (reachedRev_sublist _ _ _ _))
          (h₄ _ List.filter_sublist), h₃, rfl, rfl⟩
      · exact hT' t' ht'
    · rw [gprod_cons, ← e]
      exact (mul_ginv_eq_iff.mp h₁)

/-- **Insertion of the gates tile by tile.** The gate `g` belongs to the tile `τ g`, and the region `Q (τ g)`
contains its neighborhood of radius `ρ`, the total diameter of the layers. Then the ordered product of all
gates is a product of one explicit gate for every tile, and the tiles can have any order. -/
theorem exists_tile_gates {L q : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))} {ρ : ℕ}
    (h : TotalDiamLE Gate.supp ls ρ) {κ : Type*} [DecidableEq κ] (τ : Gate (Site L) q → κ)
    (Q : κ → Finset (Site L)) (hQ : ∀ g ∈ ls.flatten, nbhd g.supp ρ ⊆ Q (τ g)) {ks : List κ}
    (hks : ∀ g ∈ ls.flatten, τ g ∈ ks) :
    ∃ T : List (Gate (Site L) q), T.map Gate.supp = ks.map Q ∧ (∀ t ∈ T, IsTileGate ls.flatten t) ∧
      gprod ls.flatten = gprod T := by
  obtain ⟨T, h₁, h₂, h₃⟩ := exists_tile_gates_filter h τ Q hQ ks
  rw [List.filter_eq_self.mpr fun g hg => decide_eq_true (hks g hg)] at h₃
  exact ⟨T, h₁, h₂, h₃⟩

end TileProducts

/-! ### Consequences of the explicit form -/

theorem TileProducts.sum_size_nonneg {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (l : List (Gate V q)) :
    0 ≤ (l.map Gate.size).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact g.size_nonneg

namespace IsTileGate
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {l : List (Gate V q)} {t : Gate V q}

/-- The change of a tile gate is at most `e^σ - 1`, where `σ` is the sum of the sizes of the gates within the
tile. -/
theorem norm_sub_one_le_exp (h : IsTileGate l t) :
    ‖t.op - 1‖ ≤ Real.exp ((gatesWithin l t.supp).map Gate.size).sum - 1 ∧
      ‖t.inv - 1‖ ≤ Real.exp ((gatesWithin l t.supp).map Gate.size).sum - 1 := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃, h₄⟩ := h
  have mono : ∀ {m m' : List (Gate V q)} (f : Gate V q → ℝ), (∀ g, 0 ≤ f g) → m.Sublist m' →
      (m.map f).sum ≤ (m'.map f).sum := fun {m m'} f hf hm =>
    (hm.map f).sum_le_sum fun x hx => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
      exact hf g
  have nonneg : ∀ (m : List (Gate V q)) (f : Gate V q → ℝ), (∀ g, 0 ≤ f g) →
    0 ≤ (m.map f).sum := fun m f hf =>
    List.sum_nonneg fun x hx => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
      exact hf g
  have key : ∀ m m' : List (Gate V q), m.Sublist (gatesWithin l t.supp) → m'.Sublist (gatesWithin l t.supp) →
      ‖gprod m * ginv m' - 1‖ ≤ Real.exp ((gatesWithin l t.supp).map Gate.size).sum - 1 := by
    intro m m' hm hm'
    have h₅ := norm_mul_mul_sub_le (norm_gprod_sub_one_le_exp m) (norm_ginv_sub_one_le_exp m') 1
    rw [mul_one] at h₅
    have h₆ : (m.map fun g => ‖g.op - 1‖).sum + (m'.map fun g => ‖g.inv - 1‖).sum ≤
        ((gatesWithin l t.supp).map Gate.size).sum := by
      refine (add_le_add (mono _ (fun _ => norm_nonneg _) hm)
        (mono _ (fun _ => norm_nonneg _) hm')).trans_eq ?_
      rw [← List.sum_map_add]
      rfl
    have h₇ : 0 ≤ (m.map fun g => ‖g.op - 1‖).sum + (m'.map fun g => ‖g.inv - 1‖).sum :=
      add_nonneg (nonneg _ _ fun _ => norm_nonneg _) (nonneg _ _ fun _ => norm_nonneg _)
    refine h₅.trans ((mul_le_of_le_one_left ?_ GateCalculus.norm_one_le).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr h₆) 1))
    linarith [Real.one_le_exp h₇]
  rw [h₃, h₄]
  exact ⟨key _ _ h₁ (h₂.trans h₁), key _ _ (h₂.trans h₁) h₁⟩

/-- **A tile gate is a weak change**, if the sum of the sizes of the gates within the tile is small. -/
theorem norm_op_sub_one_le (h : IsTileGate l t) (hs : ((gatesWithin l t.supp).map Gate.size).sum ≤ 1) :
    ‖t.op - 1‖ ≤ 2 * ((gatesWithin l t.supp).map Gate.size).sum :=
  h.norm_sub_one_le_exp.1.trans (GateCalculus.exp_sub_one_le_two_mul (TileProducts.sum_size_nonneg _) hs)

theorem norm_inv_sub_one_le (h : IsTileGate l t) (hs : ((gatesWithin l t.supp).map Gate.size).sum ≤ 1) :
    ‖t.inv - 1‖ ≤ 2 * ((gatesWithin l t.supp).map Gate.size).sum :=
  h.norm_sub_one_le_exp.2.trans (GateCalculus.exp_sub_one_le_two_mul (TileProducts.sum_size_nonneg _) hs)

theorem size_le (h : IsTileGate l t) (hs : ((gatesWithin l t.supp).map Gate.size).sum ≤ 1) :
    t.size ≤ 4 * ((gatesWithin l t.supp).map Gate.size).sum := by
  have h₁ := h.norm_op_sub_one_le hs
  have h₂ := h.norm_inv_sub_one_le hs
  rw [Gate.size]
  linarith

/-- The logarithmic cost of a tile gate is at most twice the cost of the gates within the tile. -/
theorem costLE (h : IsTileGate l t) {c : Gate V q → ℝ}
    (hc : ∀ g ∈ gatesWithin l t.supp, 0 ≤ c g ∧ g.CostLE (c g)) :
    t.CostLE (2 * ((gatesWithin l t.supp).map c).sum) := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃, h₄⟩ := h
  have key : ∀ m m' : List (Gate V q), m.Sublist (gatesWithin l t.supp) → m'.Sublist (gatesWithin l t.supp) →
      ‖gprod m * ginv m'‖ ≤ Real.exp (2 * ((gatesWithin l t.supp).map c).sum) := fun m m' hm hm' => by
    have mono : ∀ {m : List (Gate V q)}, m.Sublist (gatesWithin l t.supp) →
        (m.map c).sum ≤ ((gatesWithin l t.supp).map c).sum := fun {m} hm =>
      (hm.map c).sum_le_sum fun x hx => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact (hc g hg).1
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_gprod_le_exp fun g hg => (hc g (hm.subset hg)).2)
      (norm_ginv_le_exp fun g hg => (hc g (hm'.subset hg)).2) (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mono hm, mono hm'])
  exact ⟨by rw [h₃]; exact key _ _ h₁ (h₂.trans h₁), by rw [h₄]; exact key _ _ (h₂.trans h₁) h₁⟩

/-- Tile gates of unitary gates are unitary. -/
theorem isUnitary (h : IsTileGate l t) (hu : ∀ g ∈ gatesWithin l t.supp, g.IsUnitary) : t.IsUnitary := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃, -⟩ := h
  rw [Gate.IsUnitary, h₃]
  exact mul_mem (gprod_mem_unitary fun g hg => hu g (h₁.subset hg))
    (ginv_mem_unitary fun g hg => hu g ((h₂.trans h₁).subset hg))

end IsTileGate

/-- In a list of layers at most `#Q` gates of every layer lie within the region `Q`. -/
theorem length_gatesWithin_flatten_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {ls : List (List (Gate V q))} (h : ∀ l ∈ ls, DisjointLayer l) (hne : ∀ g ∈ ls.flatten, g.supp.Nonempty)
    (Q : Finset V) : (gatesWithin ls.flatten Q).length ≤ ls.length * #Q := by
  induction ls with
  | nil => simp [gatesWithin]
  | cons l ls ih =>
    rw [List.flatten_cons] at hne ⊢
    have ih := ih (fun l' hl' => h l' (List.mem_cons_of_mem l hl')) fun g hg =>
      hne g (List.mem_append_right l hg)
    have h₁ : (gatesWithin l Q).length ≤ #Q :=
      length_le_card_of_pairwise_disjoint (S := Gate.supp) ((h l List.mem_cons_self).filter _) fun g hg => by
        obtain ⟨hg, h₂⟩ := mem_gatesWithin.mp hg
        obtain ⟨x, hx⟩ := hne g (List.mem_append_left _ hg)
        exact not_disjoint_iff.mpr ⟨x, hx, h₂ hx⟩
    rw [gatesWithin, List.filter_append, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih h₁

/-- A sum over the gates within a region is at most the sum over the gates that meet a larger region. -/
theorem sum_gatesWithin_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {l : List (Gate V q)}
    (hne : ∀ g ∈ l, g.supp.Nonempty) {a : Gate V q → ℝ} (ha : ∀ g ∈ l, 0 ≤ a g) {Q Z : Finset V}
    (hQ : Q ⊆ Z) :
    ((gatesWithin l Q).map a).sum ≤ ((l.filter fun g => decide (¬ Disjoint g.supp Z)).map a).sum := by
  have h : (gatesWithin l Q).Sublist (l.filter fun g => decide (¬ Disjoint g.supp Z)) := by
    have h₁ := (gatesWithin_sublist l Q).filter fun g => decide (¬ Disjoint g.supp Z)
    rwa [List.filter_eq_self.mpr fun g hg => ?_] at h₁
    obtain ⟨hg, h₂⟩ := mem_gatesWithin.mp hg
    obtain ⟨x, hx⟩ := hne g hg
    exact decide_eq_true (not_disjoint_iff.mpr ⟨x, hx, hQ (h₂ hx)⟩)
  refine (h.map a).sum_le_sum fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact ha g (List.mem_filter.mp hg).1

namespace TileProducts

/-! ### Free runs on a cycle -/

section Arcs
variable {L : ℕ} [NeZero L] {n : ℕ}

/-- The arc `k` of the integer line starts at `⌊k L / n⌋`. -/
theorem le_arcLine_iff (hn : 1 ≤ n) {k v : ℤ} : k ≤ TorusGeometry.arcLine L n v ↔ k * L / n ≤ v := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have hn : (0 : ℤ) < n := by exact_mod_cast hn
  rw [TorusGeometry.arcLine, Int.le_ediv_iff_mul_le hL, ← Int.lt_add_one_iff (a := k * L / n),
    Int.ediv_lt_iff_lt_mul hn]
  exact ⟨fun h => by linarith, fun h => by linarith [Int.add_one_le_iff.mpr h]⟩

omit [NeZero L] in
/-- The lengths of the arcs on the integer line. -/
theorem start_succ (hn : 1 ≤ n) (k : ℤ) :
    k * L / n + (L / n : ℕ) ≤ (k + 1) * L / n ∧ (k + 1) * L / n ≤ k * L / n + (L / n : ℕ) + 1 := by
  have hn : (0 : ℤ) < n := by exact_mod_cast hn
  have h₁ := Int.ediv_mul_le (k * L) hn.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self (k * L) hn
  have h₃ := Int.ediv_mul_le (L : ℤ) hn.ne'
  have h₄ := Int.lt_ediv_add_one_mul_self (L : ℤ) hn
  rw [Int.natCast_ediv]
  constructor
  · rw [Int.le_ediv_iff_mul_le hn]
    linarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hn]
    linarith

/-- **Free runs.** Among the first `3 (⌊L / n⌋ + 1)` points after `v` there is a run of `f` points at distance
more than `e` from all arcs whose index has the parity `c`. -/
theorem exists_free_run (hn : 1 ≤ n) (h2 : 2 ∣ n) {e f : ℕ} (hf : f + 2 * e ≤ L / n) (c : ℕ) (v : ℤ) :
    ∃ o : ℕ, o + f ≤ 3 * (L / n + 1) ∧ ∀ i < f, ∀ y : ZMod L,
      cyc (((v + o + i : ℤ) : ZMod L) - y) ≤ e → arcIdx n y % 2 ≠ c := by
  obtain ⟨k, hk⟩ : ∃ k, k = TorusGeometry.arcLine L n v := ⟨_, rfl⟩
  have s₀ := (le_arcLine_iff (L := L) hn).mp hk.le
  have s₁ : ¬ (k + 1) * L / n ≤ v := fun h => by
    have := (le_arcLine_iff (L := L) hn).mpr h
    omega
  have a₀ := start_succ (L := L) hn k
  have a₁ := start_succ (L := L) hn (k + 1)
  -- one of the next two arcs has the other parity
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℤ, (j = k + 1 ∨ j = k + 2) ∧ j % 2 ≠ c := by
    by_cases h : (k + 1) % 2 = c
    · exact ⟨k + 2, .inr rfl, by omega⟩
    · exact ⟨k + 1, .inl rfl, h⟩
  have a₂ := start_succ (L := L) hn j
  have b₁ : v < j * L / n ∧ j * L / n ≤ v + 2 * ((L / n : ℕ) + 1) := by
    rcases hj with rfl | rfl
    · omega
    · rw [show k + 2 = k + 1 + 1 by ring]
      omega
  obtain ⟨o, ho⟩ : ∃ o : ℕ, (o : ℤ) = j * L / n + e - v := ⟨(j * L / n + e - v).toNat, by omega⟩
  refine ⟨o, by omega, fun i hi y hy hc => hj' ?_⟩
  -- the point `y` lies in the arc `j`
  obtain ⟨t, ht⟩ : ∃ t, t = (y - ((v + o + i : ℤ) : ZMod L)).valMinAbs := ⟨_, rfl⟩
  have ht' : t.natAbs ≤ e := by rwa [ht, ← cyc, cyc_sub_comm]
  have hy' : y = ((v + o + i + t : ℤ) : ZMod L) := by
    rw [Int.cast_add, ht, ZMod.coe_valMinAbs, add_sub_cancel]
  have h₁ : TorusGeometry.arcLine L n (v + o + i + t) = j := by
    refine le_antisymm ?_ ((le_arcLine_iff (L := L) hn).mpr (by omega))
    by_contra h
    have := (le_arcLine_iff (L := L) hn).mp (Int.add_one_le_iff.mpr (not_le.mp h))
    omega
  have h₂ := TorusGeometry.arcIdx_intCast (L := L) hn (v + o + i + t)
  rw [← hy', h₁] at h₂
  have h₃ : (2 : ℤ) ∣ n := by exact_mod_cast h2
  rw [← Int.emod_emod_of_dvd j h₃, ← h₂]
  exact_mod_cast hc

omit [NeZero L] in
/-- If every block of length `W` contains a run of `f` good numbers, there are at least `⌊m / W⌋ f` good
numbers below `m`. -/
theorem le_card_of_runs {P : ℕ → Prop} [DecidablePred P] {W f : ℕ}
    (h : ∀ s, ∃ o, o + f ≤ W ∧ ∀ i < f, P (s * W + o + i)) (m : ℕ) : m / W * f ≤ #{j ∈ range m | P j} := by
  choose o ho hP using h
  have h₀ : ∀ p : ℕ × ℕ, p ∈ range (m / W) ×ˢ range f → p.1 * W + o p.1 + p.2 < (p.1 + 1) * W := by
    intro p hp
    have h₁ := mem_range.mp (mem_product.mp hp).2
    have h₂ := ho p.1
    rw [Nat.succ_mul]
    omega
  calc m / W * f = #(range (m / W) ×ˢ range f) := by rw [card_product, card_range, card_range]
    _ ≤ _ := card_le_card_of_injOn (fun p => p.1 * W + o p.1 + p.2) (fun p hp => ?_) fun p hp p' hp' e => ?_
  · obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr ((h₀ p hp).trans_le ?_), hP _ _ (mem_range.mp h₂)⟩
    exact (Nat.mul_le_mul_right W (mem_range.mp h₁)).trans (Nat.div_mul_le_self m W)
  · have div : ∀ p : ℕ × ℕ, p ∈ range (m / W) ×ˢ range f → (p.1 * W + o p.1 + p.2) / W = p.1 := by
      intro p hp
      have h₁ := h₀ p hp
      rw [Nat.add_one_mul] at h₁
      rw [Nat.div_eq_iff (by omega)]
      omega
    have h₁ : p.1 = p'.1 := by
      rw [← div p hp, ← div p' hp']
      exact congrArg (· / W) e
    refine Prod.ext h₁ ?_
    dsimp only at e
    rw [h₁] at e
    omega

/-- **Free sites in a box.** At least one twelfth of the sites of a large box have a first coordinate at
distance more than `e` from all arcs whose index has the parity `c`. -/
theorem card_free_box (hn : 1 ≤ n) (h2 : 2 ∣ n) {e f : ℕ} (hf : f + 2 * e ≤ L / n) (hf' : L / n + 1 ≤ 2 * f)
    (c : ℕ) (a b : ZMod L) {n₁ n₂ : ℕ} (h₁ : 3 * (L / n + 1) ≤ n₁) (h₁' : n₁ ≤ L) (h₂ : n₂ ≤ L) :
    n₁ * n₂ ≤ 12 * #{x ∈ box a b n₁ n₂ | ∀ y : ZMod L, cyc (x.1 - y) ≤ e → arcIdx n y % 2 ≠ c} := by
  classical
  set W := 3 * (L / n + 1) with hW
  let P : ℕ → Prop := fun j => ∀ y : ZMod L, cyc (a + (j : ZMod L) - y) ≤ e → arcIdx n y % 2 ≠ c
  have h₃ : n₁ / W * f ≤ #{j ∈ range n₁ | P j} := le_card_of_runs (fun s => by
    obtain ⟨o, ho, h⟩ := exists_free_run hn h2 hf c (a.val + s * W)
    refine ⟨o, ho, fun i hi y hy => h i hi y ?_⟩
    have e : (((a.val : ℤ) + s * W + o + i : ℤ) : ZMod L) = a + ((s * W + o + i : ℕ) : ZMod L) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rwa [e]) n₁
  have h₄ : #{j ∈ range n₁ | P j} * n₂ ≤
      #{x ∈ box a b n₁ n₂ | ∀ y : ZMod L, cyc (x.1 - y) ≤ e → arcIdx n y % 2 ≠ c} := by
    calc _ = #({j ∈ range n₁ | P j} ×ˢ range n₂) := by rw [card_product, card_range]
      _ ≤ _ := card_le_card_of_injOn (fun p => (a + (p.1 : ZMod L), b + (p.2 : ZMod L))) (fun p hp => ?_)
        fun p hp p' hp' h => ?_
    · obtain ⟨h₅, h₆⟩ := mem_product.mp hp
      obtain ⟨h₅, h₇⟩ := mem_filter.mp h₅
      exact mem_filter.mpr ⟨mem_box.mpr ⟨p.1, mem_range.mp h₅, p.2, mem_range.mp h₆, rfl⟩, h₇⟩
    · have hp := mem_product.mp hp
      have hp' := mem_product.mp hp'
      have lt : ∀ {m N : ℕ}, m ∈ range N → N ≤ L → m < L := fun h h' => (mem_range.mp h).trans_le h'
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.mp h
      exact Prod.ext
        (CircAux.natCast_inj_of_lt (lt (mem_filter.mp hp.1).1 h₁') (lt (mem_filter.mp hp'.1).1 h₁')
          (add_left_cancel e₁))
        (CircAux.natCast_inj_of_lt (lt hp.2 h₂) (lt hp'.2 h₂) (add_left_cancel e₂))
  have h₅ : n₁ ≤ 12 * (n₁ / W * f) := by
    have h₆ : 1 ≤ n₁ / W := Nat.div_pos h₁ (by omega)
    have h₇ := Nat.lt_div_mul_add (a := n₁) (b := W) (by omega)
    have h₈ : n₁ / W * W ≤ n₁ / W * (6 * f) := Nat.mul_le_mul_left _ (by omega)
    have h₉ : 1 * W ≤ n₁ / W * W := Nat.mul_le_mul_right _ h₆
    have h₁₀ : n₁ / W * (6 * f) = 6 * (n₁ / W * f) := by ring
    omega
  calc n₁ * n₂ ≤ 12 * (n₁ / W * f) * n₂ := Nat.mul_le_mul_right _ h₅
    _ ≤ 12 * #{j ∈ range n₁ | P j} * n₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
    _ = 12 * (#{j ∈ range n₁ | P j} * n₂) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₄

end Arcs

end TileProducts

/-- **The regions of the tiles of one color.** The regions are boxes with sides at most `R`, at distance more
than `g` from each other. A box with sides at least `R` that fits in the torus has at least one twelfth of its
sites at distance more than `g` from all regions. The `g`-neighborhood of a region lies in a box with sides
`n`, for all `n` between `R` and `L`. -/
structure TileRegions {L : ℕ} [NeZero L] (g R : ℕ) (Rs : List (Finset (Site L))) : Prop where
  far : Rs.Pairwise fun Q Q' => ∀ x ∈ Q, ∀ y ∈ Q', g < Site.dist x y
  boxLE : ∀ Q ∈ Rs, BoxLE Q R
  exists_box : ∀ Q ∈ Rs, ∀ n, R ≤ n → n ≤ L → ∃ a b : ZMod L, nbhd Q g ⊆ box a b n n
  free : ∀ (a b : ZMod L) (n₁ n₂ : ℕ), R ≤ n₁ → n₁ ≤ L → n₂ ≤ L →
    n₁ * n₂ ≤ 12 * #{x ∈ box a b n₁ n₂ | ∀ Q ∈ Rs, ∀ y ∈ Q, g < Site.dist x y}

namespace TileProducts

/-- The supports of a layered list have at most the total diameter. -/
theorem diamLE_of_total {L R : ℕ} {ι : Type*} {S : ι → Finset (Site L)} {ls : List (List ι)}
    (h : TotalDiamLE S ls R) {i : ι} (hi : i ∈ ls.flatten) : DiamLE (S i) R := by
  obtain ⟨ds, h₁, h₂⟩ := h
  refine DiamLE.mono ?_ h₂
  clear h₂
  induction h₁ with
  | nil => simp at hi
  | @cons l d ls ds hl _ ih =>
    rw [List.flatten_cons] at hi
    rw [List.sum_cons]
    rcases List.mem_append.mp hi with hi | hi
    · exact (hl.2 i hi).mono (Nat.le_add_right _ _)
    · exact (ih hi).mono (Nat.le_add_left _ _)

theorem anchor_mem {L : ℕ} {Z : Finset (Site L)} (h : Z.Nonempty) : BlockGrouping.anchor Z ∈ Z := by
  rw [BlockGrouping.anchor, dif_pos h]
  exact h.choose_spec

/-! ### Four colors of tiles -/

section Regions
variable {L : ℕ} [NeZero L] {n e : ℕ} {k k' : ℕ × ℕ}

/-- The tile `k`, enlarged by `e` on all sides. -/
def region (L n e : ℕ) (k : ℕ × ℕ) : Finset (Site L) :=
  box ((arcStart L n k.1 : ℕ) - (e : ZMod L)) ((arcStart L n k.2 : ℕ) - (e : ZMod L)) (arcLen L n k.1 + 2 * e)
    (arcLen L n k.2 + 2 * e)

theorem mem_region (hn : 1 ≤ n) (hnL : n ≤ L) (hk : k ∈ tileIndices n) {x : Site L} :
    x ∈ region L n e k ↔ ∃ y, tileIdx n y = k ∧ supDist x y ≤ e := by
  have h (i : ℕ) : 0 < arcLen L n i := (Nat.div_pos hnL hn).trans_le (le_arcLen L n i)
  rw [region, mem_box_enlarge (h _) (h _), ← tile_eq_box hn hk]
  simp only [mem_tile]

/-- The tiles of the color `c`. An index is determined by the parities of its row and of its column. -/
def colorIndices (n : ℕ) (c : Fin 4) : List (ℕ × ℕ) :=
  ((tileIndices n).filter fun k => k.1 % 2 = c.val % 2 ∧ k.2 % 2 = c.val / 2).toList

omit [NeZero L] in
theorem mem_colorIndices {c : Fin 4} :
    k ∈ colorIndices n c ↔ k ∈ tileIndices n ∧ k.1 % 2 = c.val % 2 ∧ k.2 % 2 = c.val / 2 := by
  rw [colorIndices, mem_toList, mem_filter]

omit [NeZero L] in
/-- Every tile has one of the four colors. -/
theorem exists_color (h : k ∈ tileIndices n) : k ∈ colorIndices n 0 ++ colorIndices n 1 ++ colorIndices n 2 ++
    colorIndices n 3 := by
  simp only [List.mem_append, mem_colorIndices, h, true_and]
  have h₁ : k.1 % 2 < 2 := Nat.mod_lt _ two_pos
  have h₂ : k.2 % 2 < 2 := Nat.mod_lt _ two_pos
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  omega

omit [NeZero L] in
/-- Different arcs with indices of the same parity are not neighbors. -/
theorem two_le_arcDist (h2 : 2 ∣ n) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (h : i % 2 = j % 2) :
    2 ≤ arcDist n i j := by
  by_contra h₁
  have h₂ := (arcDist_le_one_iff hi hj).mp (by omega)
  omega

/-- Regions of one color are far from each other. -/
theorem lt_dist_of_region (hn : 1 ≤ n) (hnL : n ≤ L) (h2 : 2 ∣ n) {g : ℕ} (hg : g + 2 * e ≤ L / n) {c : Fin 4}
    (hk : k ∈ colorIndices n c) (hk' : k' ∈ colorIndices n c) (hne : k ≠ k') {x y : Site L}
    (hx : x ∈ region L n e k) (hy : y ∈ region L n e k') : g < Site.dist x y := by
  obtain ⟨hk, h₁, h₂⟩ := mem_colorIndices.mp hk
  obtain ⟨hk', h₁', h₂'⟩ := mem_colorIndices.mp hk'
  obtain ⟨x', rfl, hx⟩ := (mem_region hn hnL hk).mp hx
  obtain ⟨y', rfl, hy⟩ := (mem_region hn hnL hk').mp hy
  obtain ⟨l₁, l₂⟩ := mem_tileIndices.mp hk
  obtain ⟨l₁', l₂'⟩ := mem_tileIndices.mp hk'
  have h₃ : L / n < supDist x' y' := by
    by_cases h : arcIdx n x'.1 = arcIdx n y'.1
    · have h₄ : arcIdx n x'.2 ≠ arcIdx n y'.2 := fun h₄ => hne (Prod.ext h h₄)
      exact (lt_cyc_of_not_adjacent hn (two_le_arcDist h2 l₂ l₂' h₄ (h₂.trans h₂'.symm))).trans_le
        (le_max_right _ _)
    · exact (lt_cyc_of_not_adjacent hn (two_le_arcDist h2 l₁ l₁' h (h₁.trans h₁'.symm))).trans_le
        (le_max_left _ _)
  have h₄ := SeparatedSigns.supDist_triangle x' x y'
  have h₅ := SeparatedSigns.supDist_triangle x y y'
  have h₆ := supDist_le_dist x y
  rw [SeparatedSigns.supDist_comm x' x] at h₄
  omega

/-- **Four colors of far separated tiles**, for an even number `n` of arcs that are long enough. -/
theorem tileRegions (hn : 1 ≤ n) (hnL : n ≤ L) (h2 : 2 ∣ n) {g R : ℕ} (hw : 4 * (e + g) + 1 ≤ L / n)
    (hR : 3 * (L / n + 1) ≤ R) (c : Fin 4) : TileRegions g R ((colorIndices n c).map (region L n e)) := by
  have hpos (i : ℕ) : 0 < arcLen L n i := (Nat.div_pos hnL hn).trans_le (le_arcLen L n i)
  have hlen (i : ℕ) : arcLen L n i ≤ L / n + 1 := arcLen_le hn L i
  refine ⟨?_, fun Q hQ => ?_, fun Q hQ m hm hmL => ?_, fun a b n₁ n₂ h₁ h₁' h₂ => ?_⟩
  · rw [List.pairwise_map]
    exact (nodup_toList _).pairwise_of_forall_ne fun k hk k' hk' hne x hx y hy =>
      lt_dist_of_region hn hnL h2 (by omega) hk hk' hne hx hy
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hQ
    have h₁ := hlen k.1
    have h₂ := hlen k.2
    exact .of_box _ _ (by have := hpos k.1; omega) (by have := hpos k.2; omega) (by omega) (by omega)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hQ
    have h₁ := hlen k.1
    have h₂ := hlen k.2
    refine ⟨((arcStart L n k.1 : ℕ) - (e : ZMod L)) - (g : ZMod L),
      ((arcStart L n k.2 : ℕ) - (e : ZMod L)) - (g : ZMod L), fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_nbhd.mp hx
    refine box_mono (n₁ := arcLen L n k.1 + 2 * e + 2 * g) (n₂ := arcLen L n k.2 + 2 * e + 2 * g) (by omega)
      (by omega) ((mem_box_enlarge (by have := hpos k.1; omega) (by have := hpos k.2; omega)).mpr
        ⟨y, hy, (supDist_le_dist x y).trans ?_⟩)
    rwa [Site.dist_comm]
  · obtain ⟨f, hf⟩ : ∃ f, f = L / n - 2 * (e + g) := ⟨_, rfl⟩
    refine (card_free_box hn h2 (e := e + g) (f := f) (by omega) (by omega) (c.val % 2) a b (hR.trans h₁) h₁'
      h₂).trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
    obtain ⟨hx, h₃⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, fun Q hQ y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨hk, h₄, -⟩ := mem_colorIndices.mp hk
    obtain ⟨y', rfl, hy⟩ := (mem_region hn hnL hk).mp hy
    by_contra h₅
    refine h₃ y'.1 ?_ h₄
    have h₆ := cyc_sub_le x.1 y.1 y'.1
    have h₇ := Site.cyc_fst_le x y
    have h₈ : cyc (y.1 - y'.1) ≤ supDist y y' := le_max_left _ _
    omega

end Regions

end TileProducts

/-! ### The main theorem -/

open TileProducts in
/-- **Products of tile gates** (Lemma 2 for invertible gates). For all `ρ` and `g` there are four lists of
regions with the properties of `TileRegions`, such that the following holds for all layers of invertible gates
with disjoint supports in each layer and with total diameter at most `ρ`. The ordered product of all gates is
exactly the product of four colors of gates. The gates of the color `c` have the supports `Rs c`, and every
gate is a product of the given gates within its support times the inverse of a product of some of them.

A torus of side less than `48 (1 + ρ + g)` is a single tile, and the statement on free sites is empty then. -/
theorem exists_tile_products (L ρ g : ℕ) [NeZero L] :
    ∃ Rs : Fin 4 → List (Finset (Site L)), (∀ c, TileRegions g (48 * (1 + ρ + g)) (Rs c)) ∧
      ∀ {q : ℕ} {ls : List (List (Gate (Site L) q))}, TotalDiamLE Gate.supp ls ρ →
        ∃ T : Fin 4 → List (Gate (Site L) q), (∀ c, (T c).map Gate.supp = Rs c) ∧
          (∀ c, ∀ t ∈ T c, IsTileGate ls.flatten t) ∧
          gprod ls.flatten = gprod (T 0) * gprod (T 1) * gprod (T 2) * gprod (T 3) := by
  rcases lt_or_ge L (48 * (1 + ρ + g)) with hL | hL
  · -- one tile
    refine ⟨fun c => if c = 0 then [univ] else [], fun c => ?_, fun {q ls} h => ?_⟩
    · have hfree : ∀ (a b : ZMod L) (n₁ n₂ : ℕ), 48 * (1 + ρ + g) ≤ n₁ → n₁ ≤ L → n₂ ≤ L →
          n₁ * n₂ ≤ 12 * #{x ∈ box a b n₁ n₂ | ∀ Q ∈ (if c = 0 then [univ] else [] : List (Finset (Site L))),
            ∀ y ∈ Q, g < Site.dist x y} := fun _ _ _ _ h₁ h₂ => absurd (h₁.trans h₂) (not_le.mpr hL)
      refine ⟨?_, fun Q hQ => ?_, fun Q hQ n h₁ h₂ => absurd (h₁.trans h₂) (not_le.mpr hL), hfree⟩
      · dsimp only
        split_ifs
        · exact List.pairwise_singleton _ _
        · exact List.Pairwise.nil
      · dsimp only at hQ
        split_ifs at hQ
        · rw [List.mem_singleton.mp hQ]
          exact BoxLE.univ.mono hL.le
        · exact absurd hQ List.not_mem_nil
    · obtain ⟨T, h₁, h₂, h₃⟩ := exists_tile_gates h (fun _ => ()) (fun _ => univ) (fun _ _ => subset_univ _)
        (ks := [()]) fun _ _ => List.mem_singleton.mpr rfl
      refine ⟨fun c => if c = 0 then T else [], fun c => ?_, fun c t ht => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact h₁
        · rfl
      · dsimp only at ht
        split_ifs at ht
        · exact h₂ t ht
        · exact absurd ht List.not_mem_nil
      · rw [h₃]
        simp
  · -- a checkerboard
    obtain ⟨n, h2, hn, hnL, hw, hw'⟩ := exists_arc_number_dvd (L := L) (m := 2) (w := 8 * (1 + ρ + g))
      (by omega) (by omega) (by omega)
    refine ⟨fun c => (colorIndices n c).map (region L n (2 * ρ)), fun c =>
      tileRegions hn hnL h2 (by omega) (by omega) c, fun {q ls} h => ?_⟩
    obtain ⟨T, h₁, h₂, h₃⟩ := exists_tile_gates h (fun g => tileIdx n (BlockGrouping.anchor g.supp))
      (region L n (2 * ρ)) (fun g hg y hy => by
        obtain ⟨x, hx, hxy⟩ := mem_nbhd.mp hy
        refine (mem_region hn hnL (tileIdx_mem hn _)).mpr ⟨_, rfl, (supDist_le_dist _ _).trans ?_⟩
        have h₄ := BlockGrouping.dist_anchor_le (diamLE_of_total h hg) hx
        have h₅ := Site.dist_triangle (BlockGrouping.anchor g.supp) x y
        rw [Site.dist_comm]
        omega) fun _ _ => exists_color (tileIdx_mem hn _)
    simp only [List.map_append] at h₁
    obtain ⟨T', T₃, rfl, h₁, e₃⟩ := List.map_eq_append_iff.mp h₁
    obtain ⟨T', T₂, rfl, h₁, e₂⟩ := List.map_eq_append_iff.mp h₁
    obtain ⟨T₀, T₁, rfl, e₀, e₁⟩ := List.map_eq_append_iff.mp h₁
    refine ⟨![T₀, T₁, T₂, T₃], fun c => ?_, fun c t ht => h₂ t ?_, ?_⟩
    · fin_cases c
      exacts [e₀, e₁, e₂, e₃]
    · simp only [List.mem_append]
      fin_cases c
      exacts [.inl (.inl (.inl ht)), .inl (.inl (.inr ht)), .inl (.inr ht), .inr ht]
    · rw [h₃, gprod_append, gprod_append, gprod_append]
      rfl

/-- **Products of tile gates**, for one list of layers. -/
theorem exists_tile_layers {L q ρ : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))}
    (h : TotalDiamLE Gate.supp ls ρ) (g : ℕ) :
    ∃ T : Fin 4 → List (Gate (Site L) q),
      (∀ c, TileRegions g (48 * (1 + ρ + g)) ((T c).map Gate.supp)) ∧
      (∀ c, ∀ t ∈ T c, IsTileGate ls.flatten t) ∧
      gprod ls.flatten = gprod (T 0) * gprod (T 1) * gprod (T 2) * gprod (T 3) := by
  obtain ⟨Rs, h₁, h₂⟩ := exists_tile_products L ρ g
  obtain ⟨T, h₃, h₄, h₅⟩ := h₂ h
  exact ⟨T, fun c => h₃ c ▸ h₁ c, h₄, h₅⟩

/-! ### Layers of commuting gates -/

/-- **Commuting gates at the sites.** Commuting gates, one for every site `x` with support in the ball of
radius `r` about `x`, can be sorted into layers with disjoint supports. The total diameter is polynomial in
`r`. The noise gates of `MakingRoom.noisy_resolution` have this form, and their layers can be appended to
other layers by `TotalDiamLE.append`. -/
theorem exists_site_layers {L q r : ℕ} [NeZero L] {G : Site L → Gate (Site L) q}
    (hG : ∀ x, (G x).supp ⊆ nbhd {x} r) (hc : ∀ x y, x ≠ y → Commute (G x).op (G y).op) :
    ∃ ls : List (List (Gate (Site L) q)),
      TotalDiamLE Gate.supp ls (((4 * r + 1) ^ 2 * (2 * r + 1) ^ 2 + 1) * (2 * r)) ∧
      ls.flatten.Perm ((univ : Finset (Site L)).toList.map G) ∧
      gprod ls.flatten = gprod ((univ : Finset (Site L)).toList.map G) := by
  have hd : ∀ x, DiamLE (G x).supp (2 * r) := fun x => (diamLE_nbhd_singleton x r).subset (hG x)
  obtain ⟨ms, h₁, h₂, h₃, h₄⟩ := exists_index_layers_of_incidence (r := 2 * r) (b := (2 * r + 1) ^ 2)
    (fun x => (G x).supp) (nodup_toList (univ : Finset (Site L))) (fun x _ => hd x) fun x =>
      (card_le_card fun y hy => (mem_filter_univ y).mpr (by
        rw [Site.dist_comm]
        exact mem_nbhd_singleton.mp (hG y (mem_filter.mp hy).2))).trans (Site.card_ball_le x r)
  refine ⟨ms.map (List.map G), ?_, ?_, ?_⟩
  · refine (TotalDiamLE.of_le (S := fun x => (G x).supp) (k := (4 * r + 1) ^ 2 * (2 * r + 1) ^ 2 + 1)
      (h₁.le.trans (le_of_eq (by ring))) fun m hm => ⟨(h₂ m hm).1, fun x _ => hd x⟩).map
  · rw [← List.map_flatten]
    exact h₃.map G
  · rw [← List.map_flatten]
    exact (h₄ G ((nodup_toList _).pairwise_of_forall_ne fun x _ y _ hxy => hc x y hxy)).1

/-! ### Work space for the tiles of one color -/

namespace TileRegions
variable {L : ℕ} [NeZero L] {g R : ℕ} {Rs : List (Finset (Site L))} {Q Q' : Finset (Site L)}

/-- Different regions are far from each other. -/
theorem lt_dist (h : TileRegions g R Rs) (hQ : Q ∈ Rs) (hQ' : Q' ∈ Rs) (hne : Q ≠ Q') {x y : Site L}
    (hx : x ∈ Q) (hy : y ∈ Q') : g < Site.dist x y := by
  have h₁ : Rs.Pairwise fun Q Q' => Q ≠ Q' → ∀ x ∈ Q, ∀ y ∈ Q', g < Site.dist x y := by
    refine h.far.imp ?_
    exact fun h₂ _ => h₂
  have h₂ := List.Pairwise.forall_of_forall (R := fun Q Q' => Q ≠ Q' → ∀ x ∈ Q, ∀ y ∈ Q', g < Site.dist x y)
    (fun Q Q' h₂ hne x hx y hy => by
      rw [Site.dist_comm]
      exact h₂ hne.symm y hy x hx) (fun Q _ hne => absurd rfl hne) h₁
  exact h₂ hQ hQ' hne x hx y hy

theorem disjoint (h : TileRegions g R Rs) (hQ : Q ∈ Rs) (hQ' : Q' ∈ Rs) (hne : Q ≠ Q') : Disjoint Q Q' :=
  disjoint_left.mpr fun x hx hx' => by
    have := h.lt_dist hQ hQ' hne hx hx'
    rw [Site.dist_self] at this
    omega

/-- Gates on the regions of one color form a layer, so they commute. -/
theorem disjointLayer {q : ℕ} {T : List (Gate (Site L) q)} (h : TileRegions g R (T.map Gate.supp)) :
    DisjointLayer T :=
  (List.pairwise_map.mp h.far).imp fun {t t'} h₁ => disjoint_left.mpr fun x hx hx' => by
    have := h₁ x hx x hx'
    rw [Site.dist_self] at this
    omega

/-- The neighborhoods of the regions with a radius up to `g / 2` are disjoint. -/
theorem pairwise_disjoint_nbhd {τ : Type*} {l : List τ} {Q : τ → Finset (Site L)}
    (h : TileRegions g R (l.map Q)) {d : ℕ} (hd : 2 * d ≤ g) :
    l.Pairwise fun T T' => Disjoint (nbhd (Q T) d) (nbhd (Q T') d) := by
  refine (List.pairwise_map.mp h.far).imp fun {T T'} h₁ => disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x, hx, h₂⟩ := mem_nbhd.mp hz
  obtain ⟨y, hy, h₃⟩ := mem_nbhd.mp hz'
  have h₄ := h₁ x hx y hy
  have h₅ := Site.dist_triangle x z y
  rw [Site.dist_comm z y] at h₅
  omega

/-- **Free sites.** In every box with sides `n`, `R ≤ n ≤ L`, at least one twelfth of the sites lies outside
of the neighborhoods of all regions with a radius up to `g`. -/
theorem card_free_nbhd {τ : Type*} {l : List τ} {Q : τ → Finset (Site L)} (h : TileRegions g R (l.map Q))
    {d : ℕ} (hd : d ≤ g) (a b : ZMod L) (n : ℕ) (hn : R ≤ n) (hnL : n ≤ L) :
    n * n ≤ 12 * #{y ∈ box a b n n | ∀ T ∈ l, y ∉ nbhd (Q T) d} := by
  refine (h.free a b n n hn hnL hnL).trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
  obtain ⟨hx, h₁⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, fun T hT h₂ => ?_⟩
  obtain ⟨y, hy, h₃⟩ := mem_nbhd.mp h₂
  have h₄ := h₁ _ (List.mem_map_of_mem hT) y hy
  rw [Site.dist_comm] at h₄
  omega

/-- **Work sites.** For `R ≤ n ≤ L` and `12 k ≤ n²` the `g`-neighborhood of every region lies in a box with
sides `n` that contains `k` sites at distance more than `g` from all regions. -/
theorem exists_work (h : TileRegions g R Rs) {n k : ℕ} (hn : R ≤ n) (hnL : n ≤ L) (hk : 12 * k ≤ n ^ 2)
    (hQ : Q ∈ Rs) : ∃ (a b : ZMod L) (W : Finset (Site L)), nbhd Q g ⊆ box a b n n ∧
      W ⊆ box a b n n ∧ #W = k ∧ ∀ x ∈ W, ∀ Q' ∈ Rs, ∀ y ∈ Q', g < Site.dist x y := by
  obtain ⟨a, b, h₁⟩ := h.exists_box Q hQ n hn hnL
  have h₂ := h.free a b n n hn hnL hnL
  obtain ⟨W, h₃, h₄⟩ := exists_subset_card_eq (s := {x ∈ box a b n n | ∀ Q ∈ Rs, ∀ y ∈ Q, g < Site.dist x y})
    (n := k) (by rw [sq] at hk; omega)
  exact ⟨a, b, W, h₁, h₃.trans (filter_subset _ _), h₄, fun x hx => (mem_filter.mp (h₃ hx)).2⟩

/-- **Rounds.** The boxes with the work sites of different regions can overlap. The regions can be divided
into `(8 n + 1)² + 1` rounds such that the boxes of one round are disjoint. -/
theorem exists_rounds (h : TileRegions g R Rs) {n k : ℕ} (hn : R ≤ n) (hnL : n ≤ L) (hk : 12 * k ≤ n ^ 2) :
    ∃ (a b : Finset (Site L) → ZMod L) (W : Finset (Site L) → Finset (Site L))
      (round : Finset (Site L) → Fin ((8 * n + 1) ^ 2 + 1)), ∀ Q ∈ Rs, nbhd Q g ⊆ box (a Q) (b Q) n n ∧
        W Q ⊆ box (a Q) (b Q) n n ∧ #(W Q) = k ∧ (∀ x ∈ W Q, ∀ Q' ∈ Rs, ∀ y ∈ Q', g < Site.dist x y) ∧
        ∀ Q' ∈ Rs, Q ≠ Q' → round Q = round Q' →
          Disjoint (box (a Q) (b Q) n n) (box (a Q') (b Q') n n) := by
  classical
  have key : ∀ Q : Finset (Site L), ∃ (a b : ZMod L) (W : Finset (Site L)), Q ∈ Rs →
      nbhd Q g ⊆ box a b n n ∧ W ⊆ box a b n n ∧ #W = k ∧ ∀ x ∈ W, ∀ Q' ∈ Rs, ∀ y ∈ Q', g < Site.dist x y :=
    fun Q => by
      by_cases hQ : Q ∈ Rs
      · obtain ⟨a, b, W, h₁⟩ := h.exists_work hn hnL hk hQ
        exact ⟨a, b, W, fun _ => h₁⟩
      · exact ⟨0, 0, ∅, fun h => absurd h hQ⟩
  choose a b W hW using key
  let B : Finset (Site L) → Finset (Site L) := fun Q => box (a Q) (b Q) n n
  have hB : ∀ Q ∈ Rs, Q ⊆ B Q := fun Q hQ => (subset_nbhd Q g).trans (hW Q hQ).1
  have hBd : ∀ Q, ∀ x ∈ B Q, ∀ y ∈ B Q, Site.dist x y ≤ 2 * n := fun Q x hx y hy =>
    (box_diamLE _ _ n n x hx y hy).trans (by omega)
  obtain ⟨r, hr⟩ := exists_coloring_finset (fun Q Q' => ¬ Disjoint (B Q) (B Q')) Rs.toFinset
    (fun Q _ Q' _ h₁ h₂ => h₁ h₂.symm) (D := (8 * n + 1) ^ 2) fun Q hQ => by
      have hQ := List.mem_toFinset.mp hQ
      obtain ⟨x₀, hx₀⟩ := (h.boxLE Q hQ).nonempty
      refine (card_le_card_of_injOn (BlockGrouping.anchor (L := L)) (t := {y | Site.dist x₀ y ≤ 4 * n})
        (fun Q' hQ' => ?_) fun Q₁ hQ₁ Q₂ hQ₂ e => ?_).trans
          ((Site.card_ball_le x₀ (4 * n)).trans_eq (by ring_nf))
      · obtain ⟨hQ', -, h₁⟩ := mem_filter.mp hQ'
        have hQ' := List.mem_toFinset.mp hQ'
        obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp h₁
        have h₂ := hBd Q x₀ (hB Q hQ hx₀) z hz
        have h₃ := hBd Q' z hz' (BlockGrouping.anchor Q')
          (hB Q' hQ' (TileProducts.anchor_mem (h.boxLE Q' hQ').nonempty))
        have h₄ := Site.dist_triangle x₀ z (BlockGrouping.anchor Q')
        exact (mem_filter_univ _).mpr (by omega)
      · have hQ₁ := List.mem_toFinset.mp (mem_filter.mp hQ₁).1
        have hQ₂ := List.mem_toFinset.mp (mem_filter.mp hQ₂).1
        by_contra hne
        have h₁ := h.lt_dist hQ₁ hQ₂ hne (TileProducts.anchor_mem (h.boxLE Q₁ hQ₁).nonempty)
          (TileProducts.anchor_mem (h.boxLE Q₂ hQ₂).nonempty)
        rw [e, Site.dist_self] at h₁
        omega
  refine ⟨a, b, W, r, fun Q hQ => ⟨(hW Q hQ).1, (hW Q hQ).2.1, (hW Q hQ).2.2.1, (hW Q hQ).2.2.2,
    fun Q' hQ' hne e => ?_⟩⟩
  by_contra hd
  exact hr Q (List.mem_toFinset.mpr hQ) Q' (List.mem_toFinset.mpr hQ') hne hd e

end TileRegions

/-! ### Blocks for tile gates -/

/-- **Blocks for tile gates.** Suppose that the changes of the gates `g` within the tile have blocks at the
scales `a g` up to the errors `δ g`. Then the changes of the tile gate and of its inverse have blocks at the
scale `α` up to the error `ε`, if `18 ∑ a g ≤ α ≤ 1` and `18 ∑ δ g ≤ ε ≤ 1`. The cost is polynomial in the
cost `T` of the given blocks and in the number `n` of the gates within the tile, with constants that depend
only on `q`. -/
theorem IsTileGate.exists_blockGate (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {l : List (Gate V q)} {t : Gate V q}, IsTileGate l t →
      ∀ {T n : ℕ} {a δ : Gate V q → ℝ} {α ε : ℝ},
        (∀ g ∈ gatesWithin l t.supp, BlockGate T (δ g) (a g) g) → #t.supp ≤ T →
        (gatesWithin l t.supp).length ≤ n → 0 < α → α ≤ 1 → ε ≤ 1 →
        18 * ((gatesWithin l t.supp).map a).sum ≤ α → 18 * ((gatesWithin l t.supp).map δ).sum ≤ ε →
        BlockGate (C * (T + n + 1) ^ K) ε α t := by
  obtain ⟨C₁, K₁, h₁⟩ := BlockGate.exists_group.{u} q hq
  obtain ⟨C₂, K₂, h₂⟩ := BlockGate.exists_group_uniform.{u} q hq
  refine ⟨C₂ * (C₁ + 3) ^ K₂, K₁ * K₂, ?_⟩
  intro V _ _ l t ⟨l₁, l₂, hl₁, hl₂, e₁, e₂⟩ T n a δ α ε hB hT hn hα hα₁ hε₁ ha hδ
  have hδ₀ : ∀ g ∈ gatesWithin l t.supp, 0 ≤ δ g := fun g hg => (hB g hg).op.error_nonneg
  have mono : ∀ {m : List (Gate V q)} {f : Gate V q → ℝ}, m.Sublist (gatesWithin l t.supp) →
      (∀ g ∈ gatesWithin l t.supp, 0 ≤ f g) → 0 ≤ (m.map f).sum ∧
        (m.map f).sum ≤ ((gatesWithin l t.supp).map f).sum := fun {m f} hm hf =>
    ⟨List.sum_nonneg fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact hf g (hm.subset hg), (hm.map f).sum_le_sum fun x hx => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact hf g hg⟩
  -- the two products
  have hsub : ∀ {m : List (Gate V q)}, m.Sublist (gatesWithin l t.supp) → ∀ g ∈ m, g.supp ⊆ t.supp :=
    fun hm g hg => (mem_gatesWithin.mp (hm.subset hg)).2
  have key : ∀ {m : List (Gate V q)} (hm : m.Sublist (gatesWithin l t.supp)),
      BlockGate (C₁ * (T + n + 1) ^ K₁) (ε / 6) (α / 6) (Gate.group t.supp m (hsub hm)) := fun {m} hm => by
    obtain ⟨a₀, a₁⟩ := mono hm fun g hg => (hB g hg).pos.le
    obtain ⟨d₀, d₁⟩ := mono hm hδ₀
    have exp3 : ∀ {x : ℝ}, x ≤ 1 → Real.exp x ≤ 3 := fun hx =>
      (Real.exp_le_exp.mpr hx).trans (by linarith [Real.exp_one_lt_d9])
    refine h₁ (hsub hm) (fun g hg => hB g (hm.subset hg)) hT (hm.length_le.trans hn) (by positivity) ?_ ?_
    · calc _ ≤ (m.map a).sum * 3 := mul_le_mul_of_nonneg_left (exp3 (by linarith)) a₀
        _ ≤ _ := by linarith
    · rw [List.sum_map_add]
      calc _ ≤ (m.map δ).sum * 3 := mul_le_mul_of_nonneg_left (exp3 (by linarith)) d₀
        _ ≤ _ := by linarith
  let G₁ : Gate V q := Gate.group t.supp l₁ (hsub hl₁)
  let G₂ : Gate V q := Gate.group t.supp l₂ (hsub (hl₂.trans hl₁))
  have k₁ : BlockGate (C₁ * (T + n + 1) ^ K₁) (ε / 6) (α / 6) G₁ := key hl₁
  have k₂ : BlockGate (C₁ * (T + n + 1) ^ K₁) (ε / 6) (α / 6) G₂.symm := (key (hl₂.trans hl₁)).symm
  have o₁ : gprod [G₁, G₂.symm] = t.op := by
    rw [e₁, gprod_cons, gprod_singleton]
    rfl
  have o₂ : ginv [G₁, G₂.symm] = t.inv := by
    rw [e₂, ginv_cons, ginv_singleton]
    rfl
  -- their quotient
  have hε : 0 ≤ ε := by linarith [(mono (List.Sublist.refl _) hδ₀).1]
  have hpair : ∀ g ∈ [G₁, G₂.symm], g = G₁ ∨ g = G₂.symm := fun g hg => by simpa using hg
  have k := h₂ (S := t.supp) (l := [G₁, G₂.symm]) (n := 2)
    (fun g hg => by rcases hpair g hg with rfl | rfl <;> exact Subset.rfl)
    (fun g hg => by rcases hpair g hg with rfl | rfl; exacts [k₁, k₂])
    k₁.card_le le_rfl one_le_two (by positivity) (by positivity) (by push_cast; linarith)
  have hcost : C₂ * (C₁ * (T + n + 1) ^ K₁ + 2 + 1) ^ K₂ ≤ C₂ * (C₁ + 3) ^ K₂ * (T + n + 1) ^ (K₁ * K₂) := by
    have h₃ : 1 ≤ (T + n + 1) ^ K₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [mul_assoc, pow_mul, ← mul_pow]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [add_mul]
    omega
  have k := k.mono hcost (le_of_eq (show 3 * ((2 : ℕ) : ℝ) * (ε / 6) = ε by push_cast; ring))
  rw [show 3 * ((2 : ℕ) : ℝ) * (α / 6) = α by push_cast; ring] at k
  exact ⟨k.card_le, by rw [← o₁]; exact k.op, by rw [← o₂]; exact k.inv⟩

end GibbsDepth
