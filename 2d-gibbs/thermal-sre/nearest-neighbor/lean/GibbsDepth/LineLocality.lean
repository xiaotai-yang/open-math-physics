import GibbsDepth.LineLocalityAux

/-!
# Locality near a line of gates (Lemma 17)

One theorem for all comparisons of a real-time evolution with a restricted evolution, after a similarity by a
product of gates. The Hamiltonian contains ordinary terms and large terms of arbitrary norm and range.

## Setting

* `CoreHam`: the ordinary terms `H.term Z`, `Z ∈ F`, of an interaction, and Hermitian operators `big i` on
  sets `core i`. `P.total` is the sum of all terms, and `P.ham Ω` is the sum of the terms inside `Ω`.
* `P.near S₀ l` is the region `Ω_l`: the sites at distance at most `l` from `S₀` or from a core. The set `S₀`
  may have any size and shape. It contains the support of the evolved operator `Y`. It can be larger than this
  support, so one region serves all operators near the same end.
* `P.IsCut C₀ T S₀ l₀ E`: the region `E` contains the part of `Ω_{l₀}` that matters for the evolution up to
  the time `T`. This holds for `E ⊇ Ω_{l₀}` (`isCut_near`), for `E ⊇ thicken S₀ l₀` if `S₀` is far from the
  cores (`isCut_thicken`), and in general for every region which contains the levels up to `k` of a level
  function `τ` with walls of strength `g` between the levels, where `k ≥ C₀ (1 + g) T l₀` (`Walls`). The level
  function can count the dividing lines between a site and the end of a line. For all terms of height at most
  `h` near such an end take for `S₀` the sites near the end of height at most `h`, `l₀ = 3 h`, and for `E` the
  sites of height at most `4 h` between two dividing lines. Here the height is the distance to the cores.
* `SimilarityCost`: the similarity `D ↦ Mi D M` costs at most `κ l` on `Ω_l` for `l₀ ≤ l ≤ l₁`, and `κ ρ` for
  every far cell of side `ρ ~ l₁`. For a list `N` of gates `M = gprod N`, `Mi = ginv N`, and the costs of the
  gates that are hit are summed, see `ConeCost`. For `Patchwork.pull`, the similarity in the errors of a
  regular amplitude, the cost is given by `Patchwork.norm_pull_le`.
* `LineScale`: the relations between the parameters.

## Results

* `CoreHam.similarity_locality`: the difference of the two evolutions is at most `‖Y‖ e^{-c₀ l₀ log l₀}` after
  the similarity. Both Hamiltonians may contain one more operator `A` of arbitrary norm on `S₀`, for instance
  a partly restored term.
* `CoreHam.similarity_locality_self`: Eq. (247). If the similarity fixes the operators on `E`, it hardly
  changes the evolution.
* `CoreHam.line_locality`, `CoreHam.line_locality_ordinary`, `CoreHam.line_locality_term` and
  `CoreHam.line_locality_self`: the same for a list of gates.
* `CoreHam.norm_evo_total_sub_le`, `CoreHam.line_locality_commutator`: the versions without a similarity.
* `CoreHam.Walls.norm_evo_sub_le`: the estimate for the walls alone.
* `exists_line_locality`: the main theorem with constants `C₀`, `c₀` that depend only on the range.

## The proof

The region grows through the radii `2^j l₀` up to `l₁`. Two consecutive evolutions differ by ordinary terms at
the boundary. Each of them is evolved backwards in an ordinary neighborhood, so the large terms do not enter
(`norm_evo_ham_sub_le`). The error `e^{-c l log l}` beats the cost `e^{4 κ l}` of the similarity. The last
step from `Ω_{l₁}` to all terms uses a weighted norm. Its cells are the tiles far from `S₀` and from the
cores, and all other tiles together count as one cell. So the cost near the cores is paid only once
(`wnorm_evo_ham_sub_le`). This replaces the expansion (248).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The setting -/

/-- **A Hamiltonian with large terms.** The ordinary terms are `H.term Z` for `Z ∈ F`. The large terms are
Hermitian operators `big i` of arbitrary norm on sets `core i` of arbitrary size. -/
structure CoreHam (L q r₀ : ℕ) [NeZero L] (b : ℝ) (B : Type*) where
  /-- The interaction that contains the ordinary terms. -/
  H : Interaction L q r₀ b
  /-- The supports of the ordinary terms that are present. -/
  F : Finset (Finset (Site L))
  /-- The supports of the large terms. -/
  core : B → Finset (Site L)
  /-- The large terms. -/
  big : B → Op (Site L) q
  herm : ∀ i, (big i).IsHermitian
  supp : ∀ i, SupportedOn (core i) (big i)

namespace CoreHam

section Definitions
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)

/-- The sum of the terms inside a region. -/
def ham (Ω : Finset (Site L)) : Op (Site L) q :=
  ∑ Z ∈ P.F with Z ⊆ Ω, P.H.term Z + ∑ i with P.core i ⊆ Ω, P.big i

/-- The sum of all terms. -/
def total : Op (Site L) q := ∑ Z ∈ P.F, P.H.term Z + ∑ i, P.big i

/-- The union of the cores. -/
def cores : Finset (Site L) := univ.biUnion P.core

/-- The region `Ω_l`: the `l`-neighborhood of `S₀` and of the cores. -/
def near (S₀ : Finset (Site L)) (l : ℕ) : Finset (Site L) := thicken S₀ l ∪ thicken P.cores l

/-- **A region cut at walls.** Let `U = Ω_{l₀}` be the `l₀`-neighborhood of `S₀` and of the cores. The level
function `τ` vanishes on `S₀`, is constant on every core and changes by at most one on every ordinary term
inside `U`. For `j < k` the ordinary terms inside `U` that meet the levels `j` and `j + 1` form a wall of
total norm at most `g`. The region `E` contains the part of `U` with the levels up to `k`. -/
structure Walls (S₀ E : Finset (Site L)) (l₀ : ℕ) (τ : Site L → ℕ) (k : ℕ) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  start : ∀ x ∈ S₀, τ x = 0
  core : ∀ i, ∀ x ∈ P.core i, ∀ y ∈ P.core i, τ x = τ y
  term : ∀ Z ∈ P.F, Z ⊆ P.near S₀ l₀ → P.H.term Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, τ x ≤ τ y + 1
  wall : ∀ j < k, ∑ Z ∈ P.F with Z ⊆ P.near S₀ l₀ ∧ (∃ x ∈ Z, τ x = j) ∧ ∃ y ∈ Z, τ y = j + 1,
    ‖P.H.term Z‖ ≤ g
  contains : ∀ x ∈ P.near S₀ l₀, τ x ≤ k → x ∈ E

/-- **The regions of the restricted evolution.** The region `E` is cut at `k` walls of strength `g`, where `k`
is at least a multiple of `(1 + g) T l₀`. If there are no walls, `g = 0` and `k` is arbitrary, see
`isCut_near`, `isCut_of_separated` and `isCut_thicken`. -/
def IsCut (C₀ T : ℝ) (S₀ : Finset (Site L)) (l₀ : ℕ) (E : Finset (Site L)) : Prop :=
  ∃ (τ : Site L → ℕ) (k : ℕ) (g : ℝ), P.Walls S₀ E l₀ τ k g ∧ C₀ * (1 + g) * T * l₀ ≤ k

end Definitions

end CoreHam

/-- **The cost of a similarity near a line.** The map `D ↦ Mi D M` increases the norm of an operator on `X` at
most by the factor `e^{2 cost X}`. The sets `Ω l` are neighborhoods of radius `l`, in the applications
`P.near S₀`. For the radii between `l₀` and `l₁` the cost on `Ω l` is at most `κ l`. Beyond the radius `l₁`
one of the following holds.

* The cost is at most `κ l₁` for all operators.
* The neighborhood `Ω l₁` contains the region `W` of the ordinary terms.
* For tiles of a side `ρ = L / n` between `l₁ / 64` and `l₁ / 5`, the cost on any set `X` is at most `κ l₁`
  and in addition `κ ρ` for every tile that `X` meets outside of `Ω (l₁ / 2)`. -/
structure SimilarityCost {L q : ℕ} [NeZero L] (Ω : ℕ → Finset (Site L)) (W : Finset (Site L))
    (M Mi : Op (Site L) q) (cost : Finset (Site L) → ℝ) (κ : ℝ) (l₀ l₁ : ℕ) : Prop where
  le : l₀ ≤ l₁
  bound : ∀ (X : Finset (Site L)) (D : Op (Site L) q), SupportedOn X D →
    ‖Mi * D * M‖ ≤ ‖D‖ * Real.exp (2 * cost X)
  near : ∀ l, l₀ ≤ l → l ≤ l₁ → cost (Ω l) ≤ κ * l
  far : (∀ D : Op (Site L) q, ‖Mi * D * M‖ ≤ ‖D‖ * Real.exp (2 * (κ * l₁))) ∨ W ⊆ Ω l₁ ∨
    ∃ n : ℕ, l₁ ≤ 64 * (L / n) ∧ 5 * (L / n) ≤ l₁ ∧ ∀ X : Finset (Site L),
      cost X ≤ κ * l₁ + κ * (L / n : ℕ) * #(cellsMeeting L n (X \ Ω (l₁ / 2)))

/-- **The cost of the gates near a line.** For the radii between `l₀` and `l₁` the gates of `N` in the cone of
`Ω l` have total cost at most `κ l`. Beyond the radius `l₁` one of the following holds.

* All gates together cost at most `κ l₁`.
* The neighborhood `Ω l₁` contains the region `W` of the ordinary terms.
* For tiles of a side `ρ = L / n` between `l₁ / 64` and `l₁ / 5`, the gates in the cone of any set `X` cost at
  most `κ l₁` and in addition `κ ρ` for every tile that `X` meets outside of `Ω (l₁ / 2)`. -/
structure ConeCost {L q : ℕ} [NeZero L] (Ω : ℕ → Finset (Site L)) (W : Finset (Site L))
    (N : List (Gate (Site L) q)) (c : Gate (Site L) q → ℝ) (κ : ℝ) (l₀ l₁ : ℕ) : Prop where
  le : l₀ ≤ l₁
  gate : ∀ g ∈ N, g.CostLE (c g)
  near : ∀ l, l₀ ≤ l → l ≤ l₁ → ((hit N (Ω l)).map c).sum ≤ κ * l
  far : (N.map c).sum ≤ κ * l₁ ∨ W ⊆ Ω l₁ ∨
    ∃ n : ℕ, l₁ ≤ 64 * (L / n) ∧ 5 * (L / n) ≤ l₁ ∧ ∀ X : Finset (Site L), ((hit N X).map c).sum ≤
      κ * l₁ + κ * (L / n : ℕ) * #(cellsMeeting L n (X \ Ω (l₁ / 2)))

section Cost
variable {L q : ℕ} [NeZero L] {Ω : ℕ → Finset (Site L)} {W : Finset (Site L)} {N : List (Gate (Site L) q)}
  {c : Gate (Site L) q → ℝ} {κ : ℝ} {l₀ l₁ : ℕ}

/-- A list of gates as a similarity. -/
theorem ConeCost.similarityCost (h : ConeCost Ω W N c κ l₀ l₁) :
    SimilarityCost Ω W (gprod N) (ginv N) (fun X => ((hit N X).map c).sum) κ l₀ l₁ where
  le := h.le
  bound _ _ hD := norm_conj_le hD fun g hg => h.gate g (mem_of_mem_hit hg)
  near := h.near
  far := h.far.imp_left fun htot D => by
    have h1 := (norm_gprod_le_exp h.gate).trans (Real.exp_le_exp.mpr htot)
    have h2 := (norm_ginv_le_exp h.gate).trans (Real.exp_le_exp.mpr htot)
    calc ‖ginv N * D * gprod N‖ ≤ ‖ginv N‖ * ‖D‖ * ‖gprod N‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (κ * l₁) * ‖D‖ * Real.exp (κ * l₁) := by gcongr
      _ = _ := by rw [two_mul, Real.exp_add]; ring

theorem SimilarityCost.bound_le {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ}
    (h : SimilarityCost Ω W M Mi cost κ l₀ l₁) {X : Finset (Site L)} {D : Op (Site L) q}
    (hD : SupportedOn X D) {a : ℝ} (ha : cost X ≤ a) : ‖Mi * D * M‖ ≤ ‖D‖ * Real.exp (2 * a) :=
  (h.bound X D hD).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))

/-- The identity has no cost. -/
theorem SimilarityCost.one (Ω : ℕ → Finset (Site L)) (W : Finset (Site L)) (hκ : 0 ≤ κ) (l₀ : ℕ) :
    SimilarityCost Ω W (1 : Op (Site L) q) 1 (fun _ => 0) κ l₀ l₀ where
  le := le_rfl
  bound _ D _ := by rw [Matrix.one_mul, Matrix.mul_one, mul_zero, Real.exp_zero, mul_one]
  near _ _ _ := by positivity
  far := Or.inl fun D => by
    rw [Matrix.one_mul, Matrix.mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

end Cost

namespace CoreHam

/-! ### Terms and regions -/

section Basic
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} (P : CoreHam L q r₀ b B)

/-- The support of a term, ordinary or large. -/
def dom : Finset (Site L) ⊕ B → Finset (Site L) := Sum.elim id P.core

/-- A term, ordinary or large. -/
def op : Finset (Site L) ⊕ B → Op (Site L) q := Sum.elim P.H.term P.big

theorem op_isHermitian (a : Finset (Site L) ⊕ B) : (P.op a).IsHermitian := by
  cases a with
  | inl Z => exact P.H.hermitian Z
  | inr i => exact P.herm i

theorem supportedOn_op (a : Finset (Site L) ⊕ B) : SupportedOn (P.dom a) (P.op a) := by
  cases a with
  | inl Z => exact P.H.support Z
  | inr i => exact P.supp i

variable [Fintype B]

/-- The terms inside a region. -/
def idx (Ω : Finset (Site L)) : Finset (Finset (Site L) ⊕ B) := {a ∈ P.F.disjSum univ | P.dom a ⊆ Ω}

variable {P} in
theorem dom_subset {Ω : Finset (Site L)} {a : Finset (Site L) ⊕ B} (ha : a ∈ P.idx Ω) : P.dom a ⊆ Ω :=
  (mem_filter.mp ha).2

theorem core_subset_cores (i : B) : P.core i ⊆ P.cores := subset_biUnion_of_mem P.core (mem_univ i)

theorem inl_mem_idx {Ω Z : Finset (Site L)} : Sum.inl Z ∈ P.idx Ω ↔ Z ∈ P.F ∧ Z ⊆ Ω := by
  simp [idx, dom]

theorem inr_mem_idx {Ω : Finset (Site L)} {i : B} : Sum.inr i ∈ P.idx Ω ↔ P.core i ⊆ Ω := by
  simp [idx, dom]

theorem ham_eq_sum (Ω : Finset (Site L)) : P.ham Ω = ∑ a ∈ P.idx Ω, P.op a := by
  rw [idx, sum_filter, sum_disjSum, ham, sum_filter, sum_filter]
  rfl

theorem total_eq_ham : P.total = P.ham univ := by
  simp [total, ham]

/-- If all supports lie in `W`, all terms are inside `W`. -/
theorem ham_eq_total {W : Finset (Site L)} (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hC : ∀ i, P.core i ⊆ W) : P.ham W = P.total := by
  rw [ham, total, sum_filter, sum_filter]
  congr 1
  · refine sum_congr rfl fun Z hZ => ?_
    by_cases h0 : P.H.term Z = 0
    · rw [h0, ite_self]
    · rw [if_pos (hW Z hZ h0)]
  · exact sum_congr rfl fun i _ => if_pos (hC i)

/-- A region without cores contains only ordinary terms. -/
theorem ham_eq_ordinary {Ω : Finset (Site L)} (h : ∀ i, ¬ P.core i ⊆ Ω) :
    P.ham Ω = ∑ Z ∈ P.F with Z ⊆ Ω, P.H.term Z := by
  rw [ham, filter_false_of_mem fun i _ => h i, sum_empty, add_zero]

theorem ham_isHermitian (Ω : Finset (Site L)) : (P.ham Ω).IsHermitian := by
  rw [ham_eq_sum]; exact EvoAux.isHermitian_sum fun a _ => P.op_isHermitian a

theorem total_isHermitian : P.total.IsHermitian := by
  rw [total_eq_ham]; exact P.ham_isHermitian univ

theorem supportedOn_ham (Ω : Finset (Site L)) : SupportedOn Ω (P.ham Ω) := by
  rw [ham_eq_sum]
  exact SupportedOn.sum fun a ha => (P.supportedOn_op a).mono (dom_subset ha)

theorem supportedOn_ham_of_within {W : Finset (Site L)} (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (Ω : Finset (Site L)) : SupportedOn (P.cores ∪ W) (P.ham Ω) := by
  refine (SupportedOn.sum fun Z hZ => ?_).add (SupportedOn.sum fun i _ =>
    (P.supp i).mono ((P.core_subset_cores i).trans subset_union_left))
  by_cases h0 : P.H.term Z = 0
  · rw [h0]; exact supportedOn_zero _
  · exact (P.H.support Z).mono ((hW Z (mem_filter.mp hZ).1 h0).trans subset_union_right)

variable {S₀ : Finset (Site L)} {l l' : ℕ}

theorem mem_near {x : Site L} : x ∈ P.near S₀ l ↔ ∃ z ∈ S₀ ∪ P.cores, Site.dist x z ≤ l := by
  rw [near, mem_union, mem_thicken, mem_thicken]
  constructor
  · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    exacts [⟨z, mem_union_left _ hz, h⟩, ⟨z, mem_union_right _ hz, h⟩]
  · rintro ⟨z, hz, h⟩
    rcases mem_union.mp hz with hz | hz
    exacts [Or.inl ⟨z, hz, h⟩, Or.inr ⟨z, hz, h⟩]

theorem near_mono (h : l ≤ l') : P.near S₀ l ⊆ P.near S₀ l' :=
  union_subset_union (thicken_mono Subset.rfl h) (thicken_mono Subset.rfl h)

theorem subset_near (S₀ : Finset (Site L)) (l : ℕ) : S₀ ⊆ P.near S₀ l :=
  (subset_thicken S₀ l).trans subset_union_left

theorem cores_subset_near (S₀ : Finset (Site L)) (l : ℕ) : P.cores ⊆ P.near S₀ l :=
  (subset_thicken P.cores l).trans subset_union_right

end Basic

/-! ### Terms at the boundary of a region -/

section Step
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S₀ W : Finset (Site L)} {l : ℕ} {Y : Op (Site L) q} {t T : ℝ}

/-- **A term far from the start and from the cores.** It is evolved backwards in an ordinary neighborhood, so
the large terms do not enter. -/
theorem norm_commutator_far_le {Ω Z : Finset (Site L)} (h0 : P.H.term Z ≠ 0) {m : ℕ}
    (hm : (m + 2) * r₀ ≤ l) (hZ : ¬ Z ⊆ P.near S₀ l) (hY : SupportedOn S₀ Y) {s : ℝ} (hs : |s| ≤ T) :
    ‖evo (P.ham Ω) s (P.H.term Z) * Y - Y * evo (P.ham Ω) s (P.H.term Z)‖ ≤
      2 * ‖Y‖ * (‖P.H.term Z‖ * LineLocality.tail r₀ b T (m + 2)) := by
  classical
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hT : 0 ≤ T := (abs_nonneg s).trans hs
  obtain ⟨z₀, hz₀, hzn⟩ := not_subset.mp hZ
  -- an ordinary neighborhood of the term
  set D := thicken Z ((m + 1) * r₀) with hD
  have hDS : ∀ x ∈ D, x ∉ S₀ ∪ P.cores := by
    intro x hx hx'
    obtain ⟨z, hz, h1⟩ := mem_thicken.mp hx
    refine hzn (P.mem_near.mpr ⟨x, hx', ?_⟩)
    have h2 := P.H.range Z h0 z₀ hz₀ z hz
    have h3 := Site.dist_triangle z₀ z x
    rw [Site.dist_comm z x] at h3
    have h4 : (m + 2) * r₀ = (m + 1) * r₀ + r₀ := by ring
    omega
  have hDcore : ∀ i, Disjoint D (P.core i) := fun i => disjoint_left.mpr fun x hx hxi =>
    hDS x hx (mem_union_right _ (P.core_subset_cores i hxi))
  have hDS₀ : Disjoint D S₀ := disjoint_left.mpr fun x hx hxi => hDS x hx (mem_union_left _ hxi)
  let J : Finset (Finset (Site L) ⊕ B) := {a ∈ P.idx Ω | P.dom a ⊆ D}
  have hJD : ∀ a ∈ J, P.dom a ⊆ D := fun a ha => (mem_filter.mp ha).2
  -- a large term inside the neighborhood has an empty support
  have hempty : ∀ i, P.core i ⊆ D → P.core i = ∅ := fun i hi =>
    eq_empty_of_forall_notMem fun x hx => disjoint_left.mp (hDcore i) (hi hx) hx
  have hdiam : ∀ a ∈ J, P.op a ≠ 0 → DiamLE (P.dom a) r₀ := by
    intro a ha hne
    cases a with
    | inl Z' => exact P.H.range Z' hne
    | inr i =>
      have h1 : P.dom (Sum.inr i) = ∅ := hempty i (hJD _ ha)
      rw [h1]; exact diamLE_empty r₀
  have hstep := evo_restrict_exp (J := J) (K := P.idx Ω) (h := P.op) (S := P.dom) (X := Z) (W := D)
    (A := P.H.term Z) (b := b) (κ := (2 * r₀ + 1) ^ 2) (k₀ := m + 1) (filter_subset _ _)
    (fun a _ => P.op_isHermitian a) (fun a _ => P.supportedOn_op a) (P.H.support Z)
    (subset_thicken Z _) (fun a ha _ => hJD a ha) ?_ (Nat.one_le_pow _ _ (by omega))
    (fun a ha hne => EvoAux.card_le_of_diamLE (hdiam a ha hne)) ?_ s
  · -- the restricted evolution commutes with `Y`
    have h1 : SupportedOn D (evo (∑ a ∈ J, P.op a) s (P.H.term Z)) :=
      WeightedEvolution.supportedOn_evo
        (SupportedOn.sum fun a ha => (P.supportedOn_op a).mono (hJD a ha))
        ((P.H.support Z).mono (subset_thicken Z _)) s
    have h2 := (h1.commute hY hDS₀).eq
    rw [← ham_eq_sum] at hstep
    set E := evo (P.ham Ω) s (P.H.term Z)
    set E' := evo (∑ a ∈ J, P.op a) s (P.H.term Z)
    have e : E * Y - Y * E = (E - E') * Y - Y * (E - E') := by
      rw [Matrix.sub_mul, Matrix.mul_sub, h2]; abel
    have h3 : ‖E - E'‖ ≤ ‖P.H.term Z‖ * LineLocality.tail r₀ b T (m + 2) := by
      refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [LineLocality.tail]
      push_cast
      have h4 : (#Z : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by
        exact_mod_cast EvoAux.card_le_of_diamLE (P.H.range Z h0)
      gcongr
    rw [e]
    calc _ ≤ 2 * ‖E - E'‖ * ‖Y‖ := EvoAux.norm_commutator_le _ _
      _ ≤ 2 * (‖P.H.term Z‖ * LineLocality.tail r₀ b T (m + 2)) * ‖Y‖ := by gcongr
      _ = _ := by ring
  · -- the strength in the neighborhood
    intro x hx
    have h1 : {a ∈ P.idx Ω | x ∈ P.dom a} ⊆
        ({Z' | x ∈ Z'} : Finset (Finset (Site L))).map Function.Embedding.inl := by
      intro a ha
      obtain ⟨-, hxa⟩ := mem_filter.mp ha
      cases a with
      | inl Z' => exact mem_map_of_mem _ ((mem_filter_univ _).mpr hxa)
      | inr i => exact absurd hxa (disjoint_left.mp (hDcore i) hx)
    refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => norm_nonneg _).trans ?_
    rw [sum_map]
    exact P.H.strength x
  · -- the omitted terms are far away
    intro c hc hne k hk
    refine pathSum_eq_zero_of_dist EvoAux.site_dist_self EvoAux.site_dist_triangle
      (fun a ha h => hdiam a ha (norm_ne_zero_iff.mp h)) fun x hx y hy => ?_
    have hkm : k * r₀ ≤ m * r₀ := Nat.mul_le_mul_right r₀ (by omega)
    have hm1 : (m + 1) * r₀ = m * r₀ + r₀ := by ring
    obtain ⟨hcΩ, hcJ⟩ := mem_sdiff.mp hc
    have hcD : ¬ P.dom c ⊆ D := fun h => hcJ (mem_filter.mpr ⟨hcΩ, h⟩)
    cases c with
    | inl Z' =>
      obtain ⟨y', hy', hyD⟩ := not_subset.mp hcD
      have h1 : (m + 1) * r₀ < Site.dist y' x := by
        by_contra hle
        exact hyD (mem_thicken.mpr ⟨x, hx, not_lt.mp hle⟩)
      have h2 := P.H.range Z' hne y' hy' y hy
      have h3 := Site.dist_triangle y' y x
      rw [Site.dist_comm y x] at h3
      omega
    | inr i =>
      have h1 : (m + 1) * r₀ < Site.dist y x := by
        by_contra hle
        exact disjoint_left.mp (hDcore i) (mem_thicken.mpr ⟨x, hx, not_lt.mp hle⟩) hy
      rw [Site.dist_comm] at h1
      omega

/-- **One step.** Restricting a region `Ω` to the `l`-neighborhood of the start and of the cores hardly
changes the evolution. Only the ordinary terms at the boundary contribute. -/
theorem norm_evo_ham_sub_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (Ω : Finset (Site L)) {m : ℕ}
    (hm : (m + 2) * r₀ ≤ l) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖evo (P.ham Ω) t Y - evo (P.ham (Ω ∩ P.near S₀ l)) t Y‖ ≤
      ‖Y‖ * (2 * T * (#W * b) * LineLocality.tail r₀ b T (m + 2)) := by
  classical
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hτ := LineLocality.tail_nonneg (r₀ := r₀) hb hT (m + 2)
  set Ω' := Ω ∩ P.near S₀ l with hΩ'
  have hidx : P.idx Ω' ⊆ P.idx Ω := fun a ha =>
    mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans inter_subset_left⟩
  -- the terms of the difference are ordinary and leave the neighborhood
  have hterm : ∀ a ∈ P.idx Ω \ P.idx Ω', ∃ Z ∈ P.F, a = Sum.inl Z ∧ ¬ Z ⊆ P.near S₀ l := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
    cases a with
    | inl Z =>
      have h3 := P.inl_mem_idx.mp h1
      exact ⟨Z, h3.1, rfl, fun h => h2 (P.inl_mem_idx.mpr ⟨h3.1, subset_inter h3.2 h⟩)⟩
    | inr i => exact absurd (P.inr_mem_idx.mpr (subset_inter (P.inr_mem_idx.mp h1)
        ((P.core_subset_cores i).trans (P.cores_subset_near S₀ l)))) h2
  have h1 := norm_evo_sub_le_of_boundary (P := Y) (P.idx Ω \ P.idx Ω') P.op (P.ham_isHermitian Ω)
    (P.ham_isHermitian Ω') (by rw [ham_eq_sum, ham_eq_sum, ← sum_sdiff hidx, add_sub_cancel_right])
    (T := T) (ε := fun a => 2 * ‖Y‖ * (‖P.op a‖ * LineLocality.tail r₀ b T (m + 2))) (fun a ha s hs => by
      obtain ⟨Z, -, rfl, hZ⟩ := hterm a ha
      change ‖evo (P.ham Ω') s (P.H.term Z) * Y - Y * evo (P.ham Ω') s (P.H.term Z)‖ ≤
        2 * ‖Y‖ * (‖P.H.term Z‖ * LineLocality.tail r₀ b T (m + 2))
      by_cases h0 : P.H.term Z = 0
      · rw [h0, evo_map_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero, norm_zero]; positivity
      · exact P.norm_commutator_far_le h0 hm hZ hY hs) ht
  refine h1.trans ?_
  have h2 : ∑ a ∈ P.idx Ω \ P.idx Ω', ‖P.op a‖ ≤ #W * b := by
    have h3 := EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖P.H.term Z‖) (S := id) (X := W)
      (b := b) (fun Z _ => norm_nonneg _) fun x _ => P.H.strength x
    refine le_trans ?_ h3
    have h4 : {a ∈ P.idx Ω \ P.idx Ω' | P.op a ≠ 0} ⊆
        ({Z | (id Z ∩ W).Nonempty} : Finset (Finset (Site L))).map Function.Embedding.inl := by
      intro a ha
      obtain ⟨ha, h0⟩ := mem_filter.mp ha
      obtain ⟨Z, hZF, rfl, hZ⟩ := hterm a ha
      obtain ⟨x, hx, -⟩ := not_subset.mp hZ
      exact mem_map_of_mem _ ((mem_filter_univ _).mpr ⟨x, mem_inter.mpr ⟨hx, hW Z hZF h0 hx⟩⟩)
    rw [← sum_filter_of_ne (p := fun a => P.op a ≠ 0) fun a _ h => norm_ne_zero_iff.mp h]
    refine (sum_le_sum_of_subset_of_nonneg h4 fun _ _ _ => norm_nonneg _).trans_eq ?_
    rw [sum_map]; rfl
  calc |t| * ∑ a ∈ P.idx Ω \ P.idx Ω', 2 * ‖Y‖ * (‖P.op a‖ * LineLocality.tail r₀ b T (m + 2))
      = |t| * (2 * ‖Y‖ * ((∑ a ∈ P.idx Ω \ P.idx Ω', ‖P.op a‖) * LineLocality.tail r₀ b T (m + 2))) := by
        rw [← mul_sum, ← sum_mul]
    _ ≤ T * (2 * ‖Y‖ * (#W * b * LineLocality.tail r₀ b T (m + 2))) := by gcongr
    _ = _ := by ring

end Step

/-! ### Far cells -/

section Far
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S₀ W : Finset (Site L)} {l : ℕ} {Y : Op (Site L) q} {t T : ℝ}

/-- The deviation of an evolved operator on cells far from its support and from the cores. -/
theorem norm_dev_ham_le (Ω : Finset (Site L)) {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w)
    (hwρ : 2 * w + r₀ < L / n) {J : Finset (Fin n × Fin n)}
    (hJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ tileCell L n i, ∀ y ∈ tileCell L n j, L / n < Site.dist x y)
    (hX : ∀ i ∈ J, Disjoint (thicken (tileCell L n i) w) (S₀ ∪ P.cores)) (hY : SupportedOn S₀ Y)
    (ht : |t| ≤ T) : ‖dev (tileCell L n) J (evo (P.ham Ω) t Y)‖ ≤
      (Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1) ^ #J * ‖Y‖ :=
  P.H.norm_dev_far_add_le {Z ∈ P.F | Z ⊆ Ω} hw hwρ hJ (S₀ := S₀) (X₀ := P.cores)
    (fun i hi => (disjoint_union_right.mp (hX i hi)).1)
    (fun i hi => (disjoint_union_right.mp (hX i hi)).2) hY
    (EvoAux.isHermitian_sum fun i _ => P.herm i)
    (SupportedOn.sum fun i _ => (P.supp i).mono (P.core_subset_cores i)) ht

/-- The tiles whose `w`-neighborhood misses `X` as cells, and one more cell, the union of the other tiles. -/
def farCell (L : ℕ) [NeZero L] (n w : ℕ) (X : Finset (Site L)) : Option (Fin n × Fin n) → Finset (Site L)
  | none => (nearCells L n w X).biUnion (tileCell L n)
  | some i => if i ∈ nearCells L n w X then ∅ else tileCell L n i

theorem farCell_disjoint {n w : ℕ} {X : Finset (Site L)} (i j : Option (Fin n × Fin n)) (h : i ≠ j) :
    Disjoint (farCell L n w X i) (farCell L n w X j) := by
  have key : ∀ j, Disjoint (farCell L n w X none) (farCell L n w X (some j)) := by
    intro j
    simp only [farCell]
    split_ifs with hj
    · exact disjoint_empty_right _
    · rw [disjoint_biUnion_left]
      exact fun i hi => tileCell_disjoint fun e => hj (e ▸ hi)
  cases i with
  | none =>
    cases j with
    | none => exact absurd rfl h
    | some j => exact key j
  | some i =>
    cases j with
    | none => exact (key i).symm
    | some j =>
      simp only [farCell]
      split_ifs
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_right _
      · exact tileCell_disjoint fun e => h (congrArg some e)

/-- **The weighted norm of the difference of two evolutions.** The cells are the tiles far from the start and
from the cores, and all other tiles together count as one cell. -/
theorem wnorm_evo_ham_sub_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (Ω₁ Ω : Finset (Site L))
    {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) (hY : SupportedOn S₀ Y) {κ : ℝ}
    (hκ : 0 ≤ κ) (ht : |t| ≤ T) {ζ η : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζ : Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 ≤ ζ ^ 32) (hη : 0 ≤ η)
    (hd : ‖evo (P.ham Ω₁) t Y - evo (P.ham Ω) t Y‖ ≤ η * ‖Y‖) :
    (cellWeight (farCell L n w (S₀ ∪ P.cores)) hκ).wnorm
        (evo (P.ham Ω₁) t Y - evo (P.ham Ω) t Y) ≤
      √η * (1 + 2 * Real.exp κ) * (1 + 2 * Real.exp κ * ζ) ^ (#W + 1) * (2 * ‖Y‖) := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hz : 0 ≤ Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (farRate_nonneg hb r₀ _ m hT)) hT))
  have hE := Real.exp_pos κ
  set X := S₀ ∪ P.cores with hX
  -- the cells that cover the support
  let K : Finset (Option (Fin n × Fin n)) :=
    insert none ((cellsMeeting L n W \ nearCells L n w X).map Function.Embedding.some)
  have hKc : #K ≤ #W + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [card_map]
    exact (card_le_card sdiff_subset).trans (card_cellsMeeting_le n W)
  have hD : SupportedOn (X ∪ W) (evo (P.ham Ω₁) t Y - evo (P.ham Ω) t Y) := by
    have h1 : ∀ Ω, SupportedOn (X ∪ W) (evo (P.ham Ω) t Y) := fun Ω =>
      WeightedEvolution.supportedOn_evo ((P.supportedOn_ham_of_within hW Ω).mono
        (union_subset_union_left subset_union_right))
        (hY.mono (subset_union_left.trans subset_union_left)) t
    exact (h1 _).sub (h1 _)
  have hcover : X ∪ W ⊆ K.biUnion (farCell L n w X) := by
    intro x hx
    obtain ⟨i, -, hxi⟩ := mem_biUnion.mp (subset_biUnion_cellsMeeting hn (L := L) univ (mem_univ x))
    by_cases hi : i ∈ nearCells L n w X
    · exact mem_biUnion.mpr ⟨none, mem_insert_self _ _, mem_biUnion.mpr ⟨i, hi, hxi⟩⟩
    · have h1 : Disjoint (thicken (tileCell L n i) w) X := by
        by_contra h; exact hi ((mem_filter_univ i).mpr h)
      have h2 : x ∉ X := disjoint_left.mp h1 (subset_thicken _ _ hxi)
      have h3 : x ∈ W := (mem_union.mp hx).resolve_left h2
      refine mem_biUnion.mpr ⟨some i, mem_insert_of_mem (mem_map_of_mem _ (mem_sdiff.mpr
        ⟨(mem_filter_univ i).mpr (not_disjoint_iff.mpr ⟨x, hxi, h3⟩), hi⟩)), ?_⟩
      simp only [farCell]
      rwa [if_neg hi]
  have h1 := wnorm_le_of_dev_of_small (Kc := 16) (N := ({none} : Finset (Option (Fin n × Fin n))))
    farCell_disjoint hκ hD hcover hz hζ0 hζ1 (hζ.trans_eq (pow_mul ζ 2 16)) (B := 2 * ‖Y‖)
    (by positivity) hη (hd.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Y]) hη))
    fun S hS => by
      -- the far cells in `S`
      obtain ⟨J, hJS, hc, hJ1, hJ2⟩ := WeightedEvolution.exists_far_cells hn w X (eraseNone S)
      have hJS' : J.map Function.Embedding.some ⊆ S := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
        exact mem_eraseNone.mp (hJS hi)
      refine ⟨J.map Function.Embedding.some, hJS', ?_, ?_⟩
      · rw [card_map]
        refine le_trans ?_ hc
        refine (card_le_card fun a ha => ?_).trans_eq (card_map Function.Embedding.some)
        obtain ⟨haS, haN⟩ := mem_sdiff.mp ha
        cases a with
        | none => exact absurd (mem_singleton_self _) haN
        | some i =>
          refine mem_map_of_mem _ (mem_sdiff.mpr ⟨mem_eraseNone.mpr haS, ?_⟩)
          rcases mem_insert.mp (hS haS) with h | h
          · exact absurd h (Option.some_ne_none i)
          · obtain ⟨j, hj, hji⟩ := mem_map.mp h
            obtain rfl : j = i := Option.some_injective _ hji
            exact (mem_sdiff.mp hj).2
      · rw [card_map, WeightedEvolution.dev_map, LineLocality.dev_congr (C' := tileCell L n) fun i hi => ?_,
          WeightedEvolution.dev_sub]
        · exact (norm_sub_le _ _).trans ((add_le_add (P.norm_dev_ham_le Ω₁ hw hwρ hJ1 hJ2 hY ht)
            (P.norm_dev_ham_le Ω hw hwρ hJ1 hJ2 hY ht)).trans_eq (by ring))
        · change farCell L n w X (some i) = _
          simp only [farCell]
          rw [if_neg]
          exact fun h => (mem_filter_univ i).mp h (hJ2 i hi)
  rw [card_singleton, pow_one] at h1
  refine h1.trans ?_
  gcongr
  nlinarith

/-- A tile close to the start or to a core lies in a neighborhood of them. -/
theorem tileCell_subset_near {n w : ℕ} (hn : 1 ≤ n) (hl : w + 2 * (L / n) ≤ l) {i : Fin n × Fin n}
    (hi : i ∈ nearCells L n w (S₀ ∪ P.cores)) : tileCell L n i ⊆ P.near S₀ l := by
  obtain ⟨y, hy, hyX⟩ := not_disjoint_iff.mp ((mem_filter_univ i).mp hi)
  obtain ⟨x, hx, hyx⟩ := mem_thicken.mp hy
  intro x' hx'
  refine P.mem_near.mpr ⟨y, hyX, ?_⟩
  have h1 := tile_diamLE hn (i.1, i.2) x' hx' x hx
  have h2 := Site.dist_triangle x' x y
  rw [Site.dist_comm x y] at h2
  omega

/-- **The similarity at the last step.** It costs `κ l₁`, and `κ ρ` for every tile of side `ρ = L / n` that a
support meets outside of `Ω_{l₁ / 2}`. -/
theorem norm_conj_far_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) (Ω₁ Ω : Finset (Site L))
    {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ} (hc : ∀ (X : Finset (Site L)) (D : Op (Site L) q),
      SupportedOn X D → ‖Mi * D * M‖ ≤ ‖D‖ * Real.exp (2 * cost X))
    {n m w l₁ : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) (hl₁ : 5 * (L / n) ≤ l₁)
    {κ : ℝ} (hκ : 0 ≤ κ) (hN : ∀ X : Finset (Site L), cost X ≤
      κ * l₁ + κ * (L / n : ℕ) * #(cellsMeeting L n (X \ P.near S₀ (l₁ / 2))))
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) {ζ η : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζ : Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1 ≤ ζ ^ 32) (hη : 0 ≤ η)
    (hd : ‖evo (P.ham Ω₁) t Y - evo (P.ham Ω) t Y‖ ≤ η * ‖Y‖) :
    ‖Mi * (evo (P.ham Ω₁) t Y - evo (P.ham Ω) t Y) * M‖ ≤
      Real.exp (2 * (κ * l₁)) * (√η * (1 + 2 * Real.exp (2 * (κ * (L / n : ℕ)))) *
        (1 + 2 * Real.exp (2 * (κ * (L / n : ℕ))) * ζ) ^ (#W + 1) * (2 * ‖Y‖)) := by
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hκ' : 0 ≤ 2 * (κ * (L / n : ℕ)) := by positivity
  refine (LineLocality.norm_conj_le_mul_wnorm (cellWeight (farCell L n w (S₀ ∪ P.cores)) hκ')
    (Real.exp_pos _).le (fun X D hD => ?_) _).trans (mul_le_mul_of_nonneg_left
      (P.wnorm_evo_ham_sub_le hW Ω₁ Ω hw hwρ hY hκ' ht hζ0 hζ1 hζ hη hd) (Real.exp_pos _).le)
  refine (hc X D hD).trans ?_
  -- the tiles that the set meets outside of the neighborhood are far cells
  have h1 : #(cellsMeeting L n (X \ P.near S₀ (l₁ / 2))) ≤
      #{i | ¬ Disjoint (farCell L n w (S₀ ∪ P.cores) i) X} := by
    rw [← card_map Function.Embedding.some]
    refine card_le_card fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨x, hxi, hxX⟩ := not_disjoint_iff.mp ((mem_filter_univ i).mp hi)
    obtain ⟨hxX, hxn⟩ := mem_sdiff.mp hxX
    refine (mem_filter_univ _).mpr (not_disjoint_iff.mpr ⟨x, ?_, hxX⟩)
    change x ∈ farCell L n w (S₀ ∪ P.cores) (some i)
    simp only [farCell]
    rwa [if_neg]
    exact fun h => hxn (P.tileCell_subset_near hn (by omega) h hxi)
  have h2 : 2 * cost X ≤ 2 * (κ * l₁) + 2 * (κ * (L / n : ℕ)) *
      #{i | ¬ Disjoint (farCell L n w (S₀ ∪ P.cores) i) X} := by
    have h3 := hN X
    have h4 : κ * (L / n : ℕ) * #(cellsMeeting L n (X \ P.near S₀ (l₁ / 2))) ≤ κ * (L / n : ℕ) *
        #{i | ¬ Disjoint (farCell L n w (S₀ ∪ P.cores) i) X} :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)
    linarith
  calc ‖D‖ * Real.exp (2 * cost X)
      ≤ ‖D‖ * Real.exp (2 * (κ * l₁) + 2 * (κ * (L / n : ℕ)) *
          #{i | ¬ Disjoint (farCell L n w (S₀ ∪ P.cores) i) X}) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (norm_nonneg _)
    _ = _ := by rw [Real.exp_add, cellWeight]; ring

end Far

/-! ### Regions cut at walls -/

section Walls
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] {P : CoreHam L q r₀ b B}
  {S₀ E Ω G : Finset (Site L)} {l₀ k : ℕ} {τ : Site L → ℕ} {g C₀ t T : ℝ} {Y : Op (Site L) q}

/-- Only the part of the region in `Ω_{l₀}` matters. -/
theorem Walls.inter (h : P.Walls S₀ E l₀ τ k g) : P.Walls S₀ (E ∩ P.near S₀ l₀) l₀ τ k g :=
  { h with contains := fun x hx hk => mem_inter.mpr ⟨h.contains x hx hk, hx⟩ }

/-- The estimate for one region between the levels below `k` and `Ω_{l₀}`. -/
theorem Walls.norm_sub_low_le (h : P.Walls S₀ E l₀ τ k g) (hk : 1 ≤ k) (hΩ : Ω ⊆ P.near S₀ l₀)
    (hY : SupportedOn S₀ Y) (t : ℝ) :
    ‖evo (P.ham Ω) t Y - evo (∑ a ∈ P.idx Ω with ∀ x ∈ P.dom a, τ x < k, P.op a) t Y‖ ≤
      ‖Y‖ * ((2 * g * |t|) ^ k / k.factorial) := by
  rw [ham_eq_sum]
  refine LineLocality.norm_evo_sub_le_of_levels (P.idx Ω) (fun a _ => P.op_isHermitian a)
    (fun a _ => P.supportedOn_op a) (fun a ha h0 x hx y hy => ?_) hk (fun j hj => ?_) h.start hY t
  · cases a with
    | inl Z =>
      obtain ⟨hZF, hZ⟩ := P.inl_mem_idx.mp ha
      exact h.term Z hZF (hZ.trans hΩ) h0 x hx y hy
    | inr i => exact (h.core i x hx y hy).trans_le (Nat.le_succ _)
  · have h1 : {a ∈ P.idx Ω | (∃ x ∈ P.dom a, τ x = j) ∧ ∃ y ∈ P.dom a, τ y = j + 1} ⊆
        ({Z ∈ P.F | Z ⊆ P.near S₀ l₀ ∧ (∃ x ∈ Z, τ x = j) ∧ ∃ y ∈ Z, τ y = j + 1} :
          Finset (Finset (Site L))).map Function.Embedding.inl := by
      intro a ha
      obtain ⟨haΩ, ⟨x, hx, hxj⟩, y, hy, hyj⟩ := mem_filter.mp ha
      cases a with
      | inl Z =>
        obtain ⟨hZF, hZ⟩ := P.inl_mem_idx.mp haΩ
        exact mem_map_of_mem _ (mem_filter.mpr ⟨hZF, hZ.trans hΩ, ⟨x, hx, hxj⟩, y, hy, hyj⟩)
      | inr i =>
        have := h.core i x hx y hy
        omega
    refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => norm_nonneg _).trans ?_
    rw [sum_map]
    exact h.wall j hj

/-- **The end of a line.** Cutting `Ω_{l₀}` at the walls changes the evolution by at most
`2 ‖Y‖ (2 g |t|)^k / k!`. -/
theorem Walls.norm_evo_sub_le (h : P.Walls S₀ E l₀ τ k g) (hk : 1 ≤ k) (hE : E ⊆ P.near S₀ l₀)
    (hY : SupportedOn S₀ Y) (t : ℝ) : ‖evo (P.ham (P.near S₀ l₀)) t Y - evo (P.ham E) t Y‖ ≤
      2 * ‖Y‖ * ((2 * g * |t|) ^ k / k.factorial) := by
  have h1 := h.norm_sub_low_le hk Subset.rfl hY t
  have h2 := h.norm_sub_low_le hk hE hY t
  have e : ({a ∈ P.idx (P.near S₀ l₀) | ∀ x ∈ P.dom a, τ x < k} : Finset (Finset (Site L) ⊕ B)) =
      {a ∈ P.idx E | ∀ x ∈ P.dom a, τ x < k} := by
    ext a
    simp only [idx, mem_filter]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨h3, fun x hx => h.contains x (h4 hx) (h5 x hx).le⟩, h5⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨h3, h4.trans hE⟩, h5⟩
  rw [e] at h1
  rw [norm_sub_rev] at h2
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
          (evo (∑ a ∈ P.idx E with ∀ x ∈ P.dom a, τ x < k, P.op a) t Y) _
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

/-- A larger region can be used as well. -/
theorem IsCut.mono (h : P.IsCut C₀ T S₀ l₀ E) (hE : E ⊆ Ω) : P.IsCut C₀ T S₀ l₀ Ω := by
  obtain ⟨τ, k, g, h, hk⟩ := h
  exact ⟨τ, k, g, { h with contains := fun x hx hx' => hE (h.contains x hx hx') }, hk⟩

theorem IsCut.inter (h : P.IsCut C₀ T S₀ l₀ E) : P.IsCut C₀ T S₀ l₀ (E ∩ P.near S₀ l₀) := by
  obtain ⟨τ, k, g, h, hk⟩ := h
  exact ⟨τ, k, g, h.inter, hk⟩

theorem IsCut.start_subset (h : P.IsCut C₀ T S₀ l₀ E) : S₀ ⊆ E := by
  obtain ⟨τ, k, g, h, -⟩ := h
  exact fun x hx => h.contains x (P.subset_near S₀ l₀ hx) ((h.start x hx).trans_le (Nat.zero_le k))

variable (P)

/-- A neighborhood of `S₀` that is far from the cores contains only ordinary terms. -/
theorem ham_thicken_eq_ordinary (hne : ∀ i, (P.core i).Nonempty)
    (hfar : ∀ x ∈ S₀, ∀ y ∈ P.cores, 3 * l₀ < Site.dist x y) :
    P.ham (thicken S₀ l₀) = ∑ Z ∈ P.F with Z ⊆ thicken S₀ l₀, P.H.term Z :=
  P.ham_eq_ordinary fun i hi => by
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨z, hz, h1⟩ := mem_thicken.mp (hi hx)
    have h2 := hfar z hz x (P.core_subset_cores i hx)
    rw [Site.dist_comm] at h2
    omega

/-- **Regions without walls.** If no core and no ordinary term inside `Ω_{l₀}` crosses the boundary of `G`,
the other parts of `Ω_{l₀}` can be left out. -/
theorem isCut_of_separated (C₀ T : ℝ) (hS : S₀ ⊆ G) (hcore : ∀ i, P.core i ⊆ G ∨ Disjoint (P.core i) G)
    (hterm : ∀ Z ∈ P.F, Z ⊆ P.near S₀ l₀ → P.H.term Z ≠ 0 → Z ⊆ G ∨ Disjoint Z G) :
    P.IsCut C₀ T S₀ l₀ G := by
  obtain ⟨k, hk⟩ := exists_nat_ge (C₀ * (1 + 0) * T * l₀)
  let τ : Site L → ℕ := fun x => if x ∈ G then 0 else k + 1
  have hconst : ∀ Z : Finset (Site L), Z ⊆ G ∨ Disjoint Z G → ∀ x ∈ Z, ∀ y ∈ Z, τ x = τ y := by
    rintro Z (h | h) x hx y hy
    · simp only [τ, if_pos (h hx), if_pos (h hy)]
    · simp only [τ, if_neg (disjoint_left.mp h hx), if_neg (disjoint_left.mp h hy)]
  refine ⟨τ, k, 0, ⟨le_rfl, fun x hx => if_pos (hS hx), fun i => hconst _ (hcore i),
    fun Z hZ hZU h0 x hx y hy => (hconst Z (hterm Z hZ hZU h0) x hx y hy).trans_le (Nat.le_succ _),
    fun j hj => ?_, fun x _ hx => ?_⟩, hk⟩
  · rw [filter_false_of_mem, sum_empty]
    rintro Z - ⟨-, ⟨x, -, hx⟩, y, -, hy⟩
    simp only [τ] at hx hy
    split_ifs at hx hy <;> omega
  · by_contra h
    simp only [τ, if_neg h] at hx
    omega

/-- The region `Ω_{l₀}` itself. -/
theorem isCut_near (C₀ T : ℝ) (S₀ : Finset (Site L)) (l₀ : ℕ) : P.IsCut C₀ T S₀ l₀ (P.near S₀ l₀) :=
  P.isCut_of_separated C₀ T (P.subset_near S₀ l₀)
    (fun i => Or.inl ((P.core_subset_cores i).trans (P.cores_subset_near S₀ l₀)))
    fun _ _ h _ => Or.inl h

/-- **An ordinary start.** If `S₀` is far from the cores, its own neighborhood is sufficient. -/
theorem isCut_thicken (C₀ T : ℝ) (hr : r₀ ≤ l₀) (hfar : ∀ x ∈ S₀, ∀ y ∈ P.cores, 3 * l₀ < Site.dist x y) :
    P.IsCut C₀ T S₀ l₀ (thicken S₀ l₀) := by
  refine P.isCut_of_separated C₀ T (subset_thicken S₀ l₀) (fun i => Or.inr ?_) fun Z hZ hZU h0 => ?_
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨z, hz, h1⟩ := mem_thicken.mp hx'
    have h2 := hfar z hz x (P.core_subset_cores i hx)
    rw [Site.dist_comm] at h2
    omega
  · by_contra h
    push Not at h
    obtain ⟨x, hx, hxG⟩ := not_subset.mp h.1
    obtain ⟨y, hy, hyG⟩ := not_disjoint_iff.mp h.2
    obtain ⟨z, hz, h1⟩ := mem_thicken.mp hyG
    obtain ⟨z', hz', h2⟩ := mem_thicken.mp ((mem_union.mp (hZU hx)).resolve_left hxG)
    have h3 := hfar z hz z' hz'
    have h4 := P.H.range Z h0 y hy x hx
    have h5 := Site.dist_triangle z y z'
    have h6 := Site.dist_triangle y x z'
    rw [Site.dist_comm z y] at h5
    omega

end Walls

/-! ### Assembly -/

section Assembly
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S₀ W E X : Finset (Site L)} {Y : Op (Site L) q} {t T κ : ℝ} {l₀ l₁ : ℕ}
  {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ}

/-- **Nested neighborhoods**: the radii `2^j l₀`. -/
theorem norm_conj_dyadic_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁)
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) {m : ℕ} (hm : 2 ^ m * l₀ ≤ l₁) :
    ‖Mi * (evo (P.ham (P.near S₀ (2 ^ m * l₀))) t Y - evo (P.ham (P.near S₀ l₀)) t Y) * M‖ ≤
      ‖Y‖ * (2 * Real.exp (-(l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 8))) := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hκ := hs.cost_nonneg
  have hrate := hs.rate_ge
  set u := Real.log l₀ / ((r₀ : ℝ) + 1) with hu
  set a : ℝ := l₀ * u / 8 with ha
  have hu0 : 0 ≤ u := le_trans (by positivity) hrate
  have hl1 : (1 : ℝ) ≤ l₀ := by exact_mod_cast hs.size_pos
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  have hmono : ∀ j, l₀ ≤ 2 ^ j * l₀ := fun j => Nat.le_mul_of_pos_left _ (by positivity)
  have hstep : ∀ j, ‖evo (P.ham (P.near S₀ (2 ^ (j + 1) * l₀))) t Y -
      evo (P.ham (P.near S₀ (2 ^ j * l₀))) t Y‖ ≤
        ‖Y‖ * Real.exp (5 * l₀ - (2 ^ j * l₀ : ℕ) * u / 4) := by
    intro j
    obtain ⟨m', h1, h2⟩ := hs.step_small hb (hmono j)
    have h3 := P.norm_evo_ham_sub_le hW (P.near S₀ (2 ^ (j + 1) * l₀)) h1 hY ht
    rw [inter_eq_right.mpr (P.near_mono (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right two_pos (Nat.le_succ j))))] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hsupp : ∀ j, SupportedOn (P.near S₀ (2 ^ (j + 1) * l₀))
      (evo (P.ham (P.near S₀ (2 ^ (j + 1) * l₀))) t Y - evo (P.ham (P.near S₀ (2 ^ j * l₀))) t Y) := by
    intro j
    have h1 : ∀ i ≤ j + 1, SupportedOn (P.near S₀ (2 ^ (j + 1) * l₀))
        (evo (P.ham (P.near S₀ (2 ^ i * l₀))) t Y) := fun i hi =>
      (WeightedEvolution.supportedOn_evo (P.supportedOn_ham _) (hY.mono (P.subset_near S₀ _)) t).mono
        (P.near_mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hi)))
    exact (h1 _ le_rfl).sub (h1 _ (Nat.le_succ j))
  have e : Mi * (evo (P.ham (P.near S₀ (2 ^ m * l₀))) t Y - evo (P.ham (P.near S₀ l₀)) t Y) * M =
      ∑ j ∈ range m, Mi * (evo (P.ham (P.near S₀ (2 ^ (j + 1) * l₀))) t Y -
        evo (P.ham (P.near S₀ (2 ^ j * l₀))) t Y) * M := by
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      sum_range_sub (fun j => evo (P.ham (P.near S₀ (2 ^ j * l₀))) t Y) m, pow_zero, one_mul]
  have h : ‖Mi * (evo (P.ham (P.near S₀ (2 ^ m * l₀))) t Y - evo (P.ham (P.near S₀ l₀)) t Y) * M‖ ≤
      ∑ j ∈ range m, ‖Y‖ * Real.exp (5 * l₀ - (2 ^ j * l₀ : ℕ) * u / 4) *
        Real.exp (2 * (κ * (2 ^ (j + 1) * l₀ : ℕ))) := by
    rw [e]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hj' : 2 ^ (j + 1) * l₀ ≤ l₁ := le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right two_pos (mem_range.mp hj))) hm
    exact (hM.bound_le (hsupp j) (hM.near _ (hmono _) hj')).trans
      (mul_le_mul_of_nonneg_right (hstep j) (Real.exp_pos _).le)
  refine h.trans ?_
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc ∑ j ∈ range m, ‖Y‖ * Real.exp (5 * l₀ - (2 ^ j * l₀ : ℕ) * u / 4) *
        Real.exp (2 * (κ * (2 ^ (j + 1) * l₀ : ℕ)))
      ≤ ∑ j ∈ range m, ‖Y‖ * Real.exp (-a) * (1 / 2) ^ j := by
        refine sum_le_sum fun j _ => ?_
        rw [mul_assoc, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h3 : Real.exp (-(j : ℝ)) ≤ (1 / 2) ^ j := by
          calc Real.exp (-(j : ℝ)) = Real.exp (-1) ^ j := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he j
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h5 : (1 : ℝ) + j ≤ 2 ^ j := by
          exact_mod_cast (Nat.add_comm 1 j).trans_le (Nat.lt_two_pow_self)
        push_cast
        rw [pow_succ]
        set p : ℝ := 2 ^ j with hp
        have h6 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have h7 : 200000 * (1 + κ) * (p * l₀) ≤ u * (p * l₀) :=
          mul_le_mul_of_nonneg_right hrate (by positivity)
        have h8 : (1 + j : ℝ) * a ≤ p * a := mul_le_mul_of_nonneg_right h5 (by linarith)
        have h9 : (l₀ : ℝ) ≤ p * l₀ := le_mul_of_one_le_left (by linarith) (by linarith)
        have h10 : p * a = p * l₀ * u / 8 := by rw [ha]; ring
        have h11 : (j : ℝ) ≤ j * a := le_mul_of_one_le_right h6 ha1
        have h12 : 0 ≤ κ * (p * l₀) := by positivity
        nlinarith
    _ = ‖Y‖ * Real.exp (-a) * ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ ‖Y‖ * Real.exp (-a) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (by positivity)
    _ = _ := by ring

/-- **The last step**, from a radius `l ≥ l₀` with `l₁ < 2 l` to all terms. -/
theorem norm_conj_last_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁)
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) {l : ℕ} (hl₀ : l₀ ≤ l) (hl : l₁ < 2 * l) :
    ‖Mi * (evo P.total t Y - evo (P.ham (P.near S₀ l)) t Y) * M‖ ≤
      ‖Y‖ * (12 * Real.exp (-(l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 32))) := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hκ := hs.cost_nonneg
  have hrate := hs.rate_ge
  have hvol := hs.volume_le
  set u := Real.log l₀ / ((r₀ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := le_trans (by positivity) hrate
  have hl1 : (1 : ℝ) ≤ l₀ := by exact_mod_cast hs.size_pos
  have h01 : (l₀ : ℝ) ≤ l₁ := by exact_mod_cast hM.le
  have hll : (l₁ : ℝ) ≤ 2 * l := by exact_mod_cast hl.le
  have hκl : 0 ≤ κ * l₁ := by positivity
  have c1 : 200000 * (1 + κ) * l₁ ≤ u * l₁ := mul_le_mul_of_nonneg_right hrate (by linarith)
  have c2 : (l₀ : ℝ) * u ≤ l₁ * u := mul_le_mul_of_nonneg_right h01 hu0
  have c3 : (l₁ : ℝ) * u ≤ 2 * l * u := mul_le_mul_of_nonneg_right hll hu0
  rw [P.total_eq_ham]
  set D := evo (P.ham univ) t Y - evo (P.ham (P.near S₀ l)) t Y with hD
  have hDn : ‖D‖ ≤ Real.exp (5 * l₁ - l₁ * u / 8) * ‖Y‖ := by
    obtain ⟨m', h1, h2⟩ := hs.step_small hb hl₀
    have h3 := P.norm_evo_ham_sub_le hW univ h1 hY ht
    rw [univ_inter] at h3
    refine h3.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (h2.trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
    linarith
  -- if the similarity costs `κ l₁` in total
  have key : ‖Mi * D * M‖ ≤ ‖D‖ * Real.exp (2 * (κ * l₁)) →
      ‖Mi * D * M‖ ≤ ‖Y‖ * (12 * Real.exp (-(l₀ * u / 32))) := by
    intro h
    calc _ ≤ ‖D‖ * Real.exp (2 * (κ * l₁)) := h
      _ ≤ Real.exp (5 * l₁ - l₁ * u / 8) * ‖Y‖ * Real.exp (2 * (κ * l₁)) :=
          mul_le_mul_of_nonneg_right hDn (Real.exp_pos _).le
      _ = ‖Y‖ * Real.exp (5 * l₁ - l₁ * u / 8 + 2 * (κ * l₁)) := by rw [Real.exp_add]; ring
      _ ≤ ‖Y‖ * Real.exp (-(l₀ * u / 32)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [Real.exp_pos (-(l₀ * u / 32))]
  rcases hM.far with htot | hsub | ⟨n, hn1, hn2, hX⟩
  · exact key (htot D)
  · -- the largest neighborhood contains everything
    refine key (hM.bound_le (X := P.near S₀ l₁) ?_ (hM.near l₁ hM.le le_rfl))
    have h1 : ∀ Ω, SupportedOn (P.near S₀ l₁) (evo (P.ham Ω) t Y) := fun Ω =>
      WeightedEvolution.supportedOn_evo ((P.supportedOn_ham_of_within hW Ω).mono
        (union_subset (P.cores_subset_near S₀ l₁) hsub)) (hY.mono (P.subset_near S₀ l₁)) t
    exact (h1 _).sub (h1 _)
  · -- far cells
    obtain ⟨m', h1, h2⟩ := hs.margin_small hb hM.le hn1 hn2
    have hρ : (5 : ℝ) * (L / n : ℕ) ≤ l₁ := by exact_mod_cast hn2
    have c4 : κ * (5 * (L / n : ℕ)) ≤ κ * l₁ := mul_le_mul_of_nonneg_left hρ hκ
    set κ' : ℝ := 2 * (κ * (L / n : ℕ)) with hκ'
    have hκ'0 : 0 ≤ κ' := by positivity
    set ζ := Real.exp (-(2 + κ' + Real.log ((#W : ℝ) + 2))) with hζ
    have hζ0 : 0 < ζ := Real.exp_pos _
    have hN0 : (1 : ℝ) ≤ (#W : ℝ) + 2 := by
      have : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
      linarith
    have hζ1 : ζ ≤ 1 := Real.exp_le_one_iff.mpr (by have := Real.log_nonneg hN0; linarith)
    have h3 := P.norm_conj_far_le hW univ (P.near S₀ l) hM.bound le_rfl h1 hn2 hκ hX hY ht
      hζ0.le hζ1 h2 (Real.exp_pos _).le hDn
    have h4 := WeightedEvolution.one_add_pow_le_two (κ := κ') hN0 (k := #W + 1) (by push_cast; linarith)
    refine h3.trans ?_
    have h5 : 1 + 2 * Real.exp κ' ≤ 3 * Real.exp κ' := by linarith [Real.one_le_exp hκ'0]
    have h6 : √(Real.exp (5 * l₁ - l₁ * u / 8)) = Real.exp ((5 * l₁ - l₁ * u / 8) / 2) :=
      (Real.exp_half _).symm
    have h7 := Real.exp_pos κ'
    rw [h6]
    calc _ ≤ Real.exp (2 * (κ * l₁)) * (Real.exp ((5 * l₁ - l₁ * u / 8) / 2) * (3 * Real.exp κ') * 2 *
          (2 * ‖Y‖)) := by gcongr
      _ = ‖Y‖ * (12 * Real.exp (2 * (κ * l₁) + (5 * l₁ - l₁ * u / 8) / 2 + κ')) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by norm_num)) (norm_nonneg _)
          linarith

/-- The main estimate for the terms of one family. The set `X` contains the region `E`, and the similarity is
not expensive on it. -/
theorem norm_conj_total_sub_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁)
    (hE : P.IsCut (lineConst r₀) T S₀ l₀ E) (hEX : E ⊆ X)
    (hMX : cost X ≤ κ * (100 * l₀)) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖Mi * (evo P.total t Y - evo (P.ham E) t Y) * M‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have hSE := hE.start_subset
  obtain ⟨τ, k, g, hw, hk⟩ := hE
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg P.H
  have hκ := hs.cost_nonneg
  have hrate := hs.rate_ge
  have hr := LineLocality.one_le_range r₀
  have hl1 : (1 : ℝ) ≤ l₀ := by exact_mod_cast hs.size_pos
  have e64 : lineRate r₀ * l₀ * Real.log l₀ = l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 64 := by
    rw [lineRate]; field_simp
  rw [e64]
  have hΛ : l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) ≤ l₀ * Real.log l₀ := by
    have hΛ0 : 0 ≤ Real.log l₀ := Real.log_nonneg hl1
    exact mul_le_mul_of_nonneg_left (div_le_self hΛ0 hr) (by linarith)
  have hκl : 0 ≤ κ * l₀ := by positivity
  have hul : 200000 * (1 + κ) * l₀ ≤ Real.log l₀ / ((r₀ : ℝ) + 1) * l₀ :=
    mul_le_mul_of_nonneg_right hrate (by linarith)
  -- the largest dyadic radius
  set m := Nat.log 2 (l₁ / l₀) with hm
  have hdiv : l₁ / l₀ ≠ 0 := (Nat.div_pos hM.le hs.size_pos).ne'
  have hm1 : 2 ^ m * l₀ ≤ l₁ :=
    (Nat.le_div_iff_mul_le hs.size_pos).mp (Nat.pow_log_le_self 2 hdiv)
  have hm2 : l₁ < 2 * (2 ^ m * l₀) := by
    have h := (Nat.div_lt_iff_lt_mul hs.size_pos).mp (Nat.lt_pow_succ_log_self one_lt_two (l₁ / l₀))
    rwa [pow_succ, mul_comm (2 ^ m), mul_assoc] at h
  have h1 := P.norm_conj_last_le hW hs hM hY ht (Nat.le_mul_of_pos_left _ (by positivity)) hm2
  have h2 := P.norm_conj_dyadic_le hW hs hM hY ht hm1
  -- the walls
  have h3 : ‖Mi * (evo (P.ham (P.near S₀ l₀)) t Y - evo (P.ham (E ∩ P.near S₀ l₀)) t Y) * M‖ ≤
      ‖Y‖ * (2 * Real.exp (-(l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 8))) := by
    obtain ⟨hk1, hsmall⟩ := hs.walls_small hw.nonneg hk ht
    have h4 : SupportedOn (P.near S₀ l₀)
        (evo (P.ham (P.near S₀ l₀)) t Y - evo (P.ham (E ∩ P.near S₀ l₀)) t Y) :=
      (WeightedEvolution.supportedOn_evo (P.supportedOn_ham _) (hY.mono (P.subset_near S₀ _)) t).sub
        (WeightedEvolution.supportedOn_evo ((P.supportedOn_ham _).mono inter_subset_right)
          (hY.mono (P.subset_near S₀ _)) t)
    refine (hM.bound_le h4 (hM.near l₀ le_rfl hM.le)).trans ?_
    have h5 := hw.inter.norm_evo_sub_le hk1 inter_subset_right hY t
    calc _ ≤ 2 * ‖Y‖ * Real.exp (-(l₀ * Real.log l₀ / 4)) * Real.exp (2 * (κ * l₀)) :=
          mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left hsmall (by positivity)))
            (Real.exp_pos _).le
      _ = ‖Y‖ * (2 * Real.exp (-(l₀ * Real.log l₀ / 4) + 2 * (κ * l₀))) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            zero_le_two) (norm_nonneg _)
          linarith
  -- the part of the region outside of the first neighborhood
  have h4 : ‖Mi * (evo (P.ham (E ∩ P.near S₀ l₀)) t Y - evo (P.ham E) t Y) * M‖ ≤
      ‖Y‖ * Real.exp (-(l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 8)) := by
    have h5 : ∀ Ω ⊆ E, SupportedOn X (evo (P.ham Ω) t Y) := fun Ω hΩ =>
      WeightedEvolution.supportedOn_evo ((P.supportedOn_ham Ω).mono (hΩ.trans hEX))
        (hY.mono (hSE.trans hEX)) t
    refine (hM.bound_le ((h5 _ inter_subset_left).sub (h5 E Subset.rfl)) hMX).trans ?_
    obtain ⟨m', h6, h7⟩ := hs.step_small hb le_rfl
    have h8 := P.norm_evo_ham_sub_le hW E h6 hY ht
    rw [norm_sub_rev] at h8
    calc _ ≤ ‖Y‖ * Real.exp (5 * l₀ - l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 4) *
          Real.exp (2 * (κ * (100 * l₀))) :=
          mul_le_mul_of_nonneg_right (h8.trans (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = ‖Y‖ * Real.exp (5 * l₀ - l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 4 + 2 * (κ * (100 * l₀))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
  -- the sum
  have e : Mi * (evo P.total t Y - evo (P.ham E) t Y) * M =
      (Mi * (evo P.total t Y - evo (P.ham (P.near S₀ (2 ^ m * l₀))) t Y) * M +
      Mi * (evo (P.ham (P.near S₀ (2 ^ m * l₀))) t Y - evo (P.ham (P.near S₀ l₀)) t Y) * M) +
      (Mi * (evo (P.ham (P.near S₀ l₀)) t Y - evo (P.ham (E ∩ P.near S₀ l₀)) t Y) * M +
      Mi * (evo (P.ham (E ∩ P.near S₀ l₀)) t Y - evo (P.ham E) t Y) * M) := by
    simp only [← Matrix.add_mul, ← Matrix.mul_add, sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    ((norm_add_le _ _).trans (add_le_add h3 h4))).trans ?_)
  set a : ℝ := l₀ * (Real.log l₀ / ((r₀ : ℝ) + 1)) with ha
  have ha1 : 200000 ≤ a := by rw [ha]; nlinarith
  have h5 : Real.exp (-(a / 8)) ≤ Real.exp (-(a / 32)) := Real.exp_le_exp.mpr (by linarith)
  have h6 : 17 * Real.exp (-(a / 32)) ≤ Real.exp (-(a / 64)) := by
    calc 17 * Real.exp (-(a / 32)) ≤ Real.exp (a / 64) * Real.exp (-(a / 32)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a / 64)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ = ‖Y‖ * (12 * Real.exp (-(a / 32)) + 5 * Real.exp (-(a / 8))) := by ring
    _ ≤ ‖Y‖ * Real.exp (-(a / 64)) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end Assembly

/-! ### One more term at the start -/

section WithBig
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} (P : CoreHam L q r₀ b B) {S₀ E : Finset (Site L)}
  {A : Op (Site L) q} {T : ℝ} {l₀ : ℕ}

/-- The family with one more large term `A` on the set `S₀`. -/
def withBig (S₀ : Finset (Site L)) (A : Op (Site L) q) (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) :
    CoreHam L q r₀ b (Option B) where
  H := P.H
  F := P.F
  core := fun o => o.elim S₀ P.core
  big := fun o => o.elim A P.big
  herm := fun o => by cases o with
    | none => exact hA
    | some i => exact P.herm i
  supp := fun o => by cases o with
    | none => exact hAS
    | some i => exact P.supp i

variable [Fintype B] (hA : A.IsHermitian) (hAS : SupportedOn S₀ A)

theorem withBig_total : (P.withBig S₀ A hA hAS).total = P.total + A := by
  rw [total, total, Fintype.sum_option]
  change ∑ Z ∈ P.F, P.H.term Z + (A + ∑ i, P.big i) = _
  abel

theorem withBig_ham {Ω : Finset (Site L)} (h : S₀ ⊆ Ω) :
    (P.withBig S₀ A hA hAS).ham Ω = P.ham Ω + A := by
  rw [ham, ham, sum_filter (s := (univ : Finset (Option B))), Fintype.sum_option,
    sum_filter (s := (univ : Finset B))]
  change ∑ Z ∈ P.F with Z ⊆ Ω, P.H.term Z + ((if S₀ ⊆ Ω then A else 0) +
    ∑ i, if P.core i ⊆ Ω then P.big i else 0) = _
  rw [if_pos h]
  abel

theorem withBig_near : (P.withBig S₀ A hA hAS).near S₀ = P.near S₀ := by
  funext l
  ext x
  rw [mem_near, mem_near]
  have e : S₀ ∪ (P.withBig S₀ A hA hAS).cores = S₀ ∪ P.cores := by
    ext z
    simp only [mem_union, cores, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · cases i with
        | none => exact Or.inl hi
        | some i => exact Or.inr ⟨i, hi⟩
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨some i, hi⟩
  rw [e]

variable {P} in
theorem IsCut.withBig {C₀ : ℝ} (h : P.IsCut C₀ T S₀ l₀ E) :
    (P.withBig S₀ A hA hAS).IsCut C₀ T S₀ l₀ E := by
  obtain ⟨τ, k, g, h, hk⟩ := h
  refine ⟨τ, k, g, ⟨h.nonneg, h.start, fun i => ?_, ?_, ?_, ?_⟩, hk⟩
  · cases i with
    | none => exact fun x hx y hy => (h.start x hx).trans (h.start y hy).symm
    | some i => exact h.core i
  · rw [withBig_near]; exact h.term
  · rw [withBig_near]; exact h.wall
  · rw [withBig_near]; exact h.contains

end WithBig

/-! ### Results -/

section Results
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S₀ W E : Finset (Site L)} {A Y : Op (Site L) q} {t T κ : ℝ} {l₀ l₁ : ℕ}

/-- **Locality after a similarity** (Lemma 17), for a Hamiltonian with large terms of arbitrary norm and
range. All ordinary terms lie in `W`, and `Y` is supported on `S₀`. Let `E` be a region that contains the
essential part of the `l₀`-neighborhood of `S₀` and of the cores in the sense of `IsCut`, and that lies in
their `100 l₀`-neighborhood. Let the similarity `D ↦ Mi D M` cost at most `κ` per unit length in the sense of
`SimilarityCost`. Then for `|t| ≤ T` the evolution of `Y` with all terms and the evolution with the terms
inside `E` differ by at most `‖Y‖ e^{-c₀ l₀ log l₀}` after the similarity. Both Hamiltonians may contain the
same additional operator `A` of arbitrary norm on `S₀`. The constants `C₀ = lineConst r₀` in `LineScale` and
in `IsCut` and `c₀ = lineRate r₀` depend only on the range. -/
theorem similarity_locality (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ}
    (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁) (hE : P.IsCut (lineConst r₀) T S₀ l₀ E)
    (hE' : E ⊆ P.near S₀ (min (100 * l₀) l₁)) (hA : A.IsHermitian) (hAS : SupportedOn S₀ A)
    (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖Mi * (evo (P.total + A) t Y - evo (P.ham E + A) t Y) * M‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have h1 : l₀ ≤ min (100 * l₀) l₁ := le_min (by omega) hM.le
  have h2 : cost (P.near S₀ (min (100 * l₀) l₁)) ≤ κ * (100 * l₀) := by
    refine (hM.near _ h1 (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ hs.cost_nonneg)
    exact_mod_cast min_le_left (100 * l₀) l₁
  have h := (P.withBig S₀ A hA hAS).norm_conj_total_sub_le hW hs (M := M) (Mi := Mi) (cost := cost) (l₁ := l₁)
    (by rw [withBig_near]; exact hM) (hE.withBig hA hAS) hE' h2 hY ht
  rwa [withBig_total, withBig_ham P hA hAS hE.start_subset] at h

/-- **The restriction of the evolution**, the first assertion of Lemma 17. There is no upper bound on the
region `E`. -/
theorem norm_evo_total_sub_le (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hE : P.IsCut (lineConst r₀) T S₀ l₀ E)
    (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖evo (P.total + A) t Y - evo (P.ham E + A) t Y‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have h := (P.withBig S₀ A hA hAS).norm_conj_total_sub_le hW (hs.no_cost (lineConst_pos r₀).le)
    (SimilarityCost.one _ W le_rfl l₀) (hE.withBig hA hAS) (subset_univ E) (by simp) hY ht
  rwa [withBig_total, withBig_ham P hA hAS hE.start_subset, Matrix.one_mul, Matrix.mul_one] at h

/-- **Eq. (247) for a similarity.** If the similarity fixes all operators on a region `E` as in
`similarity_locality`, it hardly changes the evolved operator. -/
theorem similarity_locality_self (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) {M Mi : Op (Site L) q} {cost : Finset (Site L) → ℝ}
    (hM : SimilarityCost (P.near S₀) W M Mi cost κ l₀ l₁) (hE : P.IsCut (lineConst r₀) T S₀ l₀ E)
    (hME : ∀ D : Op (Site L) q, SupportedOn E D → Mi * D * M = D) (hA : A.IsHermitian)
    (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖Mi * evo (P.total + A) t Y * M - evo (P.total + A) t Y‖ ≤
      2 * ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have hE₀ := hE.inter
  have h1 := P.similarity_locality hW hs hM hE₀ (inter_subset_right.trans
    (P.near_mono (le_min (by omega) hM.le))) hA hAS hY ht
  have h2 := P.norm_evo_total_sub_le hW hs hE₀ hA hAS hY ht
  have h3 : SupportedOn (E ∩ P.near S₀ l₀) (evo (P.ham (E ∩ P.near S₀ l₀) + A) t Y) :=
    WeightedEvolution.supportedOn_evo ((P.supportedOn_ham _).add (hAS.mono hE₀.start_subset))
      (hY.mono hE₀.start_subset) t
  have h4 := hME _ (h3.mono inter_subset_left)
  set K₀ := evo (P.ham (E ∩ P.near S₀ l₀) + A) t Y
  have e : Mi * evo (P.total + A) t Y * M - evo (P.total + A) t Y =
      Mi * (evo (P.total + A) t Y - K₀) * M - (evo (P.total + A) t Y - K₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h4]; abel
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Commutators with distant operators.** If `Q` acts outside of a region `E` as in
`norm_evo_total_sub_le`, the evolved operator almost commutes with `Q`. -/
theorem line_locality_commutator (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hE : P.IsCut (lineConst r₀) T S₀ l₀ E)
    (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) {Q : Op (Site L) q}
    (hQ : SupportedOn Eᶜ Q) (ht : |t| ≤ T) :
    ‖evo (P.total + A) t Y * Q - Q * evo (P.total + A) t Y‖ ≤
      2 * ‖Y‖ * ‖Q‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have h1 := P.norm_evo_total_sub_le hW hs hE hA hAS hY ht
  have h2 : SupportedOn E (evo (P.ham E + A) t Y) :=
    WeightedEvolution.supportedOn_evo ((P.supportedOn_ham _).add (hAS.mono hE.start_subset))
      (hY.mono hE.start_subset) t
  have h3 := (h2.commute hQ disjoint_compl_right).eq
  set K₀ := evo (P.ham E + A) t Y
  have e : evo (P.total + A) t Y * Q - Q * evo (P.total + A) t Y =
      (evo (P.total + A) t Y - K₀) * Q - Q * (evo (P.total + A) t Y - K₀) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h3]; abel
  rw [e]
  calc _ ≤ 2 * ‖evo (P.total + A) t Y - K₀‖ * ‖Q‖ := EvoAux.norm_commutator_le _ _
    _ ≤ 2 * (‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀))) * ‖Q‖ := by gcongr
    _ = _ := by ring

/-! #### Lists of gates -/

variable {N : List (Gate (Site L) q)} {c : Gate (Site L) q → ℝ}

/-- **Locality near a line of gates** (Lemma 17): `similarity_locality` for the product of a list `N` of
gates. -/
theorem line_locality (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hN : ConeCost (P.near S₀) W N c κ l₀ l₁)
    (hE : P.IsCut (lineConst r₀) T S₀ l₀ E) (hE' : E ⊆ P.near S₀ (min (100 * l₀) l₁))
    (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖ginv N * (evo (P.total + A) t Y - evo (P.ham E + A) t Y) * gprod N‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) :=
  P.similarity_locality hW hs hN.similarityCost hE hE' hA hAS hY ht

/-- **Eq. (247).** If all gates of `N` miss a region `E` as in `line_locality`, the similarity hardly changes
the evolved operator. -/
theorem line_locality_self (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hN : ConeCost (P.near S₀) W N c κ l₀ l₁)
    (hE : P.IsCut (lineConst r₀) T S₀ l₀ E) (hNE : ∀ g ∈ N, Disjoint g.supp E)
    (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖ginv N * evo (P.total + A) t Y * gprod N - evo (P.total + A) t Y‖ ≤
      2 * ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) :=
  P.similarity_locality_self hW hs hN.similarityCost hE (fun _ hD => conj_eq_self_of_disjoint hD hNE)
    hA hAS hY ht

/-- **An ordinary start.** If `S₀` is farther than `3 l₀` from all cores, the terms in the `l₀`-neighborhood
of `S₀` are sufficient. They are ordinary by `ham_thicken_eq_ordinary`. For Eq. (247) use `isCut_thicken` in
`line_locality_self`. -/
theorem line_locality_ordinary (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hN : ConeCost (P.near S₀) W N c κ l₀ l₁)
    (hfar : ∀ x ∈ S₀, ∀ y ∈ P.cores, 3 * l₀ < Site.dist x y)
    (hA : A.IsHermitian) (hAS : SupportedOn S₀ A) (hY : SupportedOn S₀ Y) (ht : |t| ≤ T) :
    ‖ginv N * (evo (P.total + A) t Y - evo (P.ham (thicken S₀ l₀) + A) t Y) * gprod N‖ ≤
      ‖Y‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) :=
  P.line_locality hW hs hN (P.isCut_thicken _ T hs.range_le hfar) (subset_union_left.trans
    (P.near_mono (le_min (by omega) hN.le))) hA hAS hY ht

/-- **A partly restored term.** The form of `line_locality` for the errors of a regular amplitude, where the
term `H.term Z₀` is present with a coefficient `w` and is also the operator that evolves. -/
theorem line_locality_term (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b T κ l₀ #W) (hN : ConeCost (P.near S₀) W N c κ l₀ l₁)
    (hE : P.IsCut (lineConst r₀) T S₀ l₀ E) (hE' : E ⊆ P.near S₀ (min (100 * l₀) l₁))
    {Z₀ : Finset (Site L)} (hZ₀ : Z₀ ⊆ S₀) (w : ℝ) (ht : |t| ≤ T) :
    ‖ginv N * (evo (P.total + (w : ℂ) • P.H.term Z₀) t (P.H.term Z₀) -
        evo (P.ham E + (w : ℂ) • P.H.term Z₀) t (P.H.term Z₀)) * gprod N‖ ≤
      ‖P.H.term Z₀‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) := by
  have h1 := (P.H.support Z₀).mono hZ₀
  refine P.line_locality hW hs hN hE hE' ?_ (h1.smul _) h1 ht
  rw [IsHermitian, conjTranspose_smul, (P.H.hermitian Z₀).eq, Complex.star_def, Complex.conj_ofReal]

end Results

end CoreHam

/-- **Locality near a line, with constants that depend only on the range.** This is `CoreHam.line_locality`
with `C₀ = lineConst r₀` and `c₀ = lineRate r₀`. -/
theorem exists_line_locality (r₀ : ℕ) : ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
      {S₀ W E : Finset (Site L)} {T κ : ℝ} {l₀ l₁ : ℕ} {N : List (Gate (Site L) q)}
      {c : Gate (Site L) q → ℝ} {A Y : Op (Site L) q} {t : ℝ},
      (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W) → LineScale C₀ b T κ l₀ #W →
      ConeCost (P.near S₀) W N c κ l₀ l₁ → P.IsCut C₀ T S₀ l₀ E → E ⊆ P.near S₀ (min (100 * l₀) l₁) →
      A.IsHermitian → SupportedOn S₀ A → SupportedOn S₀ Y → |t| ≤ T →
      ‖ginv N * (evo (P.total + A) t Y - evo (P.ham E + A) t Y) * gprod N‖ ≤
        ‖Y‖ * Real.exp (-(c₀ * l₀ * Real.log l₀)) :=
  ⟨lineConst r₀, lineRate r₀, lineConst_pos r₀, lineRate_pos r₀,
    fun P _ _ _ _ _ _ _ _ _ _ _ _ hW hs hN hE hE' hA hAS hY ht =>
      P.line_locality hW hs hN hE hE' hA hAS hY ht⟩

end GibbsDepth
