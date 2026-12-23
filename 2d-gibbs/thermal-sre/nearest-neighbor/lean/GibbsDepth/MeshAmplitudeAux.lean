import GibbsDepth.SeamAmplitude
import GibbsDepth.OrientedBase
import GibbsDepth.MeshGeometry
import GibbsDepth.Assembly

/-!
# Tools for the amplitude on the mesh with opened disks (Section 16.2)

These are the parts of `MeshAmplitude.lean` that do not need its definitions.

**Amplitudes.** Everything here holds for arbitrary gate rules on a schedule.
* `MeshAmplitude.exact_cuts_pieces`: Eq. (251) for several cuts, with an outside factor and one factor for
  every piece. The pieces are given by predicates on the atoms. `MeshAmplitude.amp_eq_pieces` and
  `amp_eq_cprod` are factorizations without cuts.
* `MeshAmplitude.suppUnion_reached_subset_of_closed`, `suppUnion_reached_subset_of_meet`,
  `suppUnion_reached_subset_thicken`: bounds for the sets that are reached along a list of anchors.

**One opened disk.** For `S : DiskData G`, a choice `σ` of the openings and a mark `μ`:
* `DiskData.lineStart σ μ h`: the sites within `ρ₀` of the line of `μ` with heights between `w` and `2 h`.
* `DiskData.lineEnd σ μ h k`: the end region of this line. It contains the sites within `3 h` of the start or
  of a field with at most `k` mark lines in between. `DiskData.lineEnd_spec` gives its position.
* `DiskData.Inner`, `Upper`, `Lower`: the three kinds of terms inside the curve `c`, see
  `DiskData.inner_or_crosses`.
* `DiskData.not_diamLE_fld`, `fld_injective`: a field has a larger diameter than every term, and different
  fields have different supports. So the support can be used as an index.
* `DiskData.isOuter_of_disjoint`: the terms outside the curve `c` are terms of the opened disk.

**The lines along the edges.** The line of the mark `k` along the edge `e` is at `MeshData.markPos e k`. The
designated lines are those of the marks `labAt j`. The central marks are those near the middle of a face.
* `MeshData.CrossesMark`, `markStrip`, `slab`, `nearMark`: the sets that cross such a line, the sites near it,
  and the sites between two lines. The corridor is `slab e (labAt 1) (labAt 4)`.
* `MeshData.crossesMark_edgeAt_iff`, `edgeAt_coords`: the lines continue the mark lines of the two disks at
  the edge.
* `MeshData.vtx_unique`, `vtx_of_near_axis`: a site is close to at most one junction, and the sites near the
  axis of an edge are close to no other junctions than its ends.
* `MeshData.strip_disjoint`, `strip_subset_lane`, `disjoint_strip_lane`: separation of the designated lines.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open Schedule Assembly

/-! ### Technical lemmas -/

namespace MeshAmplitude

/-- If the regions that are marked or meet `U` lie in `U`, everything that is reached from a part of `U` lies
in `U`. -/
theorem suppUnion_reached_subset_of_closed {V ι : Type*} [DecidableEq V] {S : ι → Finset V} {D : ι → Prop}
    [DecidablePred D] {U : Finset V} (l : List ι) {Z : Finset V} (hZ : Z ⊆ U)
    (h : ∀ a ∈ l, D a ∨ ¬ Disjoint (S a) U → S a ⊆ U) : suppUnion S (reached S D l Z) ⊆ U := by
  induction l generalizing Z with
  | nil => simp
  | cons a l ih =>
    have h' := fun b hb => h b (List.mem_cons_of_mem a hb)
    by_cases h₁ : D a ∨ ¬ Disjoint (S a) Z
    · have h₂ : S a ⊆ U := h a List.mem_cons_self
        (h₁.imp_right fun h₂ h₃ => h₂ (disjoint_of_subset_right hZ h₃))
      rw [reached_cons_of_pos h₁, suppUnion_cons]
      exact union_subset h₂ (ih (union_subset hZ h₂) h')
    · rw [reached_cons_of_neg h₁]
      exact ih hZ h'

/-- The product over a type with one more element. -/
theorem cprod_option {J M : Type*} [Fintype J] [Monoid M] {f : Option J → M}
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod univ f = f none * cprod univ fun j => f (some j) := by
  have h₁ : (none :: (univ : Finset J).toList.map some).Nodup := List.nodup_cons.mpr
    ⟨by simp, (univ : Finset J).nodup_toList.map (Option.some_injective J)⟩
  rw [cprod_eq_prod h₁ (fun i => by cases i <;> simp) hc, List.map_cons, List.prod_cons, List.map_map]
  rfl

section Ops
variable {V ι : Type*} [DecidableEq ι] {σ : Schedule V ι} {q : ℕ} {k : σ.Ops q} {A B : ι → Prop}
  [DecidablePred A] [DecidablePred B]

/-- Only the conditions at the nonzero atoms matter. -/
theorem keep_congr_of_ne (h : ∀ a, k a ≠ 0 → (A a ↔ B a)) : k.keep A = k.keep B := by
  ext1 a
  change (if A a then k a else 0) = if B a then k a else 0
  by_cases h₀ : k a = 0
  · simp [h₀]
  · simp [h a h₀]

theorem keep_ne_zero {a : ι} (h : k.keep A a ≠ 0) : A a ∧ k a ≠ 0 := by
  by_cases hA : A a
  · rw [Ops.keep_of_pos hA] at h; exact ⟨hA, h⟩
  · exact absurd (Ops.keep_of_neg hA) h

/-- The Hamiltonian of a part of the atoms. -/
theorem keep_K : (k.keep A).K = ∑ a ∈ σ.atoms with A a, k a := (sum_filter _ _).symm

end Ops

section Amplitudes
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ : Schedule V ι}
  {L R : GateRule σ q} {k : σ.Ops q}

/-- Every amplitude is invertible. -/
theorem isUnit_amp (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) : IsUnit (L.amp R k) :=
  isUnit_op (GateRule.ampGate hL R k univ fun _ _ _ => subset_univ _)

theorem isUnit_ratio (R : GateRule σ q) (k k' : σ.Ops q) : IsUnit (R.ratio k' k) :=
  ⟨⟨R.ratio k' k, R.ratio k k', R.ratio_mul_symm k k', R.ratio_mul_symm k' k⟩, rfl⟩

/-- **Factorization over labels.** -/
theorem amp_eq_cprod (L R : GateRule σ q) {J : Type*} [Fintype J] [DecidableEq J] {X : J → Finset V}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {β : ι → J}
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → σ.S c ⊆ X (β c)) :
    L.amp R k = cprod univ fun j => L.amp R (k.keep fun c => β c = j) :=
  GateRule.amp_eq_prod_keep (univ : Finset J).nodup_toList
    ((univ : Finset J).nodup_toList.pairwise_of_forall_ne fun i _ j _ hij => hX i j hij)
    (fun c hc h₀ => ⟨by simp, h c hc h₀⟩) L R

/-- **Eq. (251) for pieces and an outside part.** The atoms with `A j c` form the piece `j` in `X j`, and
those with `A₀ c` form the outside part in `X₀`. Every nonzero atom that is not cut belongs to exactly one of
them. -/
theorem exact_cuts_pieces (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) {I J : Type*} [Fintype J]
    [DecidableEq J] {s : Finset I} {Cs : I → Finset ι} {X₀ : Finset V} {X : J → Finset V} {A₀ : ι → Prop}
    {A : J → ι → Prop} [DecidablePred A₀] [∀ j, DecidablePred (A j)]
    (hdL : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ L.reach (Cs i), a ∉ L.reach (Cs j))
    (hdR : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R.reach (Cs i), a ∉ R.reach (Cs j))
    (hC : ∀ i ∈ s, Disjoint (Cs i) σ.root) (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hX₀ : ∀ j, Disjoint X₀ (X j))
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → (∀ i ∈ s, c ∉ Cs i) → A₀ c ∨ ∃ j, A j c)
    (h₀ : ∀ c ∈ σ.atoms, k c ≠ 0 → A₀ c → σ.S c ⊆ X₀ ∧ (∀ i ∈ s, c ∉ Cs i) ∧ ∀ j, ¬ A j c)
    (h₁ : ∀ c ∈ σ.atoms, k c ≠ 0 → ∀ j, A j c → σ.S c ⊆ X j ∧ (∀ i ∈ s, c ∉ Cs i) ∧ ∀ j', A j' c → j' = j) :
    cprod s (fun i => L.ratio (k.cut (Cs i)) k) * L.amp R k = L.amp R (k.keep A₀) *
        (cprod univ fun j => L.amp R (k.keep (A j))) * cprod s (fun i => R.ratio (k.cut (Cs i)) k) ∧
      SupportedOn X₀ (L.amp R (k.keep A₀)) ∧ ∀ j, SupportedOn (X j) (L.amp R (k.keep (A j))) := by
  classical
  let β : ι → Option J := fun c => if h : ∃ j, A j c then some h.choose else none
  let Y : Option J → Finset V := fun j => j.elim X₀ X
  have hβ : ∀ c ∈ σ.atoms, k c ≠ 0 → ∀ j, A j c → β c = some j := fun c hc hne j hj => by
    have h₂ : ∃ j, A j c := ⟨j, hj⟩
    simp only [β, dif_pos h₂]
    exact congrArg some ((h₁ c hc hne j hj).2.2 _ h₂.choose_spec)
  have hβ₀ : ∀ c ∈ σ.atoms, k c ≠ 0 → A₀ c → β c = none := fun c hc hne h₂ =>
    dif_neg fun ⟨j, hj⟩ => (h₀ c hc hne h₂).2.2 j hj
  have hY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := fun i j hij => by
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some j => exact hX₀ j
    | some i =>
      cases j with
      | none => exact (hX₀ i).symm
      | some j => exact hX i j fun e => hij (congrArg some e)
  have e₁ := GateRule.exact_cuts_of_ne hL R k (vs := s.toList) (Cs := Cs) (X := Y) (β := β)
    (js := (univ : Finset (Option J)).toList)
    (s.nodup_toList.pairwise_of_forall_ne fun i hi j hj hij =>
      hdL i (mem_toList.mp hi) j (mem_toList.mp hj) hij)
    (s.nodup_toList.pairwise_of_forall_ne fun i hi j hj hij =>
      hdR i (mem_toList.mp hi) j (mem_toList.mp hj) hij)
    (fun i hi => hC i (mem_toList.mp hi)) (univ : Finset (Option J)).nodup_toList
    ((univ : Finset (Option J)).nodup_toList.pairwise_of_forall_ne fun i _ j _ hij => hY i j hij)
    fun c hc hn hne => ⟨by simp, by
      rcases h c hc hne fun i hi => hn i (mem_toList.mpr hi) with h₂ | ⟨j, hj⟩
      · rw [hβ₀ c hc hne h₂]; exact (h₀ c hc hne h₂).1
      · rw [hβ c hc hne j hj]; exact (h₁ c hc hne j hj).1⟩
  -- the pieces
  have hn : ∀ {c}, c ∉ suppUnion Cs s.toList ↔ ∀ i ∈ s, c ∉ Cs i := fun {c} => by
    simp [mem_suppUnion]
  have key : ∀ {B B' : ι → Prop} [DecidablePred B] [DecidablePred B'],
      (∀ c ∈ σ.atoms, k c ≠ 0 → (B c ↔ B' c)) → L.amp R (k.keep B) = L.amp R (k.keep B') :=
    fun {B B'} _ _ hB => GateRule.amp_congr_ops fun c hc => by
      change (if B c then k c else 0) = if B' c then k c else 0
      by_cases hne : k c = 0
      · simp [hne]
      · simp [hB c hc hne]
  have e₂ : L.amp R (k.keep fun c => c ∉ suppUnion Cs s.toList ∧ β c = none) = L.amp R (k.keep A₀) :=
    key fun c hc hne => by
      rw [hn]
      constructor
      · rintro ⟨h₂, h₃⟩
        refine (h c hc hne h₂).resolve_right fun ⟨j, hj⟩ => ?_
        rw [hβ c hc hne j hj] at h₃
        exact Option.some_ne_none j h₃
      · exact fun h₂ => ⟨(h₀ c hc hne h₂).2.1, hβ₀ c hc hne h₂⟩
  have e₃ : ∀ j, L.amp R (k.keep fun c => c ∉ suppUnion Cs s.toList ∧ β c = some j) =
      L.amp R (k.keep (A j)) := fun j => key fun c hc hne => by
    rw [hn]
    constructor
    · rintro ⟨h₂, h₃⟩
      rcases h c hc hne h₂ with h₄ | ⟨j', hj'⟩
      · rw [hβ₀ c hc hne h₄] at h₃
        exact absurd h₃.symm (Option.some_ne_none j)
      · rw [hβ c hc hne j' hj'] at h₃
        exact Option.some_injective _ h₃ ▸ hj'
    · exact fun h₂ => ⟨(h₁ c hc hne j h₂).2.1, hβ c hc hne j h₂⟩
  have s₀ : SupportedOn X₀ (L.amp R (k.keep A₀)) := GateRule.supportedOn_amp fun c hc hne =>
    (h₀ c hc (keep_ne_zero hne).2 (keep_ne_zero hne).1).1
  have s₁ : ∀ j, SupportedOn (X j) (L.amp R (k.keep (A j))) := fun j =>
    GateRule.supportedOn_amp fun c hc hne => (h₁ c hc (keep_ne_zero hne).2 j (keep_ne_zero hne).1).1
  refine ⟨?_, s₀, s₁⟩
  let F : Option J → Op V q := fun j => L.amp R (k.keep fun c => c ∉ suppUnion Cs s.toList ∧ β c = j)
  have hF : ∀ j, SupportedOn (Y j) (F j) := fun j => by
    cases j with
    | none => change SupportedOn X₀ (L.amp R _); rw [e₂]; exact s₀
    | some j => change SupportedOn (X j) (L.amp R _); rw [e₃]; exact s₁ j
  have e₄ : cprod univ F = L.amp R (k.keep A₀) * cprod univ fun j => L.amp R (k.keep (A j)) := by
    rw [cprod_option (commute_of_supp hY hF hF)]
    change L.amp R _ * _ = _
    rw [e₂]
    exact congrArg _ (cprod_congr fun j _ => e₃ j)
  rw [← e₄]
  exact e₁

end Amplitudes

/-! #### Factorizations and lists -/

/-- **Factorization without cuts.** -/
theorem amp_eq_pieces {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
    {σ : Schedule V ι} {L : GateRule σ q} (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) {J : Type*}
    [Fintype J] [DecidableEq J] {X₀ : Finset V} {X : J → Finset V} {A₀ : ι → Prop}
    {A : J → ι → Prop} [DecidablePred A₀] [∀ j, DecidablePred (A j)]
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hX₀ : ∀ j, Disjoint X₀ (X j))
    (h : ∀ c ∈ σ.atoms, k c ≠ 0 → A₀ c ∨ ∃ j, A j c)
    (h₀ : ∀ c ∈ σ.atoms, k c ≠ 0 → A₀ c → σ.S c ⊆ X₀ ∧ ∀ j, ¬ A j c)
    (h₁ : ∀ c ∈ σ.atoms, k c ≠ 0 → ∀ j, A j c → σ.S c ⊆ X j ∧ ∀ j', A j' c → j' = j) :
    L.amp R k = L.amp R (k.keep A₀) * cprod univ fun j => L.amp R (k.keep (A j)) := by
  have key := (exact_cuts_pieces hL R k (s := (∅ : Finset Unit)) (Cs := fun _ => ∅) (X₀ := X₀) (X := X)
    (A₀ := A₀) (A := A) (by simp) (by simp) (by simp) hX hX₀ (fun c hc hne _ => h c hc hne)
    (fun c hc hne hA => ⟨(h₀ c hc hne hA).1, by simp, (h₀ c hc hne hA).2⟩)
    fun c hc hne j hA => ⟨(h₁ c hc hne j hA).1, by simp, (h₁ c hc hne j hA).2⟩).1
  simpa only [cprod_empty, Matrix.one_mul, Matrix.mul_one] using key

/-- A product over a part of the index set. -/
theorem cprod_subtype {I M : Type*} [DecidableEq I] [Monoid M] (s : Finset I) {f : I → M}
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) : cprod univ (fun i : {i // i ∈ s} => f i.1) = cprod s f := by
  rw [cprod_eq_prod (L := (univ : Finset {i // i ∈ s}).toList.map Subtype.val)
    ((univ : Finset {i // i ∈ s}).nodup_toList.map Subtype.val_injective) (fun i => by simp) hc, List.map_map]
  rfl

/-- If all marked positions and all positions that meet `Z` also meet `W`, the positions reached from `Z` are
reached from `W` without marks. -/
theorem suppUnion_reached_subset_of_meet {V ι : Type*} [DecidableEq V] {S : ι → Finset V} {D : ι → Prop}
    [DecidablePred D] (l : List ι) {Z W : Finset V}
    (h : ∀ a ∈ l, D a ∨ ¬ Disjoint (S a) Z → ¬ Disjoint (S a) W) :
    suppUnion S (reached S D l Z) ⊆ suppUnion S (reached S (fun _ => False) l W) := by
  induction l generalizing Z W with
  | nil => simp
  | cons a l ih =>
    have h' := fun b hb => h b (List.mem_cons_of_mem a hb)
    -- larger starts
    have key : ∀ {T : Finset V}, ∀ b ∈ l, D b ∨ ¬ Disjoint (S b) (Z ∪ T) → ¬ Disjoint (S b) (W ∪ T) :=
      fun {T} b hb h₁ h₂ => by
        rw [disjoint_union_right] at h₂
        rcases h₁ with h₁ | h₁
        · exact h' b hb (.inl h₁) h₂.1
        · refine h₁ (disjoint_union_right.mpr ⟨?_, h₂.2⟩)
          by_contra h₃
          exact h' b hb (.inr h₃) h₂.1
    by_cases h₁ : D a ∨ ¬ Disjoint (S a) Z
    · have h₂ := h a List.mem_cons_self h₁
      rw [reached_cons_of_pos h₁, reached_cons_of_pos (.inr h₂), suppUnion_cons, suppUnion_cons]
      exact union_subset_union Subset.rfl (ih key)
    · rw [reached_cons_of_neg h₁]
      by_cases h₂ : ¬ Disjoint (S a) W
      · rw [reached_cons_of_pos (.inr h₂), suppUnion_cons]
        refine (ih fun b hb h₃ h₄ => ?_).trans subset_union_right
        exact h' b hb h₃ (disjoint_union_right.mp h₄).1
      · rw [reached_cons_of_neg (by simpa using h₂)]
        exact ih h'

/-- **Cones along a part of the order of restoration**, for sets in the zones of the tiles of level `1`. -/
theorem suppUnion_reached_subset_thicken {L ρ₀ : ℕ} (G : Scales L ρ₀) [NeZero L] (hp : 1 ≤ G.p)
    {l : List (Finset (Site L))} (hl : l.Sublist G.order) {S : Finset (Site L) → Finset (Site L)}
    (hS : ∀ Z ∈ l, S Z ⊆ G.zone 1 (G.block 1 Z).2) (W : Finset (Site L)) :
    suppUnion S (reached S (fun _ => False) l W) ⊆ thicken W (768 * G.side 1) := by
  have h := (G.cone_subset_of_zone (q := 0) hp le_rfl (Nat.le_succ 1) hl
    (fun Z hZ => (G.mem_order.mp (hl.subset hZ)).1) (g := fun Z => Gate.idle (S Z)) hS W).1
  rw [cone_map] at h
  have e : (1 + 4 - 1) * 64 * (3 * G.side 1) = 768 * G.side 1 := by ring
  rw [e] at h
  exact subset_union_right.trans h

/-- The unitary steps form a left rule. -/
theorem stepRule_isUnitary {L ρ₀ : ℕ} (G : Scales L ρ₀) [NeZero L] (q : ℕ) :
    (G.stepRule (q := q) rapid_A).IsUnitary := flowRule_isUnitary _ _ _

theorem mem_schedule_atoms {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {Z : Finset (Site L)}
    (hZ : DiamLE Z ρ₀) : Z ∈ G.schedule.atoms := by
  rcases Nat.eq_zero_or_pos (G.lev Z) with h | h
  · exact mem_atoms_of_mem_root (G.mem_internal.mpr h)
  · exact mem_atoms_of_mem_order (G.mem_order.mpr ⟨h, hZ⟩)

end MeshAmplitude

/-! ### Terms, fields and end regions of one opened disk -/

/-- `Z` meets `X` and is not contained in it. -/
def Straddles {V : Type*} (X Z : Finset V) : Prop := ¬ Disjoint Z X ∧ ¬ Z ⊆ X

/-- A set that crosses the boundary of a union of cells is not contained in a cell. -/
theorem Straddles.lev_pos {L ρ₀ : ℕ} [NeZero L] {G : Scales L ρ₀} {X Z : Finset (Site L)}
    (h : Straddles X Z) (hX : ∀ p q, G.idx 0 p = G.idx 0 q → (p ∈ X ↔ q ∈ X)) : 0 < G.lev Z := by
  obtain ⟨p, hp, hpX⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hq, hqX⟩ := not_subset.mp h.2
  refine Nat.pos_of_ne_zero fun h₀ => hqX ?_
  exact (hX p q (G.lev_le_iff.mp h₀.le p hp q hq)).mp hpX

theorem RingData.IsOuter.nonempty {L : ℕ} {R : RingData L} {σ : R.Choice} {Z : Finset (Site L)}
    (h : R.IsOuter σ Z) : Z.Nonempty := by
  obtain ⟨p, hp, -⟩ := h.2
  exact ⟨p, hp⟩

namespace DiskData
open RingData RingGeometry

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (S : DiskData G)

/-- The union of the supports of all fields. -/
def flds (σ : S.Choice) : Finset (Site L) := univ.biUnion (S.fld σ)

/-- **The start of the line of a mark**: the sites within `ρ₀` of the line, with heights between `w` and `2 h`
above the center of the opening. -/
def lineStart (σ : S.Choice) (μ : S.Mark) (h : ℕ) : Finset (Site L) :=
  {x ∈ S.disk | S.off μ x ≤ ρ₀ ∧ (S.w : ℤ) ≤ S.elev σ μ x ∧ S.elev σ μ x ≤ 2 * h}

/-- **The end region of the line of a mark**: the sites within `3 h` of the start of the line or of a field,
with at most `k` mark lines between the site and the line. This is a region of the form `CoreHam.IsCut`. -/
def lineEnd (σ : S.Choice) (μ : S.Mark) (h k : ℕ) : Finset (Site L) :=
  {x ∈ S.disk | x ∈ thicken (S.lineStart σ μ h) (3 * h) ∪ thicken (S.flds σ) (3 * h) ∧ S.wall μ x ≤ k}

/-- The terms inside the curve `c` that cross no designated line. They are root atoms. -/
def Inner (σ : S.Choice) (Z : Finset (Site L)) : Prop :=
  DiamLE Z ρ₀ ∧ Z ⊆ S.cbox ∧ S.IsOuter σ Z ∧ ∀ l, ¬ S.Crosses (S.line l) Z

/-- The terms inside the curve `c` that cross the designated line `l` above the height `h`. -/
def Upper (σ : S.Choice) (h : ℕ) (l : Fin 4 × Fin 6) (Z : Finset (Site L)) : Prop :=
  Z ⊆ S.cbox ∧ S.IsOuter σ Z ∧ S.Crosses (S.line l) Z ∧ ∀ x ∈ Z, (h : ℤ) < S.elev σ (S.line l) x

/-- The terms inside the curve `c` that cross the designated line `l` near its end. -/
def Lower (σ : S.Choice) (h : ℕ) (l : Fin 4 × Fin 6) (Z : Finset (Site L)) : Prop :=
  Z ⊆ S.cbox ∧ S.IsOuter σ Z ∧ S.Crosses (S.line l) Z ∧ ∃ x ∈ Z, S.elev σ (S.line l) x ≤ h

end Defs

section Facts
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {S : DiskData G} {σ : S.Choice} {a b : S.Arc}
  {p q x : Site L} {Z : Finset (Site L)} {l l' : Fin 4 × Fin 6} {μ : S.Mark} {h k : ℕ}

/-! #### Fields -/

theorem fld_subset_cbox (S : DiskData G) (σ : S.Choice) (a : S.Arc) : S.fld σ a ⊆ S.cbox := fun _ hp =>
  (mem_cbox_of_mem_fld hp).1

/-- **A field has a larger diameter than an ordinary term.** -/
theorem not_diamLE_fld (S : DiskData G) (σ : S.Choice) (a : S.Arc) : ¬ DiamLE (S.fld σ a) ρ₀ := fun hd => by
  have h₀ := S.lengths
  have h₁ : S.N * S.g ≤ S.roomLen a := by
    rcases a with ⟨f, i⟩ | j
    · have h₂ := S.gap f (S.lo i) (S.hi i) (Nat.lt_succ_self _)
      simp only [roomLen]
      omega
    · simp only [roomLen]
      omega
  have h₂ : #(S.room a) ≤ #(S.fld σ a) :=
    card_le_card (subset_union_right.trans (band_union_room_subset_fld σ a))
  have h₂ := (Nat.mul_le_mul_left (S.N * S.g) h₁).trans ((S.toRingData.le_card_room a).trans h₂)
  have h₃ : 0 < #(S.fld σ a) := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) h₂
  obtain ⟨y, hy⟩ := card_pos.mp h₃
  have h₄ : #(S.fld σ a) ≤ (2 * ρ₀ + 1) ^ 2 := (card_le_card fun x hx => (mem_filter_univ x).mpr
    (hd y hy x hx)).trans (Site.card_ball_le y ρ₀)
  have h₅ : (2 * ρ₀ + 1) ^ 2 < S.N * S.g * (S.N * S.g) := by
    rw [sq]; exact Nat.mul_self_lt_mul_self (by omega)
  omega

theorem fld_nonempty (S : DiskData G) (σ : S.Choice) (a : S.Arc) : (S.fld σ a).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  exact S.not_diamLE_fld σ a (h ▸ diamLE_empty ρ₀)

/-- Different fields have different supports. -/
theorem fld_injective (S : DiskData G) (σ : S.Choice) : Function.Injective (S.fld σ) := fun a b h => by
  by_contra hab
  obtain ⟨p, hp⟩ := S.fld_nonempty σ a
  exact disjoint_left.mp (disjoint_fld σ hab) hp (h ▸ hp)

/-! #### Positions of the terms -/

/-- The used sites are close to the ring or outside. -/
theorem mem_used : p ∈ S.used ↔ p ∈ S.disk ∧ S.r ≤ S.rho p + 5 * (S.N * S.g) := mem_filter

/-- A term that crosses the boundary of the disk is not contained in a cell. -/
theorem lev_pos_of_disk (h : Straddles S.disk Z) : 0 < G.lev Z := h.lev_pos fun _ _ => mem_disk_congr

/-- A term that crosses the curve `c` is not contained in a cell. -/
theorem lev_pos_of_cbox (h : Straddles S.cbox Z) : 0 < G.lev Z := h.lev_pos fun _ _ => mem_cbox_congr

/-- A term in the disk that crosses a mark line is not contained in a cell. -/
theorem lev_pos_of_crosses (hd : Z ⊆ S.disk) (hμ : S.Crosses μ Z) : 0 < G.lev Z := by
  obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := hμ
  refine Nat.pos_of_ne_zero fun h₀ => ?_
  have h₁ := S.lengths
  have h₂ := rho_le_two_mul hd hq
  exact absurd ((pos_le_tan_congr (G.lev_le_iff.mp h₀.le q hq p hp) (by omega) μ.1 μ.2).mp hq')
    (not_le.mpr hp')

/-- The sites outside the curve `c` lie in the exterior of the ring. -/
theorem occ_of_notMem_cbox (σ : S.Choice) (hp : p ∉ S.cbox) : S.Occ σ p ∧ S.lev σ p < -1 := by
  have h₀ := S.lengths
  have h₁ : ¬ 2 * S.rho p < 2 * S.r + S.D := fun h => hp (mem_cbox_of_rho_lt h)
  obtain ⟨h₂, h₃⟩ := S.toRingData.lev_le_of_depth (σ := σ) (p := p) (m := 2) (by norm_num)
    (by exact_mod_cast (by omega : S.r + 2 * S.hmax ≤ S.rho p))
  exact ⟨h₂, by linarith⟩

/-- **Terms outside the curve `c` are terms of the opened disk.** -/
theorem isOuter_of_disjoint (σ : S.Choice) (hne : Z.Nonempty) (h : Disjoint Z S.cbox) : S.IsOuter σ Z := by
  obtain ⟨p, hp⟩ := hne
  have h₁ : ∀ q ∈ Z, S.Occ σ q ∧ S.lev σ q < -1 := fun q hq => occ_of_notMem_cbox σ (disjoint_left.mp h hq)
  exact ⟨fun q hq => (h₁ q hq).1, p, hp, (h₁ p hp).2⟩

/-- Terms that cross the curve `c` are terms of the opened disk. -/
theorem isOuter_of_straddles (σ : S.Choice) (hZ : DiamLE Z ρ₀) (h : Straddles S.cbox Z) : S.IsOuter σ Z := by
  have h₀ := S.lengths
  obtain ⟨p, hp, -⟩ := not_disjoint_iff.mp h.1
  have h₁ : ∀ q ∈ Z, S.Occ σ q ∧ S.lev σ q ≤ -2 := fun q hq => by
    have h₂ := (rho_of_cross_cbox hZ h.1 h.2 hq).1
    exact S.toRingData.lev_le_of_depth (by norm_num)
      (by exact_mod_cast (by omega : S.r + 2 * S.hmax ≤ S.rho q))
  exact ⟨fun q hq => (h₁ q hq).1, p, hp, by linarith [(h₁ p hp).2]⟩

theorem subset_disk_of_straddles (hZ : DiamLE Z ρ₀) (h : Straddles S.cbox Z) : Z ⊆ S.disk := fun p hp => by
  have h₀ := S.lengths
  have h₂ := (rho_of_cross_cbox hZ h.1 h.2 hp).2
  exact mem_disk_of_rho_lt (by omega)

/-! #### The end regions -/

theorem mem_flds : p ∈ S.flds σ ↔ ∃ a, p ∈ S.fld σ a := by simp [flds]

theorem mem_lineStart : p ∈ S.lineStart σ μ h ↔ p ∈ S.disk ∧ S.off μ p ≤ ρ₀ ∧
    (S.w : ℤ) ≤ S.elev σ μ p ∧ S.elev σ μ p ≤ 2 * h := mem_filter

theorem mem_lineEnd : p ∈ S.lineEnd σ μ h k ↔ p ∈ S.disk ∧
    p ∈ thicken (S.lineStart σ μ h) (3 * h) ∪ thicken (S.flds σ) (3 * h) ∧ S.wall μ p ≤ k := mem_filter

/-- The position of the start of a line. -/
theorem lineStart_spec (hp : p ∈ S.lineStart σ μ h) : S.nrm μ.1 p = S.rho p ∧
    S.r ≤ S.rho p + S.N * S.g ∧ S.rho p ≤ S.r + 2 * h := by
  have h₀ := S.lengths
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_lineStart.mp hp
  have h₅ := dep_add_le (σ μ)
  have h₆ := S.pos_le μ.1 μ.2
  have h₇ := S.toRingData.rho_eq μ.1 p
  rw [elev] at h₃ h₄
  rw [off] at h₂
  omega

/-- **The position of an end region.** Let there be more than `k` marks on both sides of `μ`. Then the end
region lies in the part of the disk that is used, on the face of the mark, and close to its line. -/
theorem lineEnd_spec (hh : 3 * h ≤ S.N * S.g) (hk : k < S.wallCap μ) (hp : p ∈ S.lineEnd σ μ h k) :
    p ∈ S.used ∧ S.rho p ≤ S.r + 3 * (S.N * S.g) ∧ S.nrm μ.1 p = S.rho p ∧
      S.off μ p ≤ 2 * S.u * (k + 1) := by
  have h₀ := S.lengths
  obtain ⟨h₁, h₂, h₃⟩ := mem_lineEnd.mp hp
  have h₄ : S.r ≤ S.rho p + 5 * (S.N * S.g) ∧ S.rho p ≤ S.r + 3 * (S.N * S.g) := by
    rcases mem_union.mp h₂ with h₂ | h₂
    · obtain ⟨y, hy, h₅⟩ := mem_thicken.mp h₂
      have h₆ := (lineStart_spec hy).2
      have h₇ := S.toRingData.rho_le_add p y
      have h₈ := S.toRingData.rho_le_add' p y
      have h₉ := supDist_le_dist p y
      omega
    · obtain ⟨y, hy, h₅⟩ := mem_thicken.mp h₂
      obtain ⟨a, hy⟩ := mem_flds.mp hy
      have h₆ := rho_of_mem_fld hy
      have h₇ := S.toRingData.rho_le_add p y
      have h₈ := S.toRingData.rho_le_add' p y
      have h₉ := supDist_le_dist p y
      omega
  exact ⟨mem_used.mpr ⟨h₁, h₄.1⟩, h₄.2, off_le_of_wall_le (by omega) hk h₃⟩

/-- There are enough marks on both sides of a designated line. -/
theorem lt_wallCap_line (S : DiskData G) (l : Fin 4 × Fin 6) (hk : 100 * S.u * (k + 1) ≤ S.D₁) :
    k < S.wallCap (S.line l) := by
  have h₀ := S.lengths
  have h₁ := S.le_wallCap_line l
  have h₂ : 3 * S.u * (k + 1) ≤ 3 * S.u * S.wallCap (S.line l) := by
    have h₃ : 3 * S.u * (k + 1) ≤ 100 * S.u * (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left h₂ (by omega))

/-- Differences of the coordinates inside a term of the disk. -/
theorem sub_le_of_mem (hZ : DiamLE Z ρ₀) (hd : Z ⊆ S.disk) (f : Fin 4) (hp : p ∈ Z) (hq : q ∈ Z) :
    (S.nrm f p - S.nrm f q).natAbs ≤ ρ₀ ∧ (S.tan f p - S.tan f q).natAbs ≤ ρ₀ := by
  have h₀ := S.lengths
  have h₁ := rho_le_two_mul hd hp
  have h₂ := rho_le_two_mul hd hq
  have h₃ := (supDist_le_dist p q).trans (hZ p hp q hq)
  rw [S.toRingData.supDist_eq_face f (by omega)] at h₃
  exact max_le_iff.mp h₃

/-- **Crossing terms near an opening lie in the start of the line.** -/
theorem subset_lineStart (hh : S.w ≤ h) (hZ : DiamLE Z ρ₀) (ho : S.IsOuter σ Z) (hd : Z ⊆ S.disk)
    (hμ : S.Crosses μ Z) (hx : x ∈ Z) (hl : S.elev σ μ x ≤ h) : Z ⊆ S.lineStart σ μ h := fun p hp => by
  have h₀ := S.lengths
  obtain ⟨-, h₅, h₆⟩ := elev_of_crosses_disk hZ ho hd hμ hp
  have h₇ := (sub_le_of_mem hZ hd μ.1 hp hx).1
  refine mem_lineStart.mpr ⟨hd hp, h₅, h₆.le, ?_⟩
  rw [elev] at hl ⊢
  omega

theorem lineStart_subset_lineEnd : S.lineStart σ μ h ⊆ S.lineEnd σ μ h k := fun p hp => by
  have h₀ := S.lengths
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_lineStart.mp hp
  obtain ⟨h₅, h₆, h₇⟩ := lineStart_spec hp
  refine mem_lineEnd.mpr ⟨h₁, mem_union_left _ (subset_thicken _ _ hp), ?_⟩
  rw [wall_eq_zero_of_off (μ := μ) h₅ (by omega) (by omega)]
  exact Nat.zero_le _

/-- The lower terms lie in the start of their line. -/
theorem Lower.subset_lineStart (hh : S.w ≤ h) (hZ : DiamLE Z ρ₀) (hl : S.Lower σ h l Z) :
    Z ⊆ S.lineStart σ (S.line l) h := by
  obtain ⟨h₁, h₂, h₃, y, hy, h₄⟩ := hl
  exact DiskData.subset_lineStart hh hZ h₂ (h₁.trans S.cbox_subset_disk) h₃ hy h₄

/-- The lower terms lie in the end region of their line. -/
theorem Lower.subset_lineEnd (hh : S.w ≤ h) (hZ : DiamLE Z ρ₀) (hl : S.Lower σ h l Z) :
    Z ⊆ S.lineEnd σ (S.line l) h k := (hl.subset_lineStart hh hZ).trans lineStart_subset_lineEnd

/-! #### The kinds of terms -/

/-- **The terms inside the curve `c`** cross no designated line, or exactly one of them, above or below the
height `h`. -/
theorem inner_or_crosses (hZ : DiamLE Z ρ₀) (hc : Z ⊆ S.cbox) (ho : S.IsOuter σ Z) (h : ℕ) :
    S.Inner σ Z ∨ ∃ l, S.Upper σ h l Z ∨ S.Lower σ h l Z := by
  by_cases h₁ : ∃ l, S.Crosses (S.line l) Z
  · obtain ⟨l, hl⟩ := h₁
    refine .inr ⟨l, ?_⟩
    by_cases h₂ : ∃ x ∈ Z, S.elev σ (S.line l) x ≤ h
    · exact .inr ⟨hc, ho, hl, h₂⟩
    · push Not at h₂
      exact .inl ⟨hc, ho, hl, h₂⟩
  · push Not at h₁
    exact .inl ⟨hZ, hc, ho, h₁⟩

/-- The designated line of a term is unique. -/
theorem line_unique_of_cbox (hZ : DiamLE Z ρ₀) (hc : Z ⊆ S.cbox) (ho : S.IsOuter σ Z)
    (hl : S.Crosses (S.line l) Z) (hl' : S.Crosses (S.line l') Z) : l = l' :=
  line_unique hZ ho (hc.trans S.cbox_subset_disk) hl hl'

theorem not_upper_of_lower (hZ : DiamLE Z ρ₀) (hl : S.Lower σ h l Z) : ¬ S.Upper σ h l' Z := fun hu => by
  have e := line_unique_of_cbox hZ hl.1 hl.2.1 hl.2.2.1 hu.2.2.1
  subst e
  obtain ⟨-, -, -, x, hx, h₁⟩ := hl
  exact absurd (hu.2.2.2 x hx) (not_lt.mpr h₁)

end Facts

end DiskData

/-! ### Lines of marks along the edges of the mesh -/

namespace MeshData
open RingData DiskData RingGeometry Assembly

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

/-- The position of the line of the mark `k` along an edge. It starts in the openings of this mark in the two
disks at the edge. The designated lines are those of the marks `labAt j`. -/
def markPos (e : Edg A.n) (k : Fin A.K) : ℤ := A.posAt (A.start (tra e.2 e.1)) k

/-- `Z` has sites on both sides of the line of the mark `k` along the edge `e`, in the two squares at `e`. -/
def CrossesMark (e : Edg A.n) (k : Fin A.K) (Z : Finset (Site L)) : Prop :=
  (∃ p ∈ Z, (A.sq p = side1 e ∨ A.sq p = side2 e) ∧ A.tr e p < A.markPos e k) ∧
    ∃ q ∈ Z, (A.sq q = side1 e ∨ A.sq q = side2 e) ∧ A.markPos e k ≤ A.tr e q

/-- The mark `k` lies in the middle part of the faces, where its line stays away from all other edges. -/
def Central (k : Fin A.K) : Prop := ∀ e : Edg A.n, 9 * (A.markPos e k).natAbs ≤ A.r

/-- The sites within `w` of the line of a mark that are not removed. -/
def markStrip (e : Edg A.n) (k : Fin A.K) (w : ℕ) : Finset (Site L) :=
  {p | A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.tr e p - A.markPos e k).natAbs ≤ w ∧ p ∉ A.removed}

/-- The sites between the lines of two marks that are not removed. -/
def slab (e : Edg A.n) (k k' : Fin A.K) : Finset (Site L) :=
  {p | A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.markPos e k ≤ A.tr e p ∧ A.tr e p < A.markPos e k') ∧
    p ∉ A.removed}

/-- The sites within `w` of the line of a mark, at depth at most `N g + w` in every ring. -/
def nearMark (e : Edg A.n) (k : Fin A.K) (w : ℕ) : Finset (Site L) :=
  {p | A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.tr e p - A.markPos e k).natAbs ≤ w ∧
    ∀ v, A.r ≤ (A.dsk v).rho p + A.N * A.g + w}

/-- The corridor is the slab between the two cut lines. -/
theorem corr_eq_slab (e : Edg A.n) : A.corr e = A.slab e (A.labAt 1) (A.labAt 4) := rfl

theorem linePos_eq (e : Edg A.n) (j : Fin 6) : A.linePos e j = A.markPos e (A.labAt j) := rfl

theorem crossesLine_iff (e : Edg A.n) (j : Fin 6) (Z : Finset (Site L)) :
    A.CrossesLine e j Z ↔ A.CrossesMark e (A.labAt j) Z := Iff.rfl

end Defs

section Facts
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e e' : Edg A.n} {v v' : Vtx A.n}
  {p q x : Site L} {Z : Finset (Site L)} {i j : Fin 6} {k k' : Fin A.K} {w w' R : ℕ} {f : Fin 4}

theorem mem_markStrip : p ∈ A.markStrip e k w ↔ A.col (lon e.2 p) = lon e.2 e.1 ∧
    (A.tr e p - A.markPos e k).natAbs ≤ w ∧ p ∉ A.removed := mem_filter_univ p

theorem mem_slab : p ∈ A.slab e k k' ↔ A.col (lon e.2 p) = lon e.2 e.1 ∧
    (A.markPos e k ≤ A.tr e p ∧ A.tr e p < A.markPos e k') ∧ p ∉ A.removed := mem_filter_univ p

theorem mem_nearMark : p ∈ A.nearMark e k w ↔ A.col (lon e.2 p) = lon e.2 e.1 ∧
    (A.tr e p - A.markPos e k).natAbs ≤ w ∧ ∀ v, A.r ≤ (A.dsk v).rho p + A.N * A.g + w :=
  mem_filter_univ p

theorem markStrip_mono (h : w ≤ w') : A.markStrip e k w ⊆ A.markStrip e k w' := fun p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := mem_markStrip.mp hp
  exact mem_markStrip.mpr ⟨h₁, h₂.trans h, h₃⟩

theorem nearMark_mono (h : w ≤ w') : A.nearMark e k w ⊆ A.nearMark e k w' := fun p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := mem_nearMark.mp hp
  exact mem_nearMark.mpr ⟨h₁, h₂.trans h, fun v => by have := h₃ v; omega⟩

theorem nearMark_subset_markStrip (h : w ≤ 3 * (A.N * A.g)) : A.nearMark e k w ⊆ A.markStrip e k w :=
  fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_nearMark.mp hp
    refine mem_markStrip.mpr ⟨h₁, h₂, fun hr => ?_⟩
    obtain ⟨v, hv⟩ := mem_removed.mp hr
    have := h₃ v
    omega

/-! #### Positions of the marks -/

/-- The designated lines lie in the middle part of the faces. -/
theorem central_labAt (A : MeshData G) (j : Fin 6) : A.Central (A.labAt j) := fun e => by
  have h₀ := A.toDiskLengths.scales
  have h := natAbs_linePos_le e j
  rw [linePos_eq] at h
  omega

/-- The distance of two mark lines. -/
theorem markPos_add_le (e : Edg A.n) (h : k ≤ k') :
    A.markPos e k + A.u * (k' - k : ℕ) ≤ A.markPos e k' ∧
      A.markPos e k' ≤ A.markPos e k + 2 * A.u * (k' - k : ℕ) := by
  have h₁ := pos_fst e
  constructor
  · -- the gaps add up
    have key : ∀ (d : ℕ) (k' : Fin A.K), (k' : ℕ) = k + d → A.markPos e k + A.u * d ≤ A.markPos e k' := by
      intro d
      induction d with
      | zero =>
        intro k' hk'
        rw [show k' = k from Fin.ext hk']
        simp
      | succ d ih =>
        intro k' hk'
        have h₂ := ih ⟨k + d, by omega⟩ rfl
        have h₃ : A.markPos e ⟨k + d, by omega⟩ + A.u ≤ A.markPos e k' :=
          A.posAt_gap (A.start (tra e.2 e.1)) (Fin.lt_def.mpr (by dsimp only; omega))
        push_cast
        linarith
    exact key _ k' (by omega)
  · have h₂ := pos_le_add (R := (A.dsk e.1).toRingData) (out e.2) (i := k) (i' := k') (m := k' - k)
      (by omega)
    rw [h₁] at h₂
    exact h₂

theorem markPos_mono (e : Edg A.n) (h : k ≤ k') : A.markPos e k ≤ A.markPos e k' := by
  have h₁ := (markPos_add_le e h).1
  have h₂ : (0 : ℤ) ≤ A.u * (k' - k : ℕ) := by positivity
  linarith

/-- The lines of different marks are at distance at least `u`. -/
theorem markPos_lt (e : Edg A.n) (h : k < k') : A.markPos e k + A.u ≤ A.markPos e k' :=
  A.posAt_gap (A.start (tra e.2 e.1)) h

/-- **There are many marks on both sides of a central mark.** -/
theorem Central.le_wallCap (hk : A.Central k) (v : Vtx A.n) (f : Fin 4) :
    A.r ≤ 3 * A.u * (A.dsk v).wallCap (f, k) := by
  have h₀ := A.toDiskLengths.scales
  have hK := (A.dsk v).one_le_K
  set S := A.dsk v with hS
  have h₁ : 9 * (S.pos f k).natAbs ≤ A.r := by
    -- the positions on a face are those of some edge
    have key : ∀ e : Edg A.n, S.pos f = A.posAt (A.start (tra e.2 e.1)) → 9 * (S.pos f k).natAbs ≤ A.r :=
      fun e he => by rw [he]; exact hk e
    obtain rfl | rfl | rfl | rfl := fin4 f
    · exact key (v, false) rfl
    · exact key (v, true) rfl
    · exact key (v, false) rfl
    · exact key (v, true) rfl
  have hk' : (k : ℕ) < S.K := k.isLt
  have h₂ := pos_le_add (R := S.toRingData) f (i := S.fstMark) (i' := k) (m := k) (by simp [fstMark])
  have h₃ := pos_le_add (R := S.toRingData) f (i := k) (i' := S.lstMark) (m := S.K - 1 - k)
    (by simp only [lstMark]; omega)
  have h₄ : S.pos f S.fstMark + A.r ≤ 40 * A.u := S.fst_le f S.fstMark rfl
  have h₅ : (A.r : ℤ) ≤ S.pos f S.lstMark + 40 * A.u := S.le_lst f S.lstMark (by simp only [lstMark]; omega)
  have h₂ : S.pos f k ≤ S.pos f S.fstMark + 2 * A.u * (k : ℕ) := h₂
  have h₃ : S.pos f S.lstMark ≤ S.pos f k + 2 * A.u * (S.K - 1 - k : ℕ) := h₃
  -- the mark is far from both ends of the face
  have b₁ : 4 * (A.r : ℤ) ≤ 5 * (S.pos f k - S.pos f S.fstMark) := by omega
  have b₂ : 4 * (A.r : ℤ) ≤ 5 * (S.pos f S.lstMark - S.pos f k) := by omega
  have b₃ : (0 : ℤ) ≤ A.r := Int.natCast_nonneg _
  have h₆ : (A.r : ℤ) ≤ 3 * A.u * (k : ℕ) := by linarith
  have h₇ : (A.r : ℤ) ≤ 3 * A.u * (S.K - 1 - k : ℕ) := by linarith
  change A.r ≤ 3 * A.u * min (k : ℕ) (S.K - 1 - k)
  rcases min_choice (k : ℕ) (S.K - 1 - k) with h | h
  · rw [h]; exact_mod_cast h₆
  · rw [h]; exact_mod_cast h₇

/-! #### Disks and edges -/

/-- **A site is close to at most one junction.** -/
theorem vtx_unique (h : (A.dsk v).rho x ≤ 3 * A.r) (h' : (A.dsk v').rho x ≤ 3 * A.r) : v = v' := by
  have h₀ := A.sizes
  rw [rho_dsk false, max_le_iff] at h h'
  by_contra hne
  have hx : cyc (lon false x - lon false x) = 0 := by rw [sub_self, cyc_zero]
  have hy : cyc (tra false x - tra false x) = 0 := by rw [sub_self, cyc_zero]
  by_cases h₄ : lon false v = lon false v'
  · have h₅ : tra false v ≠ tra false v' := fun h₅ => hne (Prod.ext h₄ h₅)
    have := le_cyc_of_start_ne (A := A) (a := tra false x) (a' := tra false x) h₅
    omega
  · have := le_cyc_of_start_ne (A := A) (a := lon false x) (a' := lon false x) h₄
    omega

/-- **The junctions near an edge.** A site near the axis of an edge is close to no other junction than the two
ends of the edge. -/
theorem vtx_of_near_axis (h : A.col (lon e.2 p) = lon e.2 e.1) (ht : (A.tr e p).natAbs ≤ A.r)
    (hv : (A.dsk v).rho p ≤ 3 * A.r) : v = e.1 ∨ v = tip e := by
  have h₀ := A.sizes
  rw [rho_dsk e.2, max_le_iff] at hv
  have t₁ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
  have hx : cyc (tra e.2 p - tra e.2 p) = 0 := by rw [sub_self, cyc_zero]
  have key : ∀ w : Vtx A.n, tra e.2 w = tra e.2 v → lon e.2 w = lon e.2 v → v = w := fun w h h' => by
    obtain ⟨w₀, b⟩ := e
    cases b
    · exact Prod.ext h'.symm h.symm
    · exact Prod.ext h.symm h'.symm
  by_cases ht : tra e.2 e.1 = tra e.2 v
  · by_cases h₇ : lon e.2 v = lon e.2 e.1
    · exact .inl (key _ ht h₇.symm)
    by_cases h₈ : lon e.2 v = lon e.2 e.1 + 1
    · exact .inr (key _ ((tra_tip e).trans ht) ((lon_tip e).trans h₈.symm))
    have := le_cyc_start h h₇ h₈
    omega
  · have := le_cyc_of_start_ne (A := A) (a := tra e.2 p) (a' := tra e.2 p) ht
    omega

/-- The two descriptions of the edge at a face of a disk. -/
theorem edgeAt_spec (v : Vtx A.n) (f : Fin 4) :
    (edgeAt v f).1 = v ∧ out (edgeAt v f).2 = f ∨ tip (edgeAt v f) = v ∧ inn (edgeAt v f).2 = f := by
  obtain rfl | rfl | rfl | rfl := fin4 f
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨sub_add_cancel _ _, rfl⟩
  · exact .inr ⟨sub_add_cancel _ _, rfl⟩

theorem edgeAt_fst (e : Edg A.n) : edgeAt e.1 (out e.2) = e := by
  obtain ⟨v, b⟩ := e
  cases b <;> rfl

theorem edgeAt_tip (e : Edg A.n) : edgeAt (tip e) (inn e.2) = e := by
  obtain ⟨v, b⟩ := e
  cases b
  · exact Prod.ext (add_sub_cancel_right v _) rfl
  · exact Prod.ext (add_sub_cancel_right v _) rfl

/-- **The two ends of a line.** The edge `e` belongs to the face `out` of its first disk and to the face `inn`
of its second disk. -/
theorem edgeAt_eq_iff : edgeAt v f = e ↔ v = e.1 ∧ f = out e.2 ∨ v = tip e ∧ f = inn e.2 := by
  constructor
  · rintro rfl
    exact (edgeAt_spec v f).imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [edgeAt_fst e, edgeAt_tip e]

/-- **Coordinates of a disk and of an edge.** The positions of the marks and the tangential coordinate of the
face `f` of the disk at `v` are those of the edge at this face. -/
theorem edgeAt_coords (v : Vtx A.n) (f : Fin 4) (p : Site L) :
    (A.dsk v).tan f p = A.tr (edgeAt v f) p ∧ (∀ k, (A.dsk v).pos f k = A.markPos (edgeAt v f) k) ∧
      (A.dsk v).rho p = max ((A.dsk v).nrm f p).natAbs (A.tr (edgeAt v f) p).natAbs := by
  rcases edgeAt_spec v f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    refine ⟨(coords_fst e p).2, fun k => ?_, ?_⟩
    · rw [pos_fst]; rfl
    · rw [rho_fst, (coords_fst e p).1]
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    refine ⟨(coords_tip e p).2, fun k => ?_, ?_⟩
    · rw [pos_tip]; rfl
    · rw [rho_tip, (coords_tip e p).1, Int.natAbs_neg]

/-- The sites on the outer side of the face `f` lie in the two squares at the edge of this face. -/
theorem sq_of_nrm_pos (h : p ∈ (A.dsk v).disk) (hp : 0 < (A.dsk v).nrm f p) :
    A.sq p = side1 (edgeAt v f) ∨ A.sq p = side2 (edgeAt v f) := by
  rcases edgeAt_spec v f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_fst e p).1] at hp
    exact sq_of_mem_disk_fst h hp.le
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_tip e p).1] at hp
    exact sq_of_mem_disk_tip h (by omega)

/-- The sites near the axis of the edge at the face `f` that are not removed have a large normal coordinate.
-/
theorem le_nrm_of_notMem (h : A.col (lon (edgeAt v f).2 p) = lon (edgeAt v f).2 (edgeAt v f).1)
    (ht : 4 * (A.tr (edgeAt v f) p).natAbs ≤ A.r) (hp : p ∉ A.removed) :
    (A.r : ℤ) ≤ (A.dsk v).nrm f p + 5 * (A.N * A.g : ℕ) := by
  have h₃ := lg_of_notMem h ht hp
  rcases edgeAt_spec v f with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_fst e p).1]
    exact h₃.1
  · generalize edgeAt v f = e at *
    subst h₁ h₂
    rw [(coords_tip e p).1]
    exact h₃.2

/-! #### Terms that cross mark lines -/

/-- A term that crosses the line of a mark lies near this line. There is no condition on removed sites. -/
theorem tr_le_of_crossesMark (hZ : DiamLE Z ρ₀) (h : A.CrossesMark e k Z) :
    ∃ p ∈ Z, A.col (lon e.2 p) = lon e.2 e.1 ∧ (A.tr e p - A.markPos e k).natAbs ≤ ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨⟨p, hp, hps, hp'⟩, q, hq, hqs, hq'⟩ := h
  obtain ⟨p₁, p₂⟩ := tr_of_sq hps
  obtain ⟨-, q₂⟩ := tr_of_sq hqs
  have h₁ := hZ p hp q hq
  rw [dist_eq e.2] at h₁
  have h₂ : cyc (tra e.2 p - tra e.2 q) = (A.tr e p - A.tr e q).natAbs := cyc_sub_eq_displ
    (by change 2 * (A.tr e p - A.tr e q).natAbs < L; omega)
  exact ⟨p, hp, p₁, by omega⟩

/-- **Terms near a junction only cross lines of the edges at this junction.** -/
theorem vtx_of_crossesMark (hk : A.Central k) (hZ : DiamLE Z ρ₀) (h : A.CrossesMark e k Z) (hx : x ∈ Z)
    (hv : (A.dsk v).rho x ≤ 2 * A.r) : v = e.1 ∨ v = tip e := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨p, hp, h₁, h₂⟩ := tr_le_of_crossesMark hZ h
  have hl := hk e
  have h₃ := (A.dsk v).toRingData.rho_le_add p x
  have h₄ := (supDist_le_dist p x).trans (hZ p hp x hx)
  exact vtx_of_near_axis h₁ (by omega) (by omega)

/-- **Position of the crossing terms.** A term without removed sites that crosses the line of a central mark
lies within `ρ₀` of the line, between the two ends of the edge. -/
theorem of_crossesMark (hk : A.Central k) (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed)
    (h : A.CrossesMark e k Z) (hx : x ∈ Z) :
    A.col (lon e.2 x) = lon e.2 e.1 ∧ (A.tr e x - A.markPos e k).natAbs ≤ ρ₀ := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨⟨p, hp, hps, hp'⟩, q, hq, hqs, hq'⟩ := h
  obtain ⟨p₁, p₂⟩ := tr_of_sq hps
  obtain ⟨-, q₂⟩ := tr_of_sq hqs
  have hl := hk e
  -- differences across the edge
  have key : ∀ y ∈ Z, ∀ y' ∈ Z, 2 * (A.tr e y - A.tr e y').natAbs < L →
      (A.tr e y - A.tr e y').natAbs ≤ ρ₀ := fun y hy y' hy' h => by
    have h₁ := hZ y hy y' hy'
    rw [dist_eq e.2] at h₁
    have h₂ : cyc (tra e.2 y - tra e.2 y') = (A.tr e y - A.tr e y').natAbs := cyc_sub_eq_displ h
    omega
  have h₁ := key p hp q hq (by omega)
  obtain ⟨h₂, h₃⟩ := col_of_near hZ hf hp p₁ (by omega) hx
  have h₄ : cyc (tra e.2 x - A.start (tra e.2 e.1)) = (A.tr e x).natAbs := rfl
  have h₅ := key x hx p hp (by omega)
  have h₆ := key x hx q hq (by omega)
  exact ⟨h₂, by omega⟩

/-- **The mark lines of a disk continue along the edges.** -/
theorem crossesMark_edgeAt_iff (hk : A.Central k) (hZ : DiamLE Z ρ₀) (hf : Disjoint Z A.removed)
    (hd : Z ⊆ (A.dsk v).disk) : A.CrossesMark (edgeAt v f) k Z ↔ (A.dsk v).Crosses (f, k) Z := by
  have h₀ := A.toDiskLengths.scales
  have hl := hk (edgeAt v f)
  have h₁ : ∀ p, (A.dsk v).tan f p = A.tr (edgeAt v f) p := fun p => (edgeAt_coords v f p).1
  have h₂ : (A.dsk v).pos f k = A.markPos (edgeAt v f) k := (edgeAt_coords v f 0).2.1 k
  change _ ↔ (∃ p ∈ Z, 0 < (A.dsk v).nrm f p ∧ (A.dsk v).tan f p < (A.dsk v).pos f k) ∧
    ∃ q ∈ Z, 0 < (A.dsk v).nrm f q ∧ (A.dsk v).pos f k ≤ (A.dsk v).tan f q
  rw [h₂]
  simp only [h₁]
  constructor
  · intro h
    have key : ∀ p ∈ Z, 0 < (A.dsk v).nrm f p := fun p hp => by
      obtain ⟨h₄, h₅⟩ := of_crossesMark hk hZ hf h hp
      have := le_nrm_of_notMem h₄ (by omega) (disjoint_left.mp hf hp)
      omega
    obtain ⟨⟨p, hp, -, hp'⟩, q, hq, -, hq'⟩ := h
    exact ⟨⟨p, hp, key p hp, hp'⟩, q, hq, key q hq, hq'⟩
  · rintro ⟨⟨p, hp, hp₀, hp'⟩, q, hq, hq₀, hq'⟩
    exact ⟨⟨p, hp, sq_of_nrm_pos (hd hp) hp₀, hp'⟩, q, hq, sq_of_nrm_pos (hd hq) hq₀, hq'⟩

/-- **The mark lines run along boundaries of cells.** So a term that crosses one of them is not contained in a
cell. -/
theorem lev_pos_of_crossesMark (h : A.CrossesMark e k Z) : 0 < G.lev Z := by
  have h₀ := A.sizes
  have h₁ := A.toDiskLengths.scales
  obtain ⟨⟨p, hp, hps, hp'⟩, q, hq, hqs, hq'⟩ := h
  refine Nat.pos_of_ne_zero fun hz => ?_
  have h := G.lev_le_iff.mp hz.le p hp q hq
  have h₂ := (tr_of_sq hps).2
  have h₃ := (tr_of_sq hqs).2
  have h₄ : arcIdx (G.num 0) (tra e.2 p) = arcIdx (G.num 0) (tra e.2 q) := by
    obtain ⟨h₅, h₆⟩ := Prod.ext_iff.mp h
    obtain ⟨v, b⟩ := e
    cases b
    · exact h₆
    · exact h₅
  have h₅ := (A.posAt_spec (A.start (tra e.2 e.1)) k).1.le_iff h₄ (by omega)
    (by change 4 * (A.tr e p).natAbs ≤ L; omega) (by change 4 * (A.tr e q).natAbs ≤ L; omega)
  exact absurd (h₅.mpr hq') (not_le.mpr hp')

/-! #### Strips and slabs -/

/-- **Coordinates of the disk and of the edge.** On the face `f` of the disk at `v` the used sites within `w`
of a mark line lie in the strip of the edge at this face. -/
theorem mem_markStrip_of_face (hp : p ∈ (A.dsk v).used) (hf : (A.dsk v).nrm f p = (A.dsk v).rho p)
    (h : (A.dsk v).off (f, k) p ≤ w) : p ∈ A.markStrip (edgeAt v f) k w := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  have h₂ : A.r ≤ (A.dsk v).rho p + 5 * (A.N * A.g) := h₂
  obtain ⟨h₃, h₄, -⟩ := edgeAt_coords v f p
  have h₅ : ((A.dsk v).tan f p - (A.dsk v).pos f k).natAbs ≤ w := h
  rw [h₃, h₄] at h₅
  refine mem_markStrip.mpr ⟨?_, h₅, notMem_removed_of_mem_used hp⟩
  rcases sq_of_nrm_pos (f := f) h₁ (by omega) with h | h
  · exact (sq_eq_side1_iff.mp h).1
  · exact (sq_eq_side2_iff.mp h).1

/-- The coordinate across an edge is small in the slabs between central marks. -/
theorem tr_le_of_mem_slab (hk : A.Central k) (hk' : A.Central k') (h : p ∈ A.slab e k k') :
    9 * (A.tr e p).natAbs ≤ A.r := by
  have h₁ := (mem_slab.mp h).2.1
  have h₂ := hk e
  have h₃ := hk' e
  omega

/-- A slab between central marks meets no other disks than those at the ends of its edge. -/
theorem vtx_of_mem_slab (hk : A.Central k) (hk' : A.Central k') (h : p ∈ A.slab e k k')
    (hv : p ∈ (A.dsk v).disk) : v = e.1 ∨ v = tip e := by
  have h₁ := tr_le_of_mem_slab hk hk' h
  have h₂ := rho_le_of_mem hv
  exact vtx_of_near_axis (mem_slab.mp h).1 (by omega) (by omega)

/-- Slabs grow with their ends. -/
theorem slab_mono {k₁ k₂ : Fin A.K} (h : k₁ ≤ k) (h' : k' ≤ k₂) : A.slab e k k' ⊆ A.slab e k₁ k₂ :=
  fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_slab.mp hp
    have h₄ := markPos_mono e h
    have h₅ := markPos_mono e h'
    exact mem_slab.mpr ⟨h₁, by omega, h₃⟩

/-! #### Neighborhoods -/

/-- **Neighborhoods of lines** stay near the lines and do not reach the ends of the columns. -/
theorem nbhd_nearMark (hk : A.Central k) (hw : w + R ≤ A.u) :
    nbhd (A.nearMark e k w) R ⊆ A.nearMark e k (w + R) := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  refine nbhd_subset_iff.mpr fun p hp q hpq => ?_
  obtain ⟨h₁, h₂, h₃⟩ := mem_nearMark.mp hp
  have h₄ := hk e
  have h₅ := dist_eq e.2 p q
  -- the distance from the starts of the columns
  have h₆ : ∀ i, A.r ≤ cyc (lon e.2 p - A.start i) + (A.N * A.g + w) := fun i => by
    have e₁ := rho_fst e p
    have e₂ := rho_tip e p
    have e₃ := h₃ e.1
    have e₄ := h₃ (tip e)
    by_cases h₆ : i = lon e.2 e.1
    · have : cyc (lon e.2 p - A.start i) = (A.lg e p).natAbs := by rw [h₆]; rfl
      omega
    by_cases h₇ : i = lon e.2 e.1 + 1
    · have : cyc (lon e.2 p - A.start i) = (A.lg' e p).natAbs := by rw [h₇]; rfl
      omega
    · have := le_cyc_start h₁ h₆ h₇
      omega
  have h₇ : A.col (lon e.2 q) = A.col (lon e.2 p) :=
    col_eq_of_cyc_lt (δ := A.r - (A.N * A.g + w)) (fun i => by have := h₆ i; omega) (by omega)
  have h₈ : (A.tr e p - A.tr e q).natAbs ≤ R := by
    -- the second coordinate is small as well
    have e₁ := cyc_sub_le (tra e.2 q) (tra e.2 p) (A.start (tra e.2 e.1))
    have e₂ := cyc_sub_comm (tra e.2 q) (tra e.2 p)
    have e₃ : cyc (tra e.2 p - A.start (tra e.2 e.1)) = (A.tr e p).natAbs := rfl
    have e₄ : cyc (tra e.2 q - A.start (tra e.2 e.1)) = (A.tr e q).natAbs := rfl
    have e₅ : cyc (tra e.2 p - tra e.2 q) = (A.tr e p - A.tr e q).natAbs := cyc_sub_eq_displ
      (by change 2 * (A.tr e p - A.tr e q).natAbs < L; omega)
    omega
  refine mem_nearMark.mpr ⟨h₇.trans h₁, by omega, fun v => ?_⟩
  have e₁ := h₃ v
  have e₂ := (A.dsk v).toRingData.rho_le_add p q
  have e₃ := supDist_le_dist p q
  omega

theorem thicken_eq_nbhd (W : Finset (Site L)) (r : ℕ) : thicken W r = nbhd W r := by
  ext y
  rw [mem_thicken, mem_nbhd]
  exact exists_congr fun z => and_congr_right fun _ => by rw [Site.dist_comm]

end Facts

/-! ### Strips and lanes of the designated lines -/

section Lines
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {e e' : Edg A.n} {v : Vtx A.n}
  {p : Site L} {i j j' m : Fin 6} {k k' : Fin A.K} {w w' : ℕ}

variable (A) in
/-- The sites within `w` of the designated line `j` that are not removed. -/
abbrev strip (e : Edg A.n) (j : Fin 6) (w : ℕ) : Finset (Site L) := A.markStrip e (A.labAt j) w

variable (A) in
/-- The sites between the designated lines `i` and `j` that are not removed. The corridor is `lane e 1 4`. -/
abbrev lane (e : Edg A.n) (i j : Fin 6) : Finset (Site L) := A.slab e (A.labAt i) (A.labAt j)

theorem labAt_mono (h : i ≤ j) : A.labAt i ≤ A.labAt j := ((A.dsk 0).lab_strictMono 0).monotone h

theorem labAt_strictMono (h : i < j) : A.labAt i < A.labAt j := (A.dsk 0).lab_strictMono 0 h

/-- **The positions of the designated lines** as linear inequalities. The cut lines are the lines `1` and
`4`. -/
theorem linePos_bounds (e : Edg A.n) :
    ((A.linePos e 0 ≤ A.linePos e 1 - A.D₁ + 8 * A.u ∧ A.linePos e 1 - A.D₁ - 8 * A.u ≤ A.linePos e 0) ∧
      A.linePos e 2 ≤ A.linePos e 1 + A.D₁ + 8 * A.u ∧ A.linePos e 1 + A.D₁ - 8 * A.u ≤ A.linePos e 2) ∧
    ((A.linePos e 3 ≤ A.linePos e 4 - A.D₁ + 8 * A.u ∧ A.linePos e 4 - A.D₁ - 8 * A.u ≤ A.linePos e 3) ∧
      A.linePos e 5 ≤ A.linePos e 4 + A.D₁ + 8 * A.u ∧ A.linePos e 4 + A.D₁ - 8 * A.u ≤ A.linePos e 5) ∧
    A.linePos e 1 + 9 * A.D₁ ≤ A.linePos e 4 := by
  have h₀ := A.toDiskLengths.scales
  have key : ∀ j, lineTarget (A.r / 10) A.D₁ j - 4 * A.u ≤ A.linePos e j ∧
      A.linePos e j ≤ lineTarget (A.r / 10) A.D₁ j + 4 * A.u := fun j => by
    have := linePos_near e j
    omega
  have l₀ := key 0
  have l₁ := key 1
  have l₂ := key 2
  have l₃ := key 3
  have l₄ := key 4
  have l₅ := key 5
  simp only [lineTarget, Matrix.cons_val] at l₀ l₁ l₂ l₃ l₄ l₅
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega

/-- The strips of an edge lie in its bands. -/
theorem strip_subset_band (hw : 2 * w ≤ A.D₁) : A.strip e j w ⊆ A.band e := fun p hp => by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨h₁, h₂, h₃⟩ := mem_markStrip.mp hp
  rw [← linePos_eq] at h₂
  have l := linePos_bounds e
  refine mem_band.mpr ⟨h₁, ?_, h₃⟩
  have h₄ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases h₄ j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

/-- **Different designated lines have disjoint strips.** -/
theorem strip_disjoint (hw : 4 * w ≤ A.D₁) (hw' : 4 * w' ≤ A.D₁) (h : (e, j) ≠ (e', j')) :
    Disjoint (A.strip e j w) (A.strip e' j' w') := by
  have h₀ := A.toDiskLengths.scales
  refine disjoint_left.mpr fun p hp hp' => ?_
  by_cases he : e = e'
  · subst he
    have hj : j ≠ j' := fun hj => h (by rw [hj])
    have h₁ := (mem_markStrip.mp hp).2.1
    have h₂ := (mem_markStrip.mp hp').2.1
    rw [← linePos_eq] at h₁ h₂
    rcases lt_or_gt_of_ne hj with hj | hj
    · have := linePos_add_le e hj; omega
    · have := linePos_add_le e hj; omega
  · have h₁ := dist_corr_corr he (mem_union_right _ (strip_subset_band (by omega) hp))
      (mem_union_right _ (strip_subset_band (by omega) hp'))
    rw [Site.dist_self] at h₁
    omega

/-- The strip of a line lies in every slab that contains the line with a margin. -/
theorem strip_subset_slab (h : A.markPos e k + w ≤ A.linePos e j) (h' : A.linePos e j + w < A.markPos e k') :
    A.strip e j w ⊆ A.slab e k k' := fun p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := mem_markStrip.mp hp
  rw [← linePos_eq] at h₂
  exact mem_slab.mpr ⟨h₁, by omega, h₃⟩

/-- The strip of a line does not meet the slabs on one side of it. -/
theorem disjoint_strip_slab (h : A.linePos e j + w < A.markPos e k ∨ A.markPos e k' + w ≤ A.linePos e j) :
    Disjoint (A.strip e j w) (A.slab e k k') := disjoint_left.mpr fun p hp hp' => by
  have h₁ := (mem_markStrip.mp hp).2.1
  have h₂ := (mem_slab.mp hp').2.1
  rw [← linePos_eq] at h₁
  omega

/-- The strip of a line lies in every lane that contains the line in its interior. -/
theorem strip_subset_lane (hw : 2 * w ≤ A.D₁) (hij : i < j) (hjm : j < m) :
    A.strip e j w ⊆ A.lane e i m := by
  have h₀ := A.toDiskLengths.scales
  have h₄ := linePos_add_le e hij
  have h₅ := linePos_add_le e hjm
  exact strip_subset_slab (by rw [← linePos_eq]; omega) (by rw [← linePos_eq]; omega)

/-- The strip of a line does not meet the lanes on one side of it. -/
theorem disjoint_strip_lane (hw : 2 * w ≤ A.D₁) (h : j < i ∨ m < j) :
    Disjoint (A.strip e j w) (A.lane e i m) := by
  have h₀ := A.toDiskLengths.scales
  refine disjoint_strip_slab ?_
  rw [← linePos_eq, ← linePos_eq]
  rcases h with h | h
  · have := linePos_add_le e h; exact .inl (by omega)
  · have := linePos_add_le e h; exact .inr (by omega)

end Lines

end MeshData

end GibbsDepth
