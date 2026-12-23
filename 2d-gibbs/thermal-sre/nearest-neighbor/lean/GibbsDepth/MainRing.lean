import GibbsDepth.MainRingAux
import GibbsDepth.SectorPressure

/-!
# The comparison of pressures for the main ring (Section 15.4)

At every mark of the main ring one of the trials was successful. Then the Hamiltonian is `T.ham τ H B`, see
`TwoRings.lean`. This file verifies the hypotheses of the comparison for many sectors, `sector_pressure_le`,
and states the result for the main ring. It is the comparison for a fixed successful assignment in the proof
of Proposition 13.

**The terms.** `T.terms τ H` are the indices of the terms: the supports of the terms of the interaction, the
arcs of the successful first squares, and the unsuccessful trials. `T.op τ H B` and `T.Sp τ` are the
operators and their supports.
* `TwoRings.ham_eq_sum`, `TwoRings.outHam_eq_sum`: `T.ham τ H B` is the sum of all terms, and `T.outHam τ H`
  is the sum of those that meet the levels below `-1`.
* `TwoRings.sectorTerms`: **the hypotheses `SectorTerms`** on the sites in use, with the sectors and chambers
  of `MainRingAux.lean`. Only the first and the last chamber are not middle chambers. The clearance constant
  is `16 ρ₀ + 8`: near each of its two ends a line passes over one of two lateral openings,
  `TwoRings.clearance`.

**The other hypotheses.**
* `TwoRings.exists_store`: the copies of the sites with small levels are stored in the rooms of the virtual
  disk. There are enough sites, since the rooms have the depth `N g` of all trials, and this is much larger
  than the radius `r₁` of the first squares.
* `TwoRings.outer_of_mem_sdiff_deep`: the pressure corrections act in the first chamber.
* `TwoRings.sum_norm_op_le`, `TwoRings.card_dom_le`, `TwoRings.counts_le`: the sizes.

**The results.** They compare `T.ham τ H B` with `T.outHam τ H - ∑ α, F α` for all separate fields
`F : T.MainFields τ.idx q cap'` of the main ring, one for each arc.
* `TwoRings.pressureComparison_explicit`: with the hypotheses of `sector_pressure_le`.
* `exists_main_comparison`: with one constant `C`, which depends only on `q`, `ρ₀` and the exponent of the
  error, and with bounds for the lengths.

The structure `TwoRings` needs a spacing `g` of the candidates of the virtual disk that is much smaller than
its half height. So these statements have content only with the condition `10000 (w + hmax + r₀ + s) ≤ N g`
in `RingData.scale_g`. The proofs use the lengths only in the form `TwoRings.lengths`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- The terms that meet a set `X` have total norm at most `b` for each site of `X`. -/
theorem MainRing.sum_norm_le {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
    {s : Finset (Finset (Site L))} {X : Finset (Site L)} (h : ∀ Z ∈ s, (Z ∩ X).Nonempty) :
    ∑ Z ∈ s, ‖H.term Z‖ ≤ #X * b :=
  (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨mem_univ _, h Z hZ⟩)
    fun _ _ _ => norm_nonneg _).trans (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id)
      (X := X) (b := b) (fun _ _ => norm_nonneg _) fun x _ => H.strength x)

namespace TwoRings
open RingData DiskData RingGeometry MainRing

/-! ### The terms of the Hamiltonian after the trials -/

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (T : TwoRings G) {q : ℕ} {cap b : ℝ}

/-- The arcs of a first square. They depend neither on the main mark nor on the trial. -/
abbrev Arc₁ : Type := (Fin 4 × Fin (T.K₁ - 1)) ⊕ Fin 4

/-- The indices of the terms: the supports of the terms of the interaction, the arcs of the first squares,
and the trials. -/
abbrev Idx : Type := Finset (Site L) ⊕ (T.S.Mark × T.Arc₁) ⊕ (T.S.Mark × Fin T.Nt)

variable (τ : T.Success q cap) (H : Interaction L q ρ₀ b) (B : T.S.Mark → Fin T.Nt → Op (Site L) q)

open Classical in
/-- The indices that occur in `T.ham τ H B`. -/
def terms : Finset T.Idx :=
  disjSum {Z | T.Kept τ Z ∧ H.term Z ≠ 0} (disjSum univ {x | x.2 < τ.idx x.1})

/-- The terms of `T.ham τ H B`. The fields have a minus sign. -/
def op : T.Idx → Op (Site L) q := Sum.elim H.term (Sum.elim (fun x => -τ.field x.1 x.2) fun x => B x.1 x.2)

/-- The support of the field on an arc of a first square. -/
def fldOf (x : T.S.Mark × T.Arc₁) : Finset (Site L) := (τ.hole x.1).fld (τ.opn x.1) x.2

/-- The supports of the terms. -/
def Sp : T.Idx → Finset (Site L) := Sum.elim id (Sum.elim (T.fldOf τ) fun x => T.collar x.1 x.2)

/-- The sites of the fields of all first squares. -/
def core : Finset (Site L) := univ.biUnion (T.fldOf τ)

end Defs

section Terms
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {q : ℕ} {cap b β : ℝ} {τ : T.Success q cap}
  {H : Interaction L q ρ₀ b} {B : T.S.Mark → Fin T.Nt → Op (Site L) q} {e : T.Idx} {Z : Finset (Site L)}
  {x y p : Site L}

theorem inl_mem_terms : .inl Z ∈ T.terms τ H ↔ T.Kept τ Z ∧ H.term Z ≠ 0 := by
  rw [terms, inl_mem_disjSum, mem_filter_univ]

theorem inr_inl_mem_terms (x : T.S.Mark × T.Arc₁) : .inr (.inl x) ∈ T.terms τ H := by
  rw [terms, inr_mem_disjSum, inl_mem_disjSum]
  exact mem_univ _

theorem inr_inr_mem_terms {x : T.S.Mark × Fin T.Nt} : .inr (.inr x) ∈ T.terms τ H ↔ x.2 < τ.idx x.1 := by
  rw [terms, inr_mem_disjSum, inr_mem_disjSum, mem_filter_univ]

theorem field_spec (τ : T.Success q cap) (μ : T.S.Mark) (a : (τ.hole μ).Arc) : (τ.field μ a).IsHermitian ∧
    SupportedOn ((τ.hole μ).fld (τ.opn μ) a) (τ.field μ a) ∧ ‖τ.field μ a‖ ≤ cap := (τ μ).2.2 a

/-- A sum over some of the terms in explicit form. -/
theorem sum_terms {M : Type*} [AddCommMonoid M] (g : T.Idx → M) (P : T.Idx → Prop) [DecidablePred P]
    (hg : ∀ Z, H.term Z = 0 → g (.inl Z) = 0) : ∑ e ∈ T.terms τ H with P e, g e =
      ∑ Z with T.Kept τ Z ∧ P (.inl Z), g (.inl Z) +
        (∑ μ, ∑ a with P (.inr (.inl (μ, a))), g (.inr (.inl (μ, a))) +
        ∑ μ, ∑ i with i < τ.idx μ ∧ P (.inr (.inr (μ, i))), g (.inr (.inr (μ, i)))) := by
  classical
  rw [terms, sum_filter, sum_disjSum, sum_disjSum]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · rw [← sum_filter, filter_filter]
    refine sum_subset_zero_on_sdiff (fun Z hZ => ?_) (fun Z hZ => ?_) fun _ _ => rfl
    · obtain ⟨h₁, h₂⟩ := (mem_filter_univ Z).mp hZ
      exact (mem_filter_univ Z).mpr ⟨h₁.1, h₂⟩
    · obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hZ
      obtain ⟨h₃, h₄⟩ := (mem_filter_univ Z).mp h₁
      exact hg Z (not_not.mp fun h₅ => h₂ ((mem_filter_univ Z).mpr ⟨⟨h₃, h₅⟩, h₄⟩))
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun μ _ => (sum_filter _ _).symm
  · rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    change (if i < τ.idx μ then if P (.inr (.inr (μ, i))) then g (.inr (.inr (μ, i))) else 0 else 0) = _
    by_cases h₁ : i < τ.idx μ
    · by_cases h₂ : P (.inr (.inr (μ, i)))
      · rw [if_pos h₁, if_pos h₂, if_pos ⟨h₁, h₂⟩]
      · rw [if_pos h₁, if_neg h₂, if_neg fun h => h₂ h.2]
    · rw [if_neg h₁, if_neg fun h => h₁ h.1]

/-- **The Hamiltonian after the trials as a sum of its terms.** -/
theorem ham_eq_sum (τ : T.Success q cap) (H : Interaction L q ρ₀ b)
    (B : T.S.Mark → Fin T.Nt → Op (Site L) q) : T.ham τ H B = ∑ e ∈ T.terms τ H, T.op τ H B e := by
  have h := sum_terms (τ := τ) (H := H) (T.op τ H B) (fun _ => True) fun Z h => h
  simp only [filter_true, and_true] at h
  rw [h, ham]
  simp only [op, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib]
  abel

/-- The unsuccessful trials lie in the last chamber. -/
theorem ch_of_collar {μ : T.S.Mark} {i : Fin T.Nt} (hi : i < τ.idx μ) (hp : p ∈ T.collar μ i) :
    T.ch τ.idx p = T.K₁ := by
  have h₀ := T.lengths
  obtain ⟨h₁, h₂⟩ := below_first hi ((mem_filter_univ p).mp hp).2
  refine ch_eq_K₁ ?_
  rw [(near_first' (j := τ.idx) (μ := μ) (by omega)).2.2.2]
  have h₃ : (((T.k₁ * T.u₁ : ℕ) : ℤ) + 1) ≤ -(T.first μ (τ.idx μ)).nrm μ.1 p := by omega
  have h₃ : ((T.k₁ * T.u₁ : ℕ) : ℝ) + 1 ≤ -((T.first μ (τ.idx μ)).nrm μ.1 p : ℝ) := by exact_mod_cast h₃
  linarith

theorem lev_eq (j : T.centerLine.Choice) (p : Site L) : T.lev j p = sectorLevel T.numCh (T.ch j p) := rfl

/-- The level of the last chamber. -/
theorem lev_of_ch_eq {j : T.centerLine.Choice} (h : T.ch j p = T.K₁) : 10 < T.lev j p := by
  have h₀ := T.le_k₁
  have h₁ : (T.K₁ : ℝ) = 2 * T.k₁ + 1 := by unfold K₁; push_cast; ring
  have h₂ : (1000 : ℝ) ≤ T.k₁ := by exact_mod_cast h₀
  have h₃ : (3 / 4 : ℝ) ≤ ((T.K₁ : ℝ) + 1 / 2) / T.numCh := by
    rw [numCh, le_div_iff₀ (by positivity)]
    push_cast
    rw [h₁]
    linarith
  rw [lev, h]
  linarith

/-- **The outside part of the Hamiltonian** consists of the terms that meet the levels below `-1`. -/
theorem outHam_eq_sum (τ : T.Success q cap) (H : Interaction L q ρ₀ b)
    (B : T.S.Mark → Fin T.Nt → Op (Site L) q) [DecidablePred fun e => ∃ x ∈ T.Sp τ e, T.lev τ.idx x < -1] :
    ∑ e ∈ T.terms τ H with ∃ x ∈ T.Sp τ e, T.lev τ.idx x < -1, T.op τ H B e = T.outHam τ H := by
  classical
  rw [outHam, sum_terms (τ := τ) (H := H) (T.op τ H B) (fun e => ∃ x ∈ T.Sp τ e, T.lev τ.idx x < -1)
    fun Z h => h]
  have h : ∑ μ, ∑ i with i < τ.idx μ ∧ ∃ x ∈ T.Sp τ (.inr (.inr (μ, i))), T.lev τ.idx x < -1,
      T.op τ H B (.inr (.inr (μ, i))) = 0 := sum_eq_zero fun μ _ => sum_eq_zero fun i hi => by
    obtain ⟨h₁, x, hx, h₂⟩ := (mem_filter_univ i).mp hi
    have := lev_of_ch_eq (ch_of_collar h₁ hx)
    linarith
  rw [h, add_zero, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg₂ _ (sum_congr (filter_congr fun Z _ => Iff.rfl) fun _ _ => rfl)
    (sum_congr rfl fun μ _ => ?_)
  rw [← sum_neg_distrib]
  exact sum_congr (filter_congr fun a _ => Iff.rfl) fun _ _ => rfl

/-! ### The sites in use -/

theorem mem_dom {j : T.centerLine.Choice} : p ∈ T.dom j ↔
    p ∈ T.S.disk ∧ ∀ μ, T.r₁ ≤ (T.first μ (j μ)).rho p + 4 * (T.N₁ * T.S.g) := mem_filter

/-- Sites near a first square belong to the disk. -/
theorem mem_disk_of_near {j : T.centerLine.Choice} {μ : T.S.Mark}
    (hp : (T.first μ (j μ)).rho p ≤ 2 * (T.Nt * T.V)) : p ∈ T.S.disk := by
  have h₀ := T.lengths
  have h₁ := (near_first' hp).1
  have h₂ := T.S.scale_D₁
  have h₃ := T.S.scale_D
  exact mem_disk_of_rho_lt (by omega)

/-- **The terms after the trials act on the sites in use.** -/
theorem Sp_subset (he : e ∈ T.terms τ H) : T.Sp τ e ⊆ T.dom τ.idx := by
  have h₀ := T.lengths
  have hr₀ : T.S.r₀ = ρ₀ := T.S.range_eq
  rcases e with Z | ⟨μ, a⟩ | ⟨μ, i⟩
  · obtain ⟨⟨h₁, h₂, -⟩, h₃⟩ := inl_mem_terms.mp he
    refine fun p hp => mem_dom.mpr ⟨h₁ hp, fun μ => ?_⟩
    have h₅ : DiamLE Z T.S.r₀ := by rw [hr₀]; exact H.range Z h₃
    have h₄ := le_rho_of_outer (R := T.first μ (τ.idx μ)) h₅ (h₂ μ) hp
    change T.r₁ ≤ (T.first μ (τ.idx μ)).rho p + T.N₁ * T.S.g + T.S.r₀ at h₄
    omega
  · intro p hp
    have h₁ := fld_near (j := τ.idx) (μ := μ) hp
    refine mem_dom.mpr ⟨mem_disk_of_near (j := τ.idx) (μ := μ) (by omega), fun μ' => ?_⟩
    by_cases h : μ = μ'
    · subst h; exact h₁.1
    · have := far_first h (τ.idx μ) (τ.idx μ') p
      omega
  · intro p hp
    have h₁ : i < τ.idx μ := inr_inr_mem_terms.mp he
    have h₂ : (T.first μ i).rho p ≤ 2 * T.r₁ := ((mem_filter_univ p).mp hp).2
    obtain ⟨h₃, h₄⟩ := below_first h₁ h₂
    refine mem_dom.mpr ⟨mem_disk_of_near (j := τ.idx) (μ := μ) (by omega), fun μ' => ?_⟩
    by_cases h : μ = μ'
    · subst h
      have := (T.first μ (τ.idx μ)).rho_eq μ.1 p
      omega
    · have := far_first h i (τ.idx μ') p
      omega

/-! ### The hypotheses of the comparison for many sectors -/

theorem op_isHermitian (hB : T.FailureTerms β B) (e : T.Idx) : (T.op τ H B e).IsHermitian := by
  rcases e with Z | x | x
  exacts [H.hermitian Z, (field_spec τ x.1 x.2).1.neg, (hB x.1 x.2).1]

theorem supportedOn_op (hB : T.FailureTerms β B) (e : T.Idx) : SupportedOn (T.Sp τ e) (T.op τ H B e) := by
  rcases e with Z | x | x
  exacts [H.support Z, (field_spec τ x.1 x.2).2.1.neg, (hB x.1 x.2).2.1]

/-- **The large terms.** Every field of a first square lies in the outer chambers, in the inner chambers, or
in one chamber of one sector. The operators of the unsuccessful trials lie in the inner chambers. -/
theorem large_spec (he : e ∈ T.terms τ H) (ho : ¬ e.isLeft = true) :
    (∀ x ∈ T.Sp τ e, T.ch τ.idx x < 1) ∨ (∀ x ∈ T.Sp τ e, T.K₁ ≤ T.ch τ.idx x) ∨
      (T.Sp τ e ⊆ T.core τ ∧ ∀ x ∈ T.Sp τ e, ∀ y ∈ T.Sp τ e,
        T.S.sec x = T.S.sec y ∧ T.ch τ.idx x = T.ch τ.idx y) := by
  have h₀ := T.lengths
  rcases e with Z | ⟨μ, a⟩ | ⟨μ, i⟩
  · exact absurd rfl ho
  · rcases fld_cases (j := τ.idx) (μ := μ) (τ.opn μ) a with h | h | ⟨b, c, h⟩
    · exact .inl fun x hx => by rw [h x hx]; exact Nat.one_pos
    · exact .inr (.inl fun x hx => (h x hx).ge)
    · refine .inr (.inr ⟨fun x hx => mem_biUnion.mpr ⟨(μ, a), mem_univ _, hx⟩, fun x hx y hy => ⟨?_, ?_⟩⟩)
      · have h₁ := fld_near (j := τ.idx) (μ := μ) hx
        have h₂ := fld_near (j := τ.idx) (μ := μ) hy
        rw [sec_lat (j := τ.idx) (μ := μ) (by omega) (by omega) (h x hx).1,
          sec_lat (j := τ.idx) (μ := μ) (by omega) (by omega) (h y hy).1]
      · rw [(h x hx).2, (h y hy).2]
  · exact .inr (.inl fun x hx => (ch_of_collar (inr_inr_mem_terms.mp he) hx).ge)

/-- A sum over some of the ordinary terms. -/
theorem sum_ordinary (P : T.Idx → Prop) [DecidablePred P] [DecidablePred fun Z => T.Kept τ Z ∧ H.term Z ≠ 0 ∧
    P (.inl Z)] : ∑ e ∈ T.terms τ H with e.isLeft = true ∧ P e, ‖T.op τ H B e‖ =
      ∑ Z with T.Kept τ Z ∧ H.term Z ≠ 0 ∧ P (.inl Z), ‖H.term Z‖ := by
  classical
  have h : ({e ∈ T.terms τ H | e.isLeft = true ∧ P e} : Finset _) =
      ({Z | T.Kept τ Z ∧ H.term Z ≠ 0 ∧ P (.inl Z)} : Finset _).map Function.Embedding.inl := by
    ext e
    rcases e with Z | a
    · simp [inl_mem_terms, and_assoc]
    · simp
  rw [h, sum_map]
  rfl

/-- The main marks at the ends of a sector. -/
theorem mark_mem_ends (μ : T.S.Mark) (b : Bool) : μ ∈
    ({(T.S.ends (if b then T.S.arcOf μ.1 (μ.2 + 1) else T.S.arcOf μ.1 μ.2)).1,
      (T.S.ends (if b then T.S.arcOf μ.1 (μ.2 + 1) else T.S.arcOf μ.1 μ.2)).2} : Finset T.S.Mark) := by
  rw [mem_insert, mem_singleton]
  cases b
  · exact end_after (R := T.S.toRingData) (f := μ.1) μ.2.isLt
  · exact end_before (R := T.S.toRingData) (f := μ.1) (m := μ.2 + 1) (Nat.succ_pos _) μ.2.isLt

/-- **The clearance at the lines.** The ordinary terms of one sector that cross one line within the distance
`l` of the fields have total norm at most `(16 ρ₀ + 8) b (l + w)`. -/
theorem clearance (i : T.S.Arc) {c l : ℕ} (hc : 1 ≤ c) (hc' : c + 1 < T.K₁) (hl : l < T.u₁ / 2) :
    ∑ e ∈ T.terms τ H with e.isLeft = true ∧ (∀ x ∈ T.Sp τ e, T.S.sec x = i) ∧
      (∃ x ∈ T.Sp τ e, T.ch τ.idx x = c) ∧ (∃ x ∈ T.Sp τ e, T.ch τ.idx x = c + 1) ∧
        ∃ x ∈ T.Sp τ e, ∃ y ∈ T.core τ, Site.dist x y ≤ l, ‖T.op τ H B e‖ ≤
          (16 * ρ₀ + 8) * b * (l + T.S.w) := by
  classical
  have hb := Restoration.strength_nonneg H
  have hr₀ : T.S.r₀ = ρ₀ := T.S.range_eq
  -- the sites above the openings on this line, at both ends of the sector and on both lateral faces
  set X : Finset (Site L) :=
    (({(T.S.ends i).1, (T.S.ends i).2} : Finset T.S.Mark) ×ˢ (univ : Finset Bool)).biUnion fun x =>
      (τ.hole x.1).lineBox (τ.opn x.1) (lat x.1.1 x.2, T.lineMark x.1.1 c) l with hX
  rw [sum_ordinary]
  refine (sum_norm_le H (X := X) fun Z hZ => ?_).trans ?_
  · obtain ⟨h₁, h₂, h₃, ⟨p, hp, ep⟩, ⟨p', hp', ep'⟩, x, hx, y, hy, hxy⟩ := (mem_filter_univ Z).mp hZ
    obtain ⟨⟨μ, a⟩, -, hy⟩ := mem_biUnion.mp hy
    obtain ⟨s, h₄, h₅⟩ := subset_lineBox (j := τ.idx) (μ := μ) (H.range Z h₂) (h₁.2.1 μ) hc hc' hp hp' ep
      ep' hx hy hxy (by omega)
    refine ⟨x, mem_inter.mpr ⟨hx, mem_biUnion.mpr ⟨(μ, s), mem_product.mpr ⟨?_, mem_univ _⟩, h₄ hx⟩⟩⟩
    have h₆ : (if s then T.S.arcOf μ.1 (μ.2 + 1) else T.S.arcOf μ.1 μ.2) = i := (h₅ x hx).symm.trans (h₃ x hx)
    rw [← h₆]
    exact mark_mem_ends μ s
  · have h₁ : #X ≤ 4 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) := by
      refine card_biUnion_le.trans
        ((sum_le_card_nsmul _ _ ((2 * ρ₀ + 1) * (2 * l + ρ₀)) fun x _ => ?_).trans ?_)
      · have := card_lineBox_le (R := τ.hole x.1) (τ.opn x.1) (lat x.1.1 x.2, T.lineMark x.1.1 c) l
        change _ ≤ (2 * T.S.r₀ + 1) * (2 * l + T.S.r₀) at this
        rwa [hr₀] at this
      · rw [smul_eq_mul, card_product, card_univ, Fintype.card_bool]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 card_le_two)
    have h₂ : (#X : ℝ) ≤ 4 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) := by exact_mod_cast h₁
    have h₃ : (ρ₀ : ℝ) ≤ T.S.w := by exact_mod_cast hr₀ ▸ T.S.range_le
    calc (#X : ℝ) * b ≤ 4 * ((2 * ρ₀ + 1) * (2 * l + ρ₀)) * b := by gcongr
      _ ≤ 4 * ((2 * ρ₀ + 1) * (2 * l + 2 * T.S.w)) * b := by
        gcongr
        linarith [(Nat.cast_nonneg ρ₀ : (0 : ℝ) ≤ ρ₀)]
      _ = _ := by ring

/-- **The main ring after the trials as a system of sectors and chambers.** The sectors are the arcs of the
virtual disk, and each of them has `K₁ + 1` chambers. Only the first one and the last one are not middle
chambers. -/
theorem sectorTerms (τ : T.Success q cap) (H : Interaction L q ρ₀ b) (hB : T.FailureTerms β B) :
    SectorTerms (T.dom τ.idx) Site.dist T.S.sec (T.ch τ.idx) 1 T.K₁ (T.terms τ H) (T.op τ H B) (T.Sp τ)
      (fun e => e.isLeft = true) (T.core τ) ((2 * ρ₀ + 1) ^ 2) ρ₀ (T.u₁ / 2) b T.S.w (16 * ρ₀ + 8) where
  herm e _ := op_isHermitian hB e
  supp e _ := supportedOn_op hB e
  nonneg := Restoration.strength_nonneg H
  triangle := Site.dist_triangle
  card e he ho := by
    rcases e with Z | a
    · exact EvoAux.card_le_of_diamLE (H.range Z (inl_mem_terms.mp he).2)
    · exact absurd ho (by simp)
  diam e he ho := by
    rcases e with Z | a
    · exact H.range Z (inl_mem_terms.mp he).2
    · exact absurd ho (by simp)
  incident x := by
    classical
    rw [sum_ordinary]
    exact (sum_le_sum_of_subset_of_nonneg
      (fun Z hZ => mem_filter.mpr ⟨mem_univ _, ((mem_filter_univ Z).mp hZ).2.2⟩)
      fun _ _ _ => norm_nonneg _).trans (H.strength x)
  dist_self := Site.dist_self
  inside e he := Sp_subset he
  near x hx y hy hd := by
    have h₀ := T.lengths
    have h₁ := supDist_le_dist x y
    have h₂ := SeparatedSigns.supDist_comm x y
    have h₃ := ch_le_add_one (T := T) (j := τ.idx) (p := x) (q := y) (by omega)
    have h₄ := ch_le_add_one (T := T) (j := τ.idx) (p := y) (q := x) (by omega)
    have h₅ := T.ch_le τ.idx x
    have h₆ := T.ch_le τ.idx y
    have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
    have hk := T.le_k₁
    by_cases hx' : 1 ≤ T.ch τ.idx x ∧ T.ch τ.idx x < T.K₁
    · exact .inr (.inr ⟨sec_eq_of_middle hx hx'.1 hx'.2 (by omega), h₃, h₄⟩)
    by_cases hy' : 1 ≤ T.ch τ.idx y ∧ T.ch τ.idx y < T.K₁
    · exact .inr (.inr ⟨(sec_eq_of_middle hy hy'.1 hy'.2 (by omega)).symm, h₃, h₄⟩)
    omega
  large e he ho := large_spec he ho
  clear i c l hc hc' hl := clearance i hc hc' hl

end Terms


/-! ### Sites with small levels, and the storage for the copies -/

section Levels
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {j : T.centerLine.Choice} {x y : Site L}

/-- **Sites with levels in `[-10, 10]`** lie in the middle chambers, close to the center line. -/
theorem small_level (h : |T.lev j x| ≤ 10) :
    1 ≤ T.ch j x ∧ T.ch j x < T.K₁ ∧ 4 * |T.centerLine.v j x| ≤ T.r₁ := by
  have h₀ := T.lengths
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have hk := T.le_k₁
  have hn : (T.numCh : ℝ) = 2 * T.k₁ + 2 := by unfold numCh K₁; push_cast; ring
  have hk' : (1000 : ℝ) ≤ T.k₁ := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < T.numCh := by rw [hn]; linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [lev] at h₁ h₂
  have h₃ : 2 / 5 ≤ ((T.ch j x : ℝ) + 1 / 2) / T.numCh := by linarith
  have h₄ : ((T.ch j x : ℝ) + 1 / 2) / T.numCh ≤ 3 / 5 := by linarith
  rw [le_div_iff₀ hn0, hn] at h₃
  rw [div_le_iff₀ hn0, hn] at h₄
  have h₅ : 1 ≤ T.ch j x := by
    have : (1 : ℝ) ≤ T.ch j x := by linarith
    exact_mod_cast this
  have h₆ : T.ch j x < T.K₁ := by
    have : (T.ch j x : ℝ) < (2 * T.k₁ + 1 : ℕ) := by push_cast; linarith
    rw [hK]; exact_mod_cast this
  refine ⟨h₅, h₆, ?_⟩
  have h₇ := (lt_ch_iff (T := T) (j := j) (p := x) ⟨T.ch j x - 1, by omega⟩).mp (by dsimp only; omega)
  have h₈ := mt (lt_ch_iff (T := T) (j := j) (p := x) ⟨T.ch j x, h₆⟩).mpr (lt_irrefl _)
  have h₉ := T.tie_bounds x
  rw [pos₁_eq] at h₇ h₈
  rw [Nat.cast_sub h₅, Nat.cast_one] at h₇
  have hu : (100000 : ℝ) ≤ T.u₁ := by exact_mod_cast (by omega : 100000 ≤ T.u₁)
  have hr : (T.r₁ : ℝ) = (T.k₁ + 20) * T.u₁ := by unfold r₁; push_cast; ring
  have h₁₀ : -((2 * (T.k₁ : ℝ) + 7) / 10 * T.u₁) ≤ ((T.ch j x : ℝ) - 1 - T.k₁) * T.u₁ := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h₁₁ : ((T.ch j x : ℝ) - T.k₁) * T.u₁ ≤ (2 * (T.k₁ : ℝ) + 7) / 10 * T.u₁ :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h₁₂ : 4 * ((2 * (T.k₁ : ℝ) + 7) / 10 * T.u₁) + 4 ≤ T.r₁ := by
    rw [hr]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.k₁) (by linarith : (0 : ℝ) ≤ T.u₁)]
  have h₁₃ : |T.centerLine.v j x| ≤ (2 * (T.k₁ : ℝ) + 7) / 10 * T.u₁ + 1 := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- The distance from the center of the sites close to the center line. -/
theorem rho_of_small (h : 4 * |T.centerLine.v j x| ≤ T.r₁) :
    T.S.rho x ≤ T.S.r ∧ T.S.r ≤ T.S.rho x + 2 * T.r₁ + T.Nt * T.V := by
  have h₀ := T.lengths
  have e₁ : T.centerLine.rho x = T.S.rho x := rfl
  have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
  have h₃ := T.centerLine.h_nonneg j x
  have h₄ : T.centerLine.h j x ≤ T.Nt * T.V := by
    have := T.centerLine.h_le j x
    exact_mod_cast this
  have hr : (0 : ℝ) ≤ T.r₁ := Nat.cast_nonneg _
  obtain ⟨h₅, h₆⟩ := abs_le.mp (by linarith : |T.centerLine.v j x| ≤ T.r₁ / 4)
  rw [v, e₁, e₂, Nat.cast_sub (by omega)] at h₅ h₆
  constructor
  · have : (T.S.rho x : ℝ) ≤ T.S.r := by linarith
    exact_mod_cast this
  · have : (T.S.r : ℝ) ≤ T.S.rho x + 2 * T.r₁ + T.Nt * T.V := by linarith
    exact_mod_cast this

/-- On every line in the normal direction there are at most `r₁` sites close to the center line. -/
theorem card_column_le (j : T.centerLine.Choice) (f : Fin 4) (t : ℤ) :
    #{x : Site L | 4 * |T.centerLine.v j x| ≤ T.r₁ ∧ T.S.nrm f x = T.S.rho x ∧ T.S.tan f x = t} ≤ T.r₁ := by
  have h₀ := T.lengths
  set X : Finset (Site L) :=
    {x | 4 * |T.centerLine.v j x| ≤ T.r₁ ∧ T.S.nrm f x = T.S.rho x ∧ T.S.tan f x = t} with hX
  rcases X.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨q, hq, hmin⟩ := exists_min_image X T.S.rho h
  obtain ⟨hq₁, hq₂, hq₃⟩ := (mem_filter_univ q).mp hq
  have h₁ : ∀ p ∈ X, T.S.rho p ∈ Ico (T.S.rho q) (T.S.rho q + T.r₁) := fun p hp => by
    obtain ⟨hp₁, hp₂, hp₃⟩ := (mem_filter_univ p).mp hp
    have h₂ := hmin p hp
    refine mem_Ico.mpr ⟨h₂, ?_⟩
    have h₃ := (rho_of_small hp₁).1
    have h₄ := (rho_of_small hq₁).1
    have h₅ := T.S.supDist_eq_face f (p := q) (q := p) (by omega)
    rw [hq₂, hp₂, hq₃, hp₃] at h₅
    have h₆ : T.S.rho p = T.S.rho q + supDist q p := by omega
    have h₆ : (T.S.rho p : ℝ) = T.S.rho q + supDist q p := by exact_mod_cast h₆
    have h₇ := abs_le.mp (by linarith : |T.centerLine.v j p| ≤ T.r₁ / 4)
    have h₈ := abs_le.mp (by linarith : |T.centerLine.v j q| ≤ T.r₁ / 4)
    have h₉ := T.centerLine.h_le_add j q p
    have e₁ : T.centerLine.rho p = T.S.rho p := rfl
    have e₂ : T.centerLine.rho q = T.S.rho q := rfl
    rw [v, e₁] at h₇
    rw [v, e₂] at h₈
    have hr : (1 : ℝ) ≤ T.r₁ := by exact_mod_cast (by omega : 1 ≤ T.r₁)
    have : (T.S.rho p : ℝ) < T.S.rho q + T.r₁ := by linarith
    exact_mod_cast this
  have h₂ : Set.InjOn T.S.rho (X : Set (Site L)) := fun p hp p' hp' e => by
    obtain ⟨-, hp₃, hp₄⟩ := (mem_filter_univ p).mp (mem_coe.mp hp)
    obtain ⟨-, hp₃', hp₄'⟩ := (mem_filter_univ p').mp (mem_coe.mp hp')
    exact ext_face (R := T.S.toRingData) f (by rw [hp₃, hp₃', e]) (by rw [hp₄, hp₄'])
  refine (card_le_card_of_injOn T.S.rho h₁ h₂).trans ?_
  rw [Nat.card_Ico]
  omega

/-- **The number of sites with small levels** in one sector. -/
theorem card_small_le (j : T.centerLine.Choice) (a : T.S.Arc) :
    #{x : Site L | T.S.sec x = a ∧ 4 * |T.centerLine.v j x| ≤ T.r₁} ≤ 168 * T.r₁ * T.S.u := by
  have h₀ := T.lengths
  set X : Finset (Site L) := {x | T.S.sec x = a ∧ 4 * |T.centerLine.v j x| ≤ T.r₁} with hX
  have h (f : Fin 4) : #{x ∈ X | T.S.nrm f x = T.S.rho x} ≤ T.r₁ * (41 * T.S.u + 1) := by
    rcases ({x ∈ X | T.S.nrm f x = T.S.rho x} : Finset (Site L)).eq_empty_or_nonempty with h₁ | h₁
    · rw [h₁, card_empty]; exact Nat.zero_le _
    obtain ⟨q, hq, hmin⟩ := exists_min_image _ (T.S.tan f) h₁
    obtain ⟨hq₁, hq₂⟩ := (mem_filter_univ q).mp (mem_filter.mp hq).1
    refine (card_le_mul_card_image_of_maps_to (f := T.S.tan f)
      (t := Ico (T.S.tan f q) (T.S.tan f q + (41 * T.S.u + 1 : ℕ))) (fun p hp => ?_) T.r₁
      fun t _ => ?_).trans_eq ?_
    · obtain ⟨hp₁, hp₂⟩ := (mem_filter_univ p).mp (mem_filter.mp hp).1
      refine mem_Ico.mpr ⟨hmin p hp, ?_⟩
      have h₆ := rho_of_small hp₂
      have h₇ := rho_of_small hq₂
      have h₈ := supDist_le_of_sec_eq (R := T.S.toRingData) (hp₁.trans hq₁.symm) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
      have h₉ := T.S.supDist_eq_face f (p := p) (q := q) (by omega)
      omega
    · refine (card_le_card fun p hp => ?_).trans (card_column_le j f t)
      obtain ⟨hp, ht⟩ := mem_filter.mp hp
      obtain ⟨hp, hf⟩ := mem_filter.mp hp
      exact (mem_filter_univ p).mpr ⟨((mem_filter_univ p).mp hp).2, hf, ht⟩
    · rw [Int.card_Ico]
      congr 1
      omega
  have h₁ : X ⊆ (univ : Finset (Fin 4)).biUnion fun f => {x ∈ X | T.S.nrm f x = T.S.rho x} := fun p hp =>
    mem_biUnion.mpr ⟨T.S.face p, mem_univ _, mem_filter.mpr ⟨hp, T.S.nrm_face p⟩⟩
  refine (card_le_card h₁).trans ((card_biUnion_le_card_mul _ _ _ fun f _ => h f).trans ?_)
  rw [card_univ, Fintype.card_fin]
  calc 4 * (T.r₁ * (41 * T.S.u + 1)) = 4 * T.r₁ * (41 * T.S.u + 1) := by ring
    _ ≤ 4 * T.r₁ * (42 * T.S.u) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The rooms of the virtual disk are large enough for the copies. -/
theorem card_small_le_room (j : T.centerLine.Choice) (a : T.S.Arc) :
    #{x ∈ T.dom j | T.S.sec x = a ∧ |sectorLevel T.numCh (T.ch j x)| ≤ 6} ≤ #(T.S.room a) := by
  have h₀ := T.lengths
  have h₁ : T.S.u / 2 ≤ T.S.roomLen a := by
    rcases a with ⟨f, i⟩ | c
    · have := T.S.gap f (T.S.lo i) (T.S.hi i) (Nat.lt_succ_self _)
      simp only [roomLen]
      omega
    · simp only [roomLen]
      omega
  refine (card_le_card fun x hx => ?_).trans ((card_small_le j a).trans ?_)
  · obtain ⟨-, h₂, h₃⟩ := mem_filter.mp hx
    exact (mem_filter_univ x).mpr ⟨h₂, (small_level (h₃.trans (by norm_num))).2.2⟩
  · refine le_trans ?_ (T.S.le_card_room a)
    calc 168 * T.r₁ * T.S.u ≤ 168 * T.r₁ * (3 * (T.S.u / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 504 * T.r₁ * (T.S.u / 2) := by ring
      _ ≤ T.S.N * T.S.g * T.S.roomLen a := Nat.mul_le_mul (by omega) h₁

/-- **The rooms lie deep inside.** Their sites are in use, and they lie in the last chamber. -/
theorem room_deep {a : T.S.Arc} (hx : x ∈ T.S.room a) : x ∈ T.dom j ∧ T.ch j x = T.K₁ := by
  have h₀ := T.lengths
  obtain ⟨-, -, h₁, -⟩ := room_spec hx
  change T.S.rho x + 2 * (T.S.N * T.S.g) ≤ T.S.r at h₁
  constructor
  · refine mem_dom.mpr ⟨mem_disk_of_rho_lt (by omega), fun μ => ?_⟩
    by_contra h₂
    have h₃ := near_first (j := j) (μ := μ) (p := x) (by omega)
    have h₄ := (T.first_coords (μ := μ) (i := j μ) (p := x) (by omega)).1
    have h₅ := (T.first μ (j μ)).rho_eq μ.1 x
    have h₆ := T.depth_le (j μ)
    omega
  · refine ch_eq_K₁ ?_
    have e₁ : T.centerLine.rho x = T.S.rho x := rfl
    have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
    have h₄ : T.centerLine.h j x ≤ T.Nt * T.V := by
      have := T.centerLine.h_le j x
      exact_mod_cast this
    rw [v, e₁, e₂, Nat.cast_sub (by omega)]
    have h₅ : (T.S.rho x : ℝ) + T.r₁ + T.Nt * T.V + (T.k₁ * T.u₁ : ℕ) + 1 ≤ T.S.r := by
      exact_mod_cast (by omega : T.S.rho x + T.r₁ + T.Nt * T.V + T.k₁ * T.u₁ + 1 ≤ T.S.r)
    linarith

/-- **The storage for the copies** of the sites with levels in `[-6, 6]`: the copies lie in the rooms. -/
theorem exists_store (j : T.centerLine.Choice) : ∃ store : Site L → Site L,
    Set.InjOn store {x | x ∈ T.dom j ∧ |sectorLevel T.numCh (T.ch j x)| ≤ 6} ∧
      ∀ x ∈ T.dom j, |sectorLevel T.numCh (T.ch j x)| ≤ 6 → store x ∈ T.S.room (T.S.sec x) :=
  exists_sectorStore (T := T.S.room) (fun a => card_small_le_room j a) fun _ _ h => disjoint_room h

/-- **The pressure corrections act in the first chamber.** -/
theorem outer_of_mem_sdiff_deep (hx : x ∈ T.S.disk \ T.S.deep) : x ∈ T.dom j ∧ T.ch j x = 0 := by
  have h₀ := T.lengths
  have h₁ := T.S.scale_D₁
  have h₂ := T.S.scale_D
  obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hx
  have h₅ : T.S.r + T.S.D < T.S.rho x + T.S.D / 8 := not_le.mp fun h => h₄ (mem_deep.mpr ⟨h₃, h⟩)
  constructor
  · refine mem_dom.mpr ⟨h₃, fun μ => ?_⟩
    by_contra h₆
    have h₇ := (near_first (j := j) (μ := μ) (p := x) (by omega)).1
    omega
  · refine ch_eq_zero ?_
    have e₁ : T.centerLine.rho x = T.S.rho x := rfl
    have e₂ : T.centerLine.r = T.S.r - T.r₁ := rfl
    have h₆ := T.centerLine.h_nonneg j x
    rw [v, e₁, e₂, Nat.cast_sub (by omega)]
    have h₇ : (T.S.r : ℝ) + (T.k₁ * T.u₁ : ℕ) + 1 ≤ T.S.rho x + T.r₁ := by
      exact_mod_cast (by omega : T.S.r + T.k₁ * T.u₁ + 1 ≤ T.S.rho x + T.r₁)
    linarith

end Levels

/-! ### Sizes -/

section Sizes
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {q : ℕ} {cap b β : ℝ} {τ : T.Success q cap}
  {H : Interaction L q ρ₀ b} {B : T.S.Mark → Fin T.Nt → Op (Site L) q}

theorem card_dom_le (T : TwoRings G) (j : T.centerLine.Choice) : #(T.dom j) ≤ 100 * T.S.r ^ 2 :=
  (card_le_card (filter_subset _ _)).trans T.S.card_disk_le

/-- The number of the main marks. -/
theorem marks_le (T : TwoRings G) : T.S.K * T.S.u ≤ 3 * T.S.r := by
  have h₀ := T.lengths
  have hK := T.S.one_le_K
  have h₁ : ∀ n (h : n < T.S.K), T.S.pos 0 ⟨0, hK⟩ + (n * T.S.u : ℕ) ≤ T.S.pos 0 ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      have h₂ := ih (by omega)
      have h₃ := T.S.gap 0 ⟨n, by omega⟩ ⟨n + 1, h⟩ (Nat.lt_succ_self n)
      rw [Nat.succ_mul]
      push_cast at h₂ ⊢
      omega
  have h₂ := h₁ (T.S.K - 1) (by omega)
  have h₃ := T.S.pos_le 0 ⟨0, hK⟩
  have h₄ := T.S.pos_le 0 ⟨T.S.K - 1, by omega⟩
  have h₅ : T.S.K * T.S.u = (T.S.K - 1) * T.S.u + T.S.u := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

/-- The numbers of the arcs of all first squares and of all trials are smaller than `r`. -/
theorem counts_le (T : TwoRings G) : 4 * T.S.K ≤ T.S.r ∧ 4 * T.S.K * (4 * T.K₁) ≤ T.S.r ∧
    4 * T.S.K * T.Nt ≤ T.S.r := by
  have h₀ := T.lengths
  have h₁ := T.marks_le
  have h₂ : T.k₁ * 1 ≤ T.k₁ * T.u₁ := Nat.mul_le_mul_left _ (by omega)
  have h₃ : T.Nt * 1 ≤ T.Nt * T.V := Nat.mul_le_mul_left _ (by omega)
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have key : ∀ n, 12 * n ≤ T.S.u → 4 * T.S.K * n ≤ T.S.r := fun n hn => by
    have h₄ : T.S.K * (12 * n) ≤ 3 * T.S.r := (Nat.mul_le_mul_left _ hn).trans h₁
    have h₅ : T.S.K * (12 * n) = 3 * (4 * T.S.K * n) := by ring
    omega
  refine ⟨?_, key _ (by omega), key _ (by omega)⟩
  have := key 1 (by omega)
  omega

/-- **The total norm of all terms.** -/
theorem sum_norm_op_le (hB : T.FailureTerms β B) (hcap : 0 ≤ cap) (hβ : 0 ≤ β) :
    ∑ e ∈ T.terms τ H, ‖T.op τ H B e‖ ≤ 100 * T.S.r ^ 2 * b + T.S.r * cap + T.S.r * β := by
  classical
  have hb := Restoration.strength_nonneg H
  obtain ⟨-, h₁, h₂⟩ := T.counts_le
  have h₃ : ∑ Z with T.Kept τ Z ∧ H.term Z ≠ 0, ‖H.term Z‖ ≤ 100 * T.S.r ^ 2 * b := by
    refine (sum_norm_le H (X := T.S.disk) fun Z hZ => ?_).trans ?_
    · obtain ⟨⟨h₄, h₅, -⟩, -⟩ := (mem_filter_univ Z).mp hZ
      obtain ⟨p, hp, -⟩ := (h₅ (0, ⟨0, T.S.one_le_K⟩)).2
      exact ⟨p, mem_inter.mpr ⟨hp, h₄ hp⟩⟩
    · gcongr
      exact_mod_cast T.S.card_disk_le
  have h₄ : ∑ x : T.S.Mark × T.Arc₁, ‖-τ.field x.1 x.2‖ ≤ T.S.r * cap := by
    refine (sum_le_card_nsmul _ _ cap fun x _ => (norm_neg _).trans_le (field_spec τ x.1 x.2).2.2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hcap
    have h₅ : #(univ : Finset (T.S.Mark × T.Arc₁)) = 4 * T.S.K * (4 * T.K₁) := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      congr 1
    rw [h₅]
    exact_mod_cast h₁
  have h₅ : ∑ x : T.S.Mark × Fin T.Nt with x.2 < τ.idx x.1, ‖B x.1 x.2‖ ≤ T.S.r * β := by
    refine (sum_le_card_nsmul _ _ β fun x _ => (hB x.1 x.2).2.2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have h₆ : #{x : T.S.Mark × Fin T.Nt | x.2 < τ.idx x.1} ≤ 4 * T.S.K * T.Nt := by
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast h₆.trans h₂
  rw [terms, sum_disjSum, sum_disjSum, ← add_assoc]
  exact add_le_add (add_le_add h₃ h₄) h₅

end Sizes

/-! ### The comparison of pressures -/

section Comparison
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {T : TwoRings G} {q : ℕ} {cap b β : ℝ}
  {B : T.S.Mark → Fin T.Nt → Op (Site L) q}

/-- **The comparison of pressures after the trials, explicit form.** If the pressures of
`T.outHam τ H - ∑ₐ F a + B₁` and `T.outHam τ H - ∑ₐ F a + B₂` compare for all separate fields `F` of the main
ring with norms at most `M ^ (2 a + 40)`, then so do those of `T.ham τ H B + B₁` and `T.ham τ H B + B₂`, with
the additional error `M⁻ᵃ`. -/
theorem pressureComparison_explicit [NeZero q] (τ : T.Success q cap) (H : Interaction L q ρ₀ b)
    (hB : T.FailureTerms β B) {C₀ a d M : ℝ} (ha : 0 ≤ a)
    (hd : corridorScale q ((2 * ρ₀ + 1) ^ 2) ρ₀ C₀ (16 * ρ₀ + 8) a ≤ d) (hb : b ≤ d)
    (hw : (T.S.w : ℝ) ≤ d ^ 4) (hu : 3 * d ^ 20 * (ρ₀ + 1) ≤ (T.u₁ / 2 : ℕ)) (hM : 2 ≤ M)
    (hlog : Real.log M ≤ C₀ * d ^ 4)
    (hn : 3000 * (a + 21) * d ^ 32 * Real.log M ≤ T.numCh) (hdim : #(T.dom τ.idx) * Real.log q ≤ M)
    (hsec : (Fintype.card T.S.Arc : ℝ) ≤ M) (hnorm : ∑ e ∈ T.terms τ H, ‖T.op τ H B e‖ ≤ M) :
    PressureComparison (T.S.disk \ T.S.deep) (T.ham τ H B)
      (fun F : T.MainFields τ.idx q (M ^ (2 * a + 40)) => T.outHam τ H - ∑ α, F.1 α) M (M ^ (-a)) := by
  intro B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η₀ hη
  obtain ⟨store, hinj, hstore⟩ := exists_store (T := T) τ.idx
  have hk := T.le_k₁
  have hK : T.K₁ = 2 * T.k₁ + 1 := rfl
  have hN : T.numCh = T.K₁ + 1 := rfl
  rw [ham_eq_sum]
  refine sector_pressure_le ha (by positivity) (sectorTerms τ H hB) hd hb hw hu hM hlog hn (by omega)
    (by omega) hdim hsec hnorm (fun x hx => (outer_of_mem_sdiff_deep hx).1)
    (fun x hx => by rw [(outer_of_mem_sdiff_deep hx).2]; exact Nat.one_pos) h₁ h₂ s₁ s₂ n₁ n₂ hinj
    (fun x hx h => ?_) fun F hF => ?_
  · obtain ⟨h₃, h₄⟩ := room_deep (j := τ.idx) (hstore x hx h)
    exact ⟨h₃, lev_of_ch_eq h₄⟩
  · have h₃ := hη ⟨F, fun α => ⟨(hF α).1, (hF α).2.2.mono fun x hx => ?_, (hF α).2.1⟩⟩
    · rw [← outHam_eq_sum τ H B] at h₃
      exact h₃
    · rcases mem_union.mp hx with h₄ | h₄
      · exact mem_union_left _ h₄
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h₄
        obtain ⟨h₅, h₆, h₇⟩ := mem_filter.mp hy
        exact mem_union_right _ (h₆ ▸ hstore y h₅ h₇)

end Comparison

end TwoRings

/-- **The comparison of pressures for a fixed assignment of the first squares**, Section 15.4. For every
`a ≥ 0` there is a constant `C`, which depends only on `a`, the dimension `q` of a spin and the range `ρ₀`,
with the following property. Let `d ≥ C` with `b ≤ d` and `w ≤ d⁴`. Let `M` bound the sizes, with
`log M ≤ d⁴`. If the marks of the first squares have gaps `u₁ ≥ C d²⁰` and every face has at least
`C d³² log M` of them, then the comparison of pressures passes from the outside part of the main ring with
separate fields to the Hamiltonian after the trials, with the error `M⁻ᵃ`. The pressure corrections act far
outside of the main ring. -/
theorem exists_main_comparison (q ρ₀ : ℕ) [NeZero q] {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} (T : TwoRings G) (H : Interaction L q ρ₀ b) {cap β : ℝ}
      (τ : T.Success q cap) {B : T.S.Mark → Fin T.Nt → Op (Site L) q} {d M : ℝ}, T.FailureTerms β B →
      0 ≤ cap → 0 ≤ β → C ≤ d → b ≤ d → (T.S.w : ℝ) ≤ d ^ 4 → C * d ^ 20 ≤ T.u₁ → 2 ≤ M → Real.log M ≤ d ^ 4 →
      C * d ^ 32 * Real.log M ≤ T.k₁ → 100 * (T.S.r : ℝ) ^ 2 * Real.log q ≤ M →
      100 * (T.S.r : ℝ) ^ 2 * b + T.S.r * cap + T.S.r * β + T.S.r ≤ M →
      PressureComparison (T.S.disk \ T.S.deep) (T.ham τ H B)
        (fun F : T.MainFields τ.idx q (M ^ (2 * a + 40)) => T.outHam τ H - ∑ α, F.1 α) M (M ^ (-a)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = max (corridorScale q ((2 * ρ₀ + 1) ^ 2) ρ₀ 1 (16 * ρ₀ + 8) a)
    (3000 * (a + 21) + 8 * (ρ₀ + 1)) := ⟨_, rfl⟩
  have hρ : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
  have c₁ : corridorScale q ((2 * ρ₀ + 1) ^ 2) ρ₀ 1 (16 * ρ₀ + 8) a ≤ C := hC ▸ le_max_left _ _
  have c₂ : 3000 * (a + 21) + 8 * ((ρ₀ : ℝ) + 1) ≤ C := hC ▸ le_max_right _ _
  clear hC
  refine ⟨C, by linarith, ?_⟩
  intro L _ b G T H cap β τ B d M hB hcap hβ hd hb hw hu hM hlog hn hdim hnorm
  have hb0 := Restoration.strength_nonneg H
  have hd1 : 1 ≤ d := by linarith
  have hr : (0 : ℝ) ≤ T.S.r := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  refine TwoRings.pressureComparison_explicit τ H hB ha (c₁.trans hd) hb hw ?_ hM (by rwa [one_mul])
    ?_ ?_ ?_ ?_
  · -- the gaps of the marks of the first squares
    have h₁ : (T.u₁ : ℝ) ≤ 2 * (T.u₁ / 2 : ℕ) + 1 := by exact_mod_cast (by omega : T.u₁ ≤ 2 * (T.u₁ / 2) + 1)
    have h₂ : (8 * ((ρ₀ : ℝ) + 1)) * d ^ 20 ≤ C * d ^ 20 := by gcongr; linarith
    have h₃ : 1 ≤ d ^ 20 := one_le_pow₀ hd1
    nlinarith
  · -- the number of chambers
    have h₁ : (T.k₁ : ℝ) ≤ T.numCh := by
      exact_mod_cast (by unfold TwoRings.numCh TwoRings.K₁; omega : T.k₁ ≤ T.numCh)
    refine le_trans ?_ (hn.trans h₁)
    gcongr
    linarith
  · -- the dimension
    refine le_trans ?_ hdim
    have h₁ : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg _
    gcongr
    exact_mod_cast T.card_dom_le τ.idx
  · have h₁ : Fintype.card T.S.Arc = 4 * T.S.K := T.S.card_arc
    have h₂ : ((4 * T.S.K : ℕ) : ℝ) ≤ T.S.r := by exact_mod_cast T.counts_le.1
    rw [h₁]
    have : 0 ≤ 100 * (T.S.r : ℝ) ^ 2 * b + T.S.r * cap + T.S.r * β := by positivity
    linarith
  · refine (TwoRings.sum_norm_op_le hB hcap hβ).trans ?_
    linarith

end GibbsDepth
