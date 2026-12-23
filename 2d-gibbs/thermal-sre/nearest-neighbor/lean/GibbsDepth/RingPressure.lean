import GibbsDepth.RingMarkov
import GibbsDepth.OrderOnSpins
import GibbsDepth.MeshScales
import GibbsDepth.DiskOrder
import GibbsDepth.OrdinaryReference

/-!
# The comparison of pressures for a disk with one ring (Propositions 12 and 13, Section 14)

Two Hamiltonians on a disk have the same ordinary terms, and they differ by operators `B⁺`, `B⁻` far outside
of a ring. If their pressures are ordered after the ring has been opened, for every choice of the openings
and for arbitrary separate fields on the arcs, then they are ordered for the full disk, up to a small error.

## The proof

1. **Trials, Section 14.2.** At every mark the candidates are tried from the inside until the first success.
  The deleted terms at a candidate are those that cross the boundary of its square,
  `RingData.squareCrossing`, and `RingData.squareCrossing_norm_le` bounds their cost by `12 (ρ₀ + 1) (1 + b)
  w`. By `Interaction.SquareTrials.pressure_ge` it is enough to compare the Hamiltonians after the successes
  `σ`.
2. **The terms after the successes.** No term touches an opening, except for the terms inside the opened
  squares. These do not interact with the rest, and they drop out: `RingData.sum_sub_crossing`,
  `RingData.success_le_iff`. The additions of the failed squares lie deep inside:
  `RingData.ringTerms_of_success`.
3. **Fixed openings.** `RingTerms.pressure_le` in `GibbsDepth.RingMarkov`. Together this gives
  `RingData.pressure_le_explicit`, with explicit errors.
4. **The parameters.** For `A = a + 9` there are `n₁ = ⌈6 A log r⌉` and `n₂ = ⌈6 A log s⌉` steps, the sizes
  are `Λ = r^A`, `Λ₀ = Λ₁ = s^A`, and the cap for the fields is `r^{12 A}`: `RingPressure.ringParams`,
  `RingPressure.ringError_le`. All conditions follow from one, that `x = log s` is large and `Γ x⁴ ≤
  s^{1/8}` for a large constant `Γ`, see `RingPressure.Lengths`.

## Main results

* `referenceStates`: the reference states of Section 12.5 in the form that is needed here, from
  `exists_ordinary_reference`.
* `exists_ring_comparison`: the comparison for one ring, as a `PressureComparison` with the error `2
  s^{-a}`.
* `exists_ring_pressure`: the same with the error `s^{-a}` and with all hypotheses written out.
* `exists_disk_comparison`: the comparison for a disk of the mesh, in the form that is needed in
  `exists_order_disk`.
* `exists_mesh_comparison`: the comparison for the lengths in `GibbsDepth.MeshScales`. There all numerical
  conditions are verified, so they can be satisfied.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The terms that cross a small square -/

namespace RingPressure

section Count
variable {L : ℕ} [NeZero L]

/-- The points of the cycle at distance in `(w - n, w]` from zero. -/
theorem card_cyc_shell (w n : ℕ) : #{a : ZMod L | cyc a ≤ w ∧ w < cyc a + n} ≤ 2 * n := by
  have h1 : #{a : ZMod L | cyc a ≤ w ∧ w < cyc a + n} ≤
      #((Finset.Ioc ((w : ℤ) - n) w) ∪ (Finset.Ico (-(w : ℤ)) (-(w : ℤ) + n))) := by
    refine card_le_card_of_injOn (fun a => a.valMinAbs) (fun a ha => ?_)
      (ZMod.injective_valMinAbs.injOn)
    obtain ⟨h1, h2⟩ := (mem_filter_univ a).mp (mem_coe.mp ha)
    unfold cyc at h1 h2
    rw [mem_coe, mem_union, mem_Ioc, mem_Ico]
    dsimp only
    omega
  refine h1.trans ((card_union_le _ _).trans ?_)
  rw [Int.card_Ioc, Int.card_Ico]
  omega

theorem card_cyc_le (w : ℕ) : #{a : ZMod L | cyc a ≤ w} ≤ 2 * w + 1 := by
  have h1 : #{a : ZMod L | cyc a ≤ w} ≤ #(Finset.Icc (-(w : ℤ)) w) := by
    refine card_le_card_of_injOn (fun a => a.valMinAbs) (fun a ha => ?_)
      (ZMod.injective_valMinAbs.injOn)
    have h1 := (mem_filter_univ a).mp (mem_coe.mp ha)
    unfold cyc at h1
    rw [mem_coe, mem_Icc]
    dsimp only
    omega
  refine h1.trans ?_
  rw [Int.card_Icc]
  omega

/-- A square of radius `w` has at most `4 n (2 w + 1)` sites within `n` of its complement. -/
theorem card_shell_le (c : Site L) (w n : ℕ) :
    #{p : Site L | supDist p c ≤ w ∧ w < supDist p c + n} ≤ 4 * n * (2 * w + 1) := by
  set A : Finset (ZMod L) := {a | cyc a ≤ w ∧ w < cyc a + n} with hA
  set B : Finset (ZMod L) := {a | cyc a ≤ w} with hB
  have h1 : #{p : Site L | supDist p c ≤ w ∧ w < supDist p c + n} ≤ #(A ×ˢ B ∪ B ×ˢ A) := by
    refine card_le_card_of_injOn (fun p => p - c) (fun p hp => ?_) (sub_left_injective.injOn)
    have h2 := (mem_filter_univ p).mp (mem_coe.mp hp)
    have h3 : supDist p c = max (cyc (p.1 - c.1)) (cyc (p.2 - c.2)) := rfl
    rw [h3] at h2
    rw [mem_coe, mem_union, mem_product, mem_product, hA, hB, mem_filter_univ, mem_filter_univ,
      mem_filter_univ, mem_filter_univ, Prod.fst_sub, Prod.snd_sub]
    omega
  refine h1.trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product]
  have h4 : #A ≤ 2 * n := card_cyc_shell w n
  have h5 : #B ≤ 2 * w + 1 := card_cyc_le w
  calc #A * #B + #B * #A = 2 * (#A * #B) := by ring
    _ ≤ 2 * (2 * n * (2 * w + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h5)
    _ = _ := by ring

end Count

end RingPressure

namespace RingData
variable {L : ℕ} [NeZero L] (R : RingData L)

/-- The nonzero terms of a family. The term with empty support is a multiple of the identity. -/
def nonzeroTerms {q ρ₀ : ℕ} {b : ℝ} (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L))) :
    Finset (Finset (Site L)) := by
  classical exact {Z ∈ F | Z.Nonempty ∧ H.term Z ≠ 0}

/-- **The terms of `F` that cross the boundary of a small square.** They are deleted in a success. -/
def squareCrossing (F : Finset (Finset (Site L))) (μ : R.Mark) (k : Fin R.N) : Finset (Finset (Site L)) :=
  {Z ∈ F | ¬ Disjoint Z (R.Sq μ k) ∧ ¬ Z ⊆ R.Sq μ k}

/-- The region of a candidate: its square with a collar. -/
def collar (μ : R.Mark) (k : Fin R.N) : Finset (Site L) := thicken (R.Sq μ k) (R.w + R.s + R.r₀)

variable {R} {q ρ₀ : ℕ} {b : ℝ} {H : Interaction L q ρ₀ b} {F : Finset (Finset (Site L))}

theorem mem_nonzeroTerms {Z : Finset (Site L)} :
    Z ∈ nonzeroTerms H F ↔ Z ∈ F ∧ Z.Nonempty ∧ H.term Z ≠ 0 := by
  classical
  unfold nonzeroTerms
  exact mem_filter

theorem ctr_mem_collar (μ : R.Mark) (k : Fin R.N) : R.ctr μ k ∈ R.collar μ k := by
  refine subset_thicken _ _ ((mem_filter_univ _).mpr ?_)
  have h1 : supDist (R.ctr μ k) (R.ctr μ k) = 0 := by simp [supDist, cyc]
  rw [h1]
  exact Nat.zero_le _

/-- A crossing term stays within `ρ₀` of the square. -/
theorem crossing_near (hF : ∀ Z ∈ F, DiamLE Z ρ₀) {μ : R.Mark} {k : Fin R.N} {Z : Finset (Site L)}
    (hZ : Z ∈ R.squareCrossing F μ k) {x : Site L} (hx : x ∈ Z) : ∃ z ∈ R.Sq μ k, Site.dist x z ≤ ρ₀ := by
  obtain ⟨h1, h2, -⟩ := mem_filter.mp hZ
  obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp h2
  exact ⟨z, hz', hF Z h1 x hx z hz⟩

theorem crossing_subset_collar (hρ : ρ₀ ≤ R.r₀) (hF : ∀ Z ∈ F, DiamLE Z ρ₀) {μ : R.Mark} {k : Fin R.N}
    {Z : Finset (Site L)} (hZ : Z ∈ R.squareCrossing F μ k) : Z ⊆ R.collar μ k := fun x hx => by
  obtain ⟨z, hz, h1⟩ := crossing_near hF hZ hx
  exact mem_thicken.mpr ⟨z, hz, by omega⟩

/-- **The cost of one square.** -/
theorem squareCrossing_norm_le (hF : ∀ Z ∈ F, DiamLE Z ρ₀) (μ : R.Mark) (k : Fin R.N) :
    ∑ Z ∈ R.squareCrossing F μ k, ‖H.term Z‖ ≤ 12 * (ρ₀ + 1) * (1 + b) * R.w := by
  have hb := Restoration.strength_nonneg H
  have hw : (1 : ℝ) ≤ R.w := R.scales_real.1
  set S : Finset (Site L) := {p | supDist p (R.ctr μ k) ≤ R.w ∧ R.w < supDist p (R.ctr μ k) + ρ₀} with hS
  -- a crossing term has a site in the square close to the complement
  have h1 : ∀ Z ∈ R.squareCrossing F μ k, ∃ p ∈ S, p ∈ Z := fun Z hZ => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hZ
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp h2
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp h3
    have h4 : supDist z (R.ctr μ k) ≤ R.w := (mem_filter_univ z).mp hz'
    have h5 : ¬ supDist x (R.ctr μ k) ≤ R.w := fun h => hx' ((mem_filter_univ x).mpr h)
    have h6 := SeparatedSigns.supDist_triangle x z (R.ctr μ k)
    have h7 := supDist_le_dist x z
    have h8 := hF Z h1 x hx z hz
    exact ⟨z, (mem_filter_univ z).mpr ⟨h4, by omega⟩, hz⟩
  have h2 : (#S : ℝ) ≤ 12 * (ρ₀ + 1) * R.w := by
    have h3 : (#S : ℝ) ≤ 4 * ρ₀ * (2 * R.w + 1) := by
      exact_mod_cast RingPressure.card_shell_le (R.ctr μ k) R.w ρ₀
    have h4 : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
    nlinarith
  calc ∑ Z ∈ R.squareCrossing F μ k, ‖H.term Z‖
      ≤ ∑ Z ∈ R.squareCrossing F μ k, ∑ p ∈ S with p ∈ Z, ‖H.term Z‖ := by
        refine sum_le_sum fun Z hZ => ?_
        obtain ⟨p, hp, hpZ⟩ := h1 Z hZ
        exact single_le_sum (f := fun _ => ‖H.term Z‖) (fun _ _ => norm_nonneg _)
          (mem_filter.mpr ⟨hp, hpZ⟩)
    _ = ∑ p ∈ S, ∑ Z ∈ R.squareCrossing F μ k with p ∈ Z, ‖H.term Z‖ := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ p ∈ S, b := sum_le_sum fun p _ => (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ _)) fun _ _ _ => norm_nonneg _).trans (H.strength p)
    _ = #S * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 12 * (ρ₀ + 1) * R.w * b := mul_le_mul_of_nonneg_right h2 hb
    _ ≤ _ := by
        have h3 : (0 : ℝ) ≤ 12 * (ρ₀ + 1) * R.w := by positivity
        nlinarith

/-- **The trials at the marks of a ring** satisfy the hypotheses of Section 14.2, if the candidates at one
mark are separated. -/
theorem squareTrials (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) (hF : ∀ Z ∈ F, DiamLE Z ρ₀) {a : ℕ} {v : ℝ}
    (hv : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v) (h1 : trialThreshold ρ₀ a * (1 + b) ≤ Real.log R.s)
    (h2 : Real.log R.s ≤ v) (h3 : trialThreshold ρ₀ a * v ≤ R.s * Real.log R.s)
    (h4 : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a)
    (h5 : (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N)
    (h6 : R.N ≤ Real.exp ((trialCost a + 2) * v)) :
    H.SquareTrials a F (R.squareCrossing F) R.collar R.s v where
  terms _ _ := filter_subset _ _
  collar μ k Z hZ x hx y hy := by
    obtain ⟨z, hz, h7⟩ := crossing_near hF hZ hx
    have h8 := Site.dist_triangle y x z
    rw [Site.dist_comm y x] at h8
    exact mem_thicken.mpr ⟨z, hz, by omega⟩
  disjoint _ _ _ _ h := disjoint_thicken_Sq hg h
  norm_le μ k := (squareCrossing_norm_le hF μ k).trans hv
  threshold := h1
  log_le := h2
  cost_le := h3
  marks := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact h4
  count_ge := h5
  count_le := h6

end RingData

section Part2
open Reg

/-! ### The Hamiltonian after the successes -/

namespace RingData
open RingMarkov
variable {L : ℕ} [NeZero L] {R : RingData L} {q ρ₀ : ℕ} {b : ℝ} {H : Interaction L q ρ₀ b}
  {F : Finset (Finset (Site L))} {σ : R.Choice}

/-- The terms that do not touch the selected openings. -/
def outsideTerms (R : RingData L) (F : Finset (Finset (Site L))) (σ : R.Choice) : Finset (Finset (Site L)) :=
  {Z ∈ F | ∀ p ∈ Z, R.Occ σ p}

/-- The terms inside the selected openings. -/
def openingTerms (R : RingData L) (F : Finset (Finset (Site L))) (σ : R.Choice) : Finset (Finset (Site L)) :=
  {Z ∈ F | ∃ μ, Z ⊆ R.Sq μ (σ μ)}

/-- The failed candidates. -/
abbrev Failed (σ : R.Choice) : Type := {c : R.Mark × Fin R.N // c.2 < σ c.1}

/-- **The terms that remain after the deletions**: those off the openings, and those inside. -/
theorem sum_sub_crossing (hρ : ρ₀ ≤ R.r₀) (hF : ∀ Z ∈ F, Z.Nonempty ∧ DiamLE Z ρ₀) (σ : R.Choice)
    (h : Finset (Site L) → Op (Site L) q) :
    ∑ Z ∈ F, h Z - ∑ μ, ∑ Z ∈ R.squareCrossing F μ (σ μ), h Z =
      ∑ Z ∈ outsideTerms R F σ, h Z + ∑ Z ∈ openingTerms R F σ, h Z := by
  classical
  have hdis : Set.PairwiseDisjoint (univ : Finset R.Mark) fun μ => R.squareCrossing F μ (σ μ) := by
    intro μ _ μ' _ hμ
    refine Finset.disjoint_left.mpr fun Z hZ hZ' => ?_
    obtain ⟨x, hx⟩ := (hF Z (mem_filter.mp hZ).1).1
    have hF' : ∀ Z ∈ F, DiamLE Z ρ₀ := fun Z hZ => (hF Z hZ).2
    exact Finset.disjoint_left.mp (disjoint_thicken_Sq_of_ne hμ (σ μ) (σ μ'))
      (crossing_subset_collar hρ hF' hZ hx) (crossing_subset_collar hρ hF' hZ' hx)
  rw [← sum_biUnion hdis, sub_eq_iff_eq_add]
  have h1 : F = (outsideTerms R F σ ∪ openingTerms R F σ) ∪
      univ.biUnion fun μ => R.squareCrossing F μ (σ μ) := by
    ext Z
    simp only [mem_union, mem_biUnion, mem_univ, true_and, outsideTerms, openingTerms, squareCrossing,
      mem_filter]
    constructor
    · intro hZ
      by_cases h2 : ∀ p ∈ Z, R.Occ σ p
      · exact Or.inl (Or.inl ⟨hZ, h2⟩)
      · obtain ⟨p, hp, h3⟩ : ∃ p ∈ Z, ¬ R.Occ σ p := by
          by_contra h3
          exact h2 fun p hp => by_contra fun h4 => h3 ⟨p, hp, h4⟩
        obtain ⟨μ, hμ⟩ := (not_occ_iff).mp h3
        by_cases h4 : Z ⊆ R.Sq μ (σ μ)
        · exact Or.inl (Or.inr ⟨hZ, μ, h4⟩)
        · exact Or.inr ⟨μ, hZ, Finset.not_disjoint_iff.mpr ⟨p, hp, hμ⟩, h4⟩
    · rintro ((⟨h2, -⟩ | ⟨h2, -⟩) | ⟨_, h2, -⟩) <;> exact h2
  have h2 : Disjoint (outsideTerms R F σ) (openingTerms R F σ) := by
    refine Finset.disjoint_left.mpr fun Z hZ hZ' => ?_
    obtain ⟨h3, h4⟩ := mem_filter.mp hZ
    obtain ⟨-, μ, h5⟩ := mem_filter.mp hZ'
    obtain ⟨p, hp⟩ := (hF Z h3).1
    exact not_occ_iff.mpr ⟨μ, h5 hp⟩ (h4 p hp)
  have h3 : Disjoint (outsideTerms R F σ ∪ openingTerms R F σ)
      (univ.biUnion fun μ => R.squareCrossing F μ (σ μ)) := by
    refine Finset.disjoint_left.mpr fun Z hZ hZ' => ?_
    obtain ⟨μ, -, h4⟩ := mem_biUnion.mp hZ'
    obtain ⟨h5, h6, h7⟩ := mem_filter.mp h4
    obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp h6
    rcases mem_union.mp hZ with h8 | h8
    · exact not_occ_iff.mpr ⟨μ, hp'⟩ ((mem_filter.mp h8).2 p hp)
    · obtain ⟨-, μ', h9⟩ := mem_filter.mp h8
      by_cases h10 : μ' = μ
      · exact h7 (h10 ▸ h9)
      · exact Finset.disjoint_left.mp (disjoint_thicken_Sq_of_ne h10 (σ μ') (σ μ))
          (subset_thicken _ _ (h9 hp)) (subset_thicken _ _ hp')
  conv_lhs => rw [h1]
  rw [sum_union h3, sum_union h2]

/-- The sum over the failed candidates. -/
theorem sum_failed (σ : R.Choice) (T : R.Mark → Fin R.N → Op (Site L) q) (t : ℂ) :
    ∑ c : Failed σ, t • T c.1.1 c.1.2 = t • ∑ μ, ∑ k with k < σ μ, T μ k := by
  rw [← smul_sum]
  congr 1
  have h1 : ∑ μ, ∑ k with k < σ μ, T μ k = ∑ c : R.Mark × Fin R.N with c.2 < σ c.1, T c.1 c.2 := by
    rw [sum_filter (fun c : R.Mark × Fin R.N => c.2 < σ c.1)]
    refine Eq.trans ?_ (Fintype.sum_prod_type fun c : R.Mark × Fin R.N =>
      if c.2 < σ c.1 then T c.1 c.2 else 0).symm
    exact sum_congr rfl fun μ _ => sum_filter (fun k => k < σ μ) fun k => T μ k
  rw [h1]
  exact (sum_subtype _ (fun c => by simp) fun c : R.Mark × Fin R.N => T c.1 c.2).symm

/-- The occupied sites of the disk and of the interior of the ring. -/
def occSites (R : RingData L) (Dsk : Finset (Site L)) (σ : R.Choice) : Finset (Site L) :=
  {p | R.Occ σ p ∧ (p ∈ Dsk ∨ R.rho p ≤ R.r)}

theorem card_occSites_le (Dsk : Finset (Site L)) (σ : R.Choice) :
    #(occSites R Dsk σ) ≤ #Dsk + (2 * R.r + 1) ^ 2 := by
  have h1 : occSites R Dsk σ ⊆ Dsk ∪ ({p | supDist R.c p ≤ R.r} : Finset (Site L)) := fun p hp => by
    rcases ((mem_filter_univ p).mp hp).2 with h2 | h2
    · exact mem_union_left _ h2
    · refine mem_union_right _ ((mem_filter_univ p).mpr ?_)
      rwa [SeparatedSigns.supDist_comm]
  exact (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (SeparatedSigns.card_supDist_le _ _) _))

/-- **The ring terms after the successes `σ`.** The family `F` consists of nonzero terms in the disk `Dsk`.
The candidates are separated, so the failed ones lie deep inside. -/
theorem ringTerms_of_success (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) {Dsk : Finset (Site L)}
    (hF : ∀ Z ∈ F, Z.Nonempty ∧ DiamLE Z ρ₀ ∧ Z ⊆ Dsk) (σ : R.Choice) {T : R.Mark → Fin R.N → Op (Site L) q}
    {t : ℝ} (hT : ∀ μ k, ((t : ℂ) • T μ k).IsHermitian ∧ SupportedOn (R.collar μ k) ((t : ℂ) • T μ k)) :
    RingTerms H R σ (occSites R Dsk σ) (outsideTerms R F σ) (fun c : Failed σ => (t : ℂ) • T c.1.1 c.1.2)
      (fun c => R.collar c.1.1 c.1.2) where
  range_le := hρ
  occ p hp := ((mem_filter_univ p).mp hp).1
  inside Z hZ p hp := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    exact (mem_filter_univ p).mpr ⟨h2 p hp, Or.inl ((hF Z h1).2.2 hp)⟩
  nonempty Z hZ := (hF Z (mem_filter.mp hZ).1).1
  diam Z hZ := (hF Z (mem_filter.mp hZ).1).2.1
  herm c := (hT _ _).1
  supp c := (hT _ _).2
  deep_inside c p hp := by
    have h1 := v_ge_of_failed hg c.2 hp
    exact (mem_filter_univ p).mpr ⟨(RingData.inner_of_deep h1).1, Or.inr (rho_le_of_deep h1)⟩
  deep_nonempty c := ⟨_, ctr_mem_collar _ _⟩
  deep c p hp := v_ge_of_failed hg c.2 hp

variable [NeZero q]

/-- **The terms inside the openings drop out.** -/
theorem success_le_iff (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) {Dsk : Finset (Site L)}
    (hF : ∀ Z ∈ F, Z.Nonempty ∧ DiamLE Z ρ₀ ∧ Z ⊆ Dsk) (σ : R.Choice) {T : R.Mark → Fin R.N → Op (Site L) q}
    {t : ℝ} (hT : ∀ μ k, ((t : ℂ) • T μ k).IsHermitian ∧ SupportedOn (R.collar μ k) ((t : ℂ) • T μ k))
    {Bp Bm : Op (Site L) q} (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) {J : Finset (Site L)}
    (hJ : J ⊆ occSites R Dsk σ) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm) {η : ℝ} :
    Reg.pressure (successHam (∑ Z ∈ F, H.term Z + Bm) (cutTerms H.term (R.squareCrossing F)) T t σ) - η ≤
        Reg.pressure (successHam (∑ Z ∈ F, H.term Z + Bp) (cutTerms H.term (R.squareCrossing F)) T t σ) ↔
      Reg.pressure (∑ Z ∈ outsideTerms R F σ, H.term Z + ∑ c : Failed σ, (t : ℂ) • T c.1.1 c.1.2 + Bm) - η ≤
        Reg.pressure (∑ Z ∈ outsideTerms R F σ, H.term Z + ∑ c : Failed σ, (t : ℂ) • T c.1.1 c.1.2 + Bp) := by
  have h1 := ringTerms_of_success (H := H) hg hρ hF σ hT
  have e1 : ∀ B : Op (Site L) q,
      successHam (∑ Z ∈ F, H.term Z + B) (cutTerms H.term (R.squareCrossing F)) T t σ =
        (∑ Z ∈ outsideTerms R F σ, H.term Z + ∑ c : Failed σ, (t : ℂ) • T c.1.1 c.1.2 + B) +
          ∑ Z ∈ openingTerms R F σ, H.term Z := fun B => by
    have h2 := sum_sub_crossing hρ (fun Z hZ => ⟨(hF Z hZ).1, (hF Z hZ).2.1⟩) σ H.term
    unfold successHam cutTerms
    rw [sum_failed, add_sub_right_comm, h2]
    abel
  rw [e1, e1]
  have herO : (∑ Z ∈ outsideTerms R F σ, H.term Z + ∑ c : Failed σ, (t : ℂ) • T c.1.1 c.1.2).IsHermitian :=
    (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add (EvoAux.isHermitian_sum fun c _ => h1.herm c)
  have sO : SupportedOn (occSites R Dsk σ)
      (∑ Z ∈ outsideTerms R F σ, H.term Z + ∑ c : Failed σ, (t : ℂ) • T c.1.1 c.1.2) :=
    (SupportedOn.sum fun Z hZ => (H.support Z).mono (h1.inside Z hZ)).add
      (SupportedOn.sum fun c _ => (h1.supp c).mono (h1.deep_inside c))
  have sI : SupportedOn (occSites R Dsk σ)ᶜ (∑ Z ∈ openingTerms R F σ, H.term Z) :=
    SupportedOn.sum fun Z hZ => (H.support Z).mono fun p hp => by
      obtain ⟨-, μ, h2⟩ := mem_filter.mp hZ
      rw [mem_compl]
      exact fun h3 => not_occ_iff.mpr ⟨μ, h2 hp⟩ (h1.occ p h3)
  exact pressure_add_le_iff (herO.add hBm) (herO.add hBp) (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z)
    (sO.add (sBm.mono hJ)) (sO.add (sBp.mono hJ)) sI

end RingData

end Part2

section Part3
open Reg

/-! ### The comparison with explicit errors -/

/-- **The numbers in the comparison for a ring**: the numbers `n₁` and `n₂` of steps in the two groups, the
margin `m` and the constants `nC`, `cs` of the reference state, the sizes `Λ` of everything, `Λ₀` of the
near sites and `Λ₁` for the number of sectors, the cap `H₀` of the fields, and the two Markov errors `ε₀`
and `ε₀'`. The disk has at most `nD` sites, and `B₀` bounds the norms of `B⁺` and `B⁻`. -/
structure RingParams {L : ℕ} (R : RingData L) (q ρ₀ : ℕ) (b nD B₀ : ℝ) (n₁ n₂ m : ℕ)
    (nC cs Λ Λ₀ Λ₁ H₀ ε₀ ε₀' : ℝ) : Prop where
  steps₁ : 1 ≤ n₁
  steps₂ : 1 ≤ n₂
  width : 1200 * n₂ * ρ₀ < R.w
  height : 6 * n₁ * ρ₀ < R.hmax
  margin : 2 * m ≤ R.hmax
  sites_le : 9 * (R.r : ℝ) ^ 2 ≤ nC
  cs_nonneg : 0 ≤ cs
  one_le_near : 1 ≤ Λ₀
  near_le : Λ₀ ≤ Λ
  sectors : 4 * (R.K : ℝ) + 1 ≤ Λ₁
  sectors_le : Λ₁ ≤ Λ
  near_dim : R.nearCount * Real.log q ≤ Λ₀
  near_ref : cs * (R.nearCount + 1) ≤ Λ₀
  dim : nD * Real.log q ≤ Λ
  ref : cs * (9 * (R.r : ℝ) ^ 2 + 1) ≤ Λ
  norm : b * nD + 4 * R.K * R.N + B₀ ≤ Λ
  cap_pos : 0 < H₀
  markov : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount nD (1 / (3 * n₂)) (R.w / 200)
    R.hmax ≤ ε₀
  markov' : RingMarkov.markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 nD (min (1 / (3 * n₁)) (1 / (3 * n₂)))
    R.hmax R.hmax ≤ ε₀'

/-- The error of the separation theorem with two scales and a reference state of accuracy `εr`. -/
def ringError (n₁ n₂ : ℕ) (Λ Λ₀ Λ₁ H₀ ε₀ ε₀' εr : ℝ) : ℝ :=
  ε₀ + 8000 * (2 * Λ * √εr + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
    Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) + Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀))

namespace RingData
open RingMarkov
variable {L : ℕ} [NeZero L] {R : RingData L} {q ρ₀ : ℕ} {b : ℝ} {H : Interaction L q ρ₀ b}
  {F : Finset (Finset (Site L))}

/-- The sites of the disk far outside of the ring. -/
def farSites (R : RingData L) (Dsk : Finset (Site L)) (D₀ : ℕ) : Finset (Site L) :=
  {p ∈ Dsk | R.r + D₀ ≤ R.rho p}

/-- The opened Hamiltonian does not change if the zero terms and the scalar term are removed. -/
theorem sum_outer_eq (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L))) (σ : R.Choice) :
    ∑ Z ∈ outsideTerms R (nonzeroTerms H F) σ with R.IsOuter σ Z, H.term Z =
      ∑ Z ∈ F with R.IsOuter σ Z, H.term Z := by
  refine sum_subset (fun Z hZ => ?_) fun Z hZ hZ' => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨(mem_nonzeroTerms.mp (mem_filter.mp h1).1).1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    by_contra h3
    obtain ⟨p, hp, -⟩ := h2.2
    exact hZ' (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_nonzeroTerms.mpr ⟨h1, ⟨p, hp⟩, h3⟩, h2.1⟩, h2⟩)

variable [NeZero q]

/-- **Propositions 12 and 13 for one ring, with explicit errors.** Two Hamiltonians on the disk `Dsk` have
the same ordinary terms `F`, and `B⁺`, `B⁻` act far outside of the ring. If their pressures are ordered up
to `η₀` for every choice of the openings, after the interior has been removed and with arbitrary separate
fields of norm at most `H₀` on the arcs, then they are ordered up to `η₀ + ringError + s^{-a}`. -/
theorem pressure_le_explicit (hg : R.Separated) (hρ : ρ₀ ≤ R.r₀) {Dsk : Finset (Site L)}
    (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) {a : ℕ} {v : ℝ} (hv : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v)
    (h1 : trialThreshold ρ₀ a * (1 + b) ≤ Real.log R.s) (h2 : Real.log R.s ≤ v)
    (h3 : trialThreshold ρ₀ a * v ≤ R.s * Real.log R.s) (h4 : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a)
    (h5 : (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N)
    (h6 : R.N ≤ Real.exp ((trialCost a + 2) * v)) {nD B₀ : ℝ} (hnD : #Dsk + (2 * (R.r : ℝ) + 1) ^ 2 ≤ nD)
    {n₁ n₂ m : ℕ} {nC cs Λ Λ₀ Λ₁ H₀ ε₀ ε₀' εr : ℝ}
    (hp : RingParams R q ρ₀ b nD B₀ n₁ n₂ m nC cs Λ Λ₀ Λ₁ H₀ ε₀ ε₀') (href : HasReference H m nC εr cs)
    {D₀ : ℕ} (hD₀ : R.g ≤ D₀) {Bp Bm : Op (Site L) q} (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian)
    (sBp : SupportedOn (farSites R Dsk D₀) Bp) (sBm : SupportedOn (farSites R Dsk D₀) Bm) (nBp : ‖Bp‖ ≤ B₀)
    (nBm : ‖Bm‖ ≤ B₀) {η₀ : ℝ}
    (hop : ∀ (σ : R.Choice) (P : R.Arc → Op (Site L) q),
      (∀ α, (P α).IsHermitian ∧ SupportedOn (R.fld σ α) (P α) ∧ ‖P α‖ ≤ H₀) →
      Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ α, P α + Bm) - η₀ ≤
        Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ α, P α + Bp)) :
    Reg.pressure (∑ Z ∈ F, H.term Z + Bm) - η₀ - (ringError n₁ n₂ Λ Λ₀ Λ₁ H₀ ε₀ ε₀' εr + 1 / (R.s : ℝ) ^ a) ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + Bp) := by
  classical
  have hb := Restoration.strength_nonneg H
  have hlogq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hsc := R.scales
  set F₁ := nonzeroTerms H F with hF₁
  have hF' : ∀ Z ∈ F₁, Z.Nonempty ∧ DiamLE Z ρ₀ ∧ Z ⊆ Dsk := fun Z hZ => by
    obtain ⟨h7, h8, h9⟩ := mem_nonzeroTerms.mp hZ
    exact ⟨h8, H.range Z h9, hF Z h7 h9⟩
  -- the scalar term
  set c₀ : Op (Site L) q := ∑ Z ∈ F with ¬ (Z.Nonempty ∧ H.term Z ≠ 0), H.term Z with hc₀
  have hsum : ∑ Z ∈ F, H.term Z = ∑ Z ∈ F₁, H.term Z + c₀ := by
    rw [hc₀, ← sum_filter_add_sum_filter_not F (fun Z => Z.Nonempty ∧ H.term Z ≠ 0)]
    congr 1
  have hc₁ : c₀.IsHermitian := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  have hc₂ : SupportedOn (univ : Finset (Site L))ᶜ c₀ := SupportedOn.sum fun Z hZ => by
    have h7 := (mem_filter.mp hZ).2
    by_cases h8 : H.term Z = 0
    · rw [h8]; exact supportedOn_zero _
    · have h9 : ¬ Z.Nonempty := fun h => h7 ⟨h, h8⟩
      refine (H.support Z).mono ?_
      rw [Finset.not_nonempty_iff_eq_empty.mp h9]
      exact empty_subset _
  have herF : (∑ Z ∈ F₁, H.term Z).IsHermitian := EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  -- the trials
  have htr : H.SquareTrials a F₁ (R.squareCrossing F₁) R.collar R.s v :=
    squareTrials hg hρ (fun Z hZ => (hF' Z hZ).2.1) hv h1 h2 h3 h4 h5 h6
  have hfar : ∀ μ k, ∀ p ∈ farSites R Dsk D₀, p ∈ (R.collar μ k)ᶜ := fun μ k p hp => by
    rw [mem_compl]
    intro h7
    obtain ⟨z, hz, h8⟩ := mem_thicken.mp h7
    have h9 : supDist z (R.ctr μ k) ≤ R.w := (mem_filter_univ z).mp hz
    have h10 := (mem_filter.mp hp).2
    have h11 := R.rho_le_add p z
    have h12 := R.rho_le_add z (R.ctr μ k)
    have h13 := rho_ctr μ k
    have h14 := supDist_le_dist p z
    omega
  suffices key : Reg.pressure (∑ Z ∈ F₁, H.term Z + Bm) - (η₀ + ringError n₁ n₂ Λ Λ₀ Λ₁ H₀ ε₀ ε₀' εr) -
      1 / (R.s : ℝ) ^ a ≤ Reg.pressure (∑ Z ∈ F₁, H.term Z + Bp) by
    have e1 : ∀ B : Op (Site L) q, ∑ Z ∈ F, H.term Z + B = ∑ Z ∈ F₁, H.term Z + B + c₀ := fun B => by
      rw [hsum]; abel
    rw [e1, e1, sub_sub]
    refine (pressure_add_le_iff (herF.add hBm) (herF.add hBp) hc₁ (SupportedOn.univ _) (SupportedOn.univ _)
      hc₂).mpr ?_
    linarith
  refine htr.pressure_ge hBp hBm (fun μ k => sBp.mono (hfar μ k)) (fun μ k => sBm.mono (hfar μ k)) fun σ => ?_
  have hT : ∀ μ k, (((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
        cutTests H.term id F₁ (R.squareCrossing F₁) R.collar μ k).IsHermitian ∧
      SupportedOn (R.collar μ k) (((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
        cutTests H.term id F₁ (R.squareCrossing F₁) R.collar μ k) := fun μ k =>
    ⟨(htr.failure μ k).1.isHermitian, (htr.failure μ k).2.1⟩
  have hJ : ∀ p ∈ farSites R Dsk D₀, R.r + 1000 * R.hmax ≤ R.rho p := fun p hp => by
    have := (mem_filter.mp hp).2
    omega
  have hJD : farSites R Dsk D₀ ⊆ occSites R Dsk σ := fun p hp =>
    (mem_filter_univ p).mpr ⟨(arc_of_far (hJ p hp)).1, Or.inl (mem_filter.mp hp).1⟩
  refine (success_le_iff hg hρ hF' σ hT hBp hBm hJD sBp sBm).mpr ?_
  have hD : (#(occSites R Dsk σ) : ℝ) ≤ nD := by
    refine le_trans ?_ hnD
    exact_mod_cast card_occSites_le Dsk σ
  have hD' : (0 : ℝ) ≤ #(occSites R Dsk σ) := Nat.cast_nonneg _
  have hfail : ∑ c : Failed σ, ‖((Real.exp (-trialCost a * v) : ℝ) : ℂ) •
      cutTests H.term id F₁ (R.squareCrossing F₁) R.collar c.1.1 c.1.2‖ ≤ 4 * R.K * R.N := by
    refine (sum_le_card_nsmul _ _ 1 fun c _ => (htr.failure c.1.1 c.1.2).2.2).trans ?_
    rw [nsmul_eq_mul, mul_one, card_univ]
    have h7 : Fintype.card (Failed σ) ≤ Fintype.card (R.Mark × Fin R.N) := Fintype.card_subtype_le _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h7
    exact_mod_cast h7
  have key := (ringTerms_of_success (H := H) hg hρ hF' σ hT).pressure_le hBp hBm hJD hJ sBp sBm hp.steps₁
    hp.steps₂ hp.width hp.height hp.margin href hp.sites_le hp.cs_nonneg hp.one_le_near hp.near_le hp.sectors
    hp.sectors_le hp.near_dim hp.near_ref ((mul_le_mul_of_nonneg_right hD hlogq).trans hp.dim) hp.ref
    (le_trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hD hb) hfail) _) hp.norm) nBp nBm
    hp.cap_pos (η₀ := η₀) (fun P hP => by rw [sum_outer_eq]; exact hop σ P hP)
    ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) hD' le_rfl hD le_rfl le_rfl).trans hp.markov)
    ((markovError_mono q _ ρ₀ hb le_rfl hD' le_rfl hD le_rfl le_rfl).trans hp.markov')
  unfold ringError
  linarith

end RingData

end Part3

/-! ### The size of the error -/

namespace RingPressure

/-- One condition on `x = log s` gives all others: `x` is large, and `x⁴` is small compared with `s^{1/8}`. -/
theorem exists_large (Γ : ℝ) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → Γ ≤ x ∧ Γ * x ^ 4 ≤ Real.exp (x / 8) := by
  refine ⟨1 + |Γ| * (8 ^ 5 * 120), by have := abs_nonneg Γ; nlinarith, fun x hx => ?_⟩
  have h0 := abs_nonneg Γ
  have h1 := le_abs_self Γ
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by nlinarith, ?_⟩
  have h2 := Real.pow_div_factorial_le_exp (x / 8) (by positivity) 5
  refine le_trans ?_ h2
  have h3 : (x / 8) ^ 5 / (Nat.factorial 5 : ℝ) = x * x ^ 4 / (8 ^ 5 * 120) := by
    norm_num [Nat.factorial]
    ring
  rw [h3, le_div_iff₀ (by positivity)]
  have h4 : Γ * (8 ^ 5 * 120) ≤ x := by nlinarith
  calc Γ * x ^ 4 * (8 ^ 5 * 120) = Γ * (8 ^ 5 * 120) * x ^ 4 := by ring
    _ ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)

theorem exp_half_le_two_pow (n : ℕ) : Real.exp (n / 2) ≤ 2 ^ n := by
  have h1 : Real.exp (1 / 2) ≤ 2 := by
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc Real.exp (n / 2) = Real.exp (1 / 2) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ 2 ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- **The error of the comparison** for `Λ₀ = Λ₁ = s^A`, `Λ = r^A` and `H₀ = r^{12 A}`, where `s = e^x`,
`r = e^l` and `A = a + 9`. -/
theorem ringError_le {a n₁ n₂ : ℕ} {x l εr : ℝ} (hx : 2 ≤ x) (hxl : x ≤ l)
    (hlog : 1 + (a + 9) * l ≤ Real.exp x) (hn₁ : 6 * (a + 9) * l ≤ n₁) (hn₂ : 6 * (a + 9) * x ≤ n₂)
    (hr : εr ≤ Real.exp (-(4 * (a + 9) * l))) :
    ringError n₁ n₂ (Real.exp l ^ (a + 9)) (Real.exp x ^ (a + 9)) (Real.exp x ^ (a + 9))
      (Real.exp l ^ (12 * (a + 9))) (Real.exp (-(112000 * (6 * (a + 9) + 1) * x)))
      (Real.exp (-(112000 * (6 * (a + 9) + 1) * l))) εr ≤ 1 / Real.exp x ^ a := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a + 9 := ⟨_, rfl⟩
  have hA9 : 9 ≤ A := by linarith
  have e1 : ∀ z : ℝ, Real.exp z ^ (a + 9) = Real.exp (A * z) := fun z => by
    rw [← Real.exp_nat_mul, hA]; push_cast; rfl
  have e2 : √(Real.exp l ^ (12 * (a + 9))) = Real.exp (6 * A * l) := by
    rw [← Real.exp_nat_mul, ← Real.exp_half, hA]
    congr 1
    push_cast
    ring
  have e3 : ∀ z : ℝ, Real.exp (-(112000 * (6 * (a + 9) + 1) * z)) ^ (1 / 112000 : ℝ) =
      Real.exp (-((6 * A + 1) * z)) := fun z => by
    rw [← Real.exp_mul, hA]
    congr 1
    ring
  have hl0 : 0 ≤ l := by linarith
  have hAx : 0 ≤ A * x := by positivity
  have hAxl : A * x ≤ A * l := mul_le_mul_of_nonneg_left hxl (by linarith)
  rw [← hA] at hlog hn₁ hn₂ hr
  unfold ringError
  rw [e1, e1, e2, e3, e3, Real.log_exp]
  -- the five kinds of errors
  have t1 : 2 * Real.exp (A * l) * √εr ≤ 2 * Real.exp (-(A * x)) := by
    have h1 : √εr ≤ Real.exp (-(2 * A * l)) := by
      refine (Real.sqrt_le_sqrt hr).trans_eq ?_
      rw [← Real.exp_half]
      congr 1
      ring
    calc 2 * Real.exp (A * l) * √εr ≤ 2 * Real.exp (A * l) * Real.exp (-(2 * A * l)) := by gcongr
      _ = 2 * Real.exp (-(A * l)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by gcongr
  have p1 : Real.exp (3 * (A * l)) ≤ 2 ^ n₁ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le_two_pow n₁)
  have p2 : Real.exp (3 * (A * x)) ≤ 2 ^ n₂ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le_two_pow n₂)
  have t2 : Real.exp (A * x) * ((Real.exp (A * l) / 2 ^ n₁ + Real.exp (A * x)) / 2 ^ n₂) ≤
      2 * Real.exp (-(A * x)) := by
    have h1 : Real.exp (A * l) / 2 ^ n₁ ≤ Real.exp (A * x) := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp (A * l) ≤ 1 * Real.exp (3 * (A * l)) := by
            rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (A * x) * 2 ^ n₁ := by
            gcongr
            exact Real.one_le_exp hAx
    calc Real.exp (A * x) * ((Real.exp (A * l) / 2 ^ n₁ + Real.exp (A * x)) / 2 ^ n₂)
        ≤ Real.exp (A * x) * ((Real.exp (A * x) + Real.exp (A * x)) / Real.exp (3 * (A * x))) := by gcongr
      _ = 2 * Real.exp (-(A * x)) := by
          rw [← two_mul, mul_div_assoc, ← Real.exp_sub, mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have t3 : Real.exp (A * x) * Real.exp (A * x) ^ 4 * (1 + A * l) * Real.exp (-((6 * A + 1) * x)) ≤
      Real.exp (-(A * x)) := by
    calc Real.exp (A * x) * Real.exp (A * x) ^ 4 * (1 + A * l) * Real.exp (-((6 * A + 1) * x))
        ≤ Real.exp (A * x) * Real.exp (A * x) ^ 4 * Real.exp x * Real.exp (-((6 * A + 1) * x)) := by gcongr
      _ = Real.exp (-(A * x)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have t4 : Real.exp (A * l) ^ 5 * (Real.exp (-((6 * A + 1) * l)) + 1 / Real.exp (6 * A * l)) ≤
      2 * Real.exp (-(A * x)) := by
    have h1 : Real.exp (-((6 * A + 1) * l)) ≤ Real.exp (-(6 * A * l)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [one_div, ← Real.exp_neg]
    calc Real.exp (A * l) ^ 5 * (Real.exp (-((6 * A + 1) * l)) + Real.exp (-(6 * A * l)))
        ≤ Real.exp (A * l) ^ 5 * (Real.exp (-(6 * A * l)) + Real.exp (-(6 * A * l))) := by gcongr
      _ = 2 * Real.exp (-(A * l)) := by
          rw [← two_mul, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast
          ring
      _ ≤ _ := by gcongr
  have t5 : Real.exp (-(112000 * (6 * (a + 9) + 1) * x)) ≤ Real.exp (-(A * x)) := by
    rw [← hA]
    exact Real.exp_le_exp.mpr (by nlinarith)
  -- the sum
  have hbig : 56001 ≤ Real.exp (9 * x) := by
    have h1 := Real.pow_div_factorial_le_exp (9 * x) (by linarith) 8
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    calc (56001 : ℝ) * (Nat.factorial 8 : ℝ) ≤ 18 ^ 8 := by norm_num [Nat.factorial]
      _ ≤ (9 * x) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
  have hfin : 56001 * Real.exp (-(A * x)) ≤ 1 / Real.exp x ^ a := by
    have h1 : 1 / Real.exp x ^ a = Real.exp (9 * x) * Real.exp (-(A * x)) := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_add, hA]
      congr 1
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
  refine le_trans ?_ hfin
  linarith

end RingPressure

section Part5
open Reg GibbsMarkov RingMarkov

/-! ### The choice of the parameters -/

namespace RingPressure

/-- **The basic inequalities between the lengths.** Here `x = log s`, `y = 1 + b`, `l = log r` and
`t = s^{1/8}`, and `Γ` is a large constant. -/
structure Lengths {L : ℕ} (R : RingData L) (Γ b x l t : ℝ) : Prop where
  b_nonneg : 0 ≤ b
  s_eq : (R.s : ℝ) = Real.exp x
  r_eq : (R.r : ℝ) = Real.exp l
  s_eq_t : (R.s : ℝ) = t ^ 8
  one_le_Γ : 1000 ≤ Γ
  le_x : Γ ≤ x
  le_t : Γ * x ^ 4 ≤ t
  y_le : 1 + b ≤ x
  x_le_l : x ≤ l
  l_le : l ≤ t

namespace Lengths
variable {L : ℕ} {R : RingData L} {Γ b x l t : ℝ}

theorem of_log (R : RingData L) {Γ b : ℝ} (hb : 0 ≤ b) (hΓ : 1000 ≤ Γ) (h1 : Γ ≤ Real.log R.s)
    (h2 : Γ * Real.log R.s ^ 4 ≤ Real.exp (Real.log R.s / 8)) (h3 : 1 + b ≤ Real.log R.s)
    (h4 : Real.log R.r ≤ (R.s : ℝ) ^ (1 / 8 : ℝ)) :
    Lengths R Γ b (Real.log R.s) (Real.log R.r) (Real.exp (Real.log R.s / 8)) := by
  have h5 := R.scales
  have hs : (0 : ℝ) < R.s := by
    rcases Nat.eq_zero_or_pos R.s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at h1; linarith
    · exact_mod_cast h
  have hsr : (R.s : ℝ) ≤ R.r := by exact_mod_cast (by omega : R.s ≤ R.r)
  refine ⟨hb, (Real.exp_log hs).symm, (Real.exp_log (hs.trans_le hsr)).symm, ?_, hΓ, h1, h2, h3,
    Real.log_le_log hs hsr, h4.trans_eq ?_⟩
  · rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log hs]
  · rw [Real.rpow_def_of_pos hs]
    congr 1
    ring

variable (h : Lengths R Γ b x l t)
include h

theorem x_ge : 1000 ≤ x := h.one_le_Γ.trans h.le_x

theorem Γ_le_t : Γ ≤ t := by
  have h1 := h.x_ge
  have h2 := h.one_le_Γ
  have h3 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
  exact (le_mul_of_one_le_right (by linarith) h3).trans h.le_t

theorem t_ge : 1000 ≤ t := h.one_le_Γ.trans h.Γ_le_t

/-- `Γ x² ≤ t`. -/
theorem sq_le : Γ * x ^ 2 ≤ t := by
  have h1 := h.x_ge
  have h2 := h.one_le_Γ
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h.le_t
  exact pow_le_pow_right₀ (by linarith) (by norm_num)

theorem x_le_t : x ≤ t := h.x_le_l.trans h.l_le

/-- `t³ ≤ s`. -/
theorem cube_le : t ^ 3 ≤ R.s := by
  rw [h.s_eq_t]
  exact pow_le_pow_right₀ (by linarith [h.t_ge]) (by norm_num)

theorem sq_t_le : t * t ≤ R.s := by
  refine le_trans ?_ h.cube_le
  have := h.t_ge
  nlinarith

theorem t_le_s : t ≤ R.s := by
  refine le_trans ?_ h.sq_t_le
  have := h.t_ge
  nlinarith

theorem s_le_r : (R.s : ℝ) ≤ R.r := by
  have := R.scales
  exact_mod_cast (by omega : R.s ≤ R.r)

theorem s_ge : 1000 ≤ (R.s : ℝ) := h.t_ge.trans h.t_le_s

end Lengths

section Parameters
variable {L : ℕ} {R : RingData L} {Γ b x l t : ℝ} {q ρ₀ a : ℕ}

/-- The number of steps in one group, `⌈6 (a + 9) z⌉`. -/
def steps (a : ℕ) (z : ℝ) : ℕ := ⌈6 * ((a : ℝ) + 9) * z⌉₊

theorem le_steps (a : ℕ) (z : ℝ) : 6 * ((a : ℝ) + 9) * z ≤ steps a z := Nat.le_ceil _

theorem steps_le (a : ℕ) {z : ℝ} (hz : 1 ≤ z) : (steps a z : ℝ) ≤ 7 * ((a : ℝ) + 9) * z := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h1 := (Nat.ceil_lt_add_one (a := 6 * ((a : ℝ) + 9) * z) (by positivity)).le
  have h2 : 1 ≤ ((a : ℝ) + 9) * z := by nlinarith
  unfold steps
  linarith

theorem one_le_steps (a : ℕ) {z : ℝ} (hz : 1 ≤ z) : 1 ≤ steps a z := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  exact Nat.one_le_ceil_iff.mpr (by positivity)

/-- The exponent `112000 (6 (a + 9) + 1)` of the Markov errors. -/
def markovExp (a : ℕ) : ℝ := 112000 * (6 * ((a : ℝ) + 9) + 1)

theorem markovExp_nonneg (a : ℕ) : 0 ≤ markovExp a := by unfold markovExp; positivity

/-- The number of near sites is at most `644809 s^{a+4}`. -/
theorem nearCount_le (hK : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a) (hh : (R.hmax : ℝ) ≤ (R.s : ℝ) ^ 2) :
    (R.nearCount : ℝ) ≤ 644809 * (R.s : ℝ) ^ (a + 4) := by
  have h1 : (1 : ℝ) ≤ R.hmax := R.scales_real.1.trans R.scales_real.2.1
  have h2 : (802 * (R.hmax : ℝ) + 1) ^ 2 ≤ (803 * (R.s : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc (R.nearCount : ℝ) = 4 * R.K * (802 * R.hmax + 1) ^ 2 := by
        unfold RingData.nearCount; push_cast; ring
    _ ≤ (R.s : ℝ) ^ a * (803 * (R.s : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- The prefactor of the Markov errors is at most `s³`. -/
theorem prefactor_le (h : Lengths R Γ b x l t) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ) :
    beltConst q ((2 * ρ₀ + 1) ^ 2) * (1 + b) ^ 2 ≤ Real.exp (3 * x) := by
  have h1 := h.x_ge
  have h2 := Real.add_one_le_exp x
  have h3 := h.b_nonneg
  have h4 : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Real.exp x := by linarith [h.le_x]
  have h5 : (1 + b) ^ 2 ≤ Real.exp x ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [h.y_le]) 2
  calc beltConst q ((2 * ρ₀ + 1) ^ 2) * (1 + b) ^ 2 ≤ Real.exp x * Real.exp x ^ 2 := by gcongr
    _ = Real.exp (3 * x) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

variable [NeZero q]

/-- **The Markov error at the ends**, for the level gap `1 / (3 n₂)`. -/
theorem markov_near (h : Lengths R Γ b x l t) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hr : 42 * ((a : ℝ) + 9) * (markovExp a + 10) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ)
    (hs : (R.s : ℝ) ≤ R.hmax) (hn : (R.nearCount : ℝ) ≤ (R.s : ℝ) ^ (a + 9))
    (hw : 8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) * ((1 + b) * x ^ 2) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w) :
    markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount ((R.r : ℝ) ^ 5) (1 / (3 * steps a x)) (R.w / 200)
      R.hmax ≤ Real.exp (-(markovExp a * x)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hB := markovExp_nonneg a
  have hx := h.x_ge
  have ht := h.t_ge
  have hy : 0 < 1 + b := by linarith [h.b_nonneg]
  have hn1 : (1 : ℝ) ≤ steps a x := by exact_mod_cast one_le_steps a (by linarith)
  have hn2 := steps_le a (by linarith : 1 ≤ x)
  set n : ℝ := (steps a x : ℝ) with hndef
  set β := beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ with hβ
  have hβ0 : 0 < β := beltRate_pos q _ ρ₀
  set B := markovExp a with hBdef
  -- the two exponents
  have e1 : (B + (a + 9) + 5) * x ≤ rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (R.w / 200)) := by
    have h1 : rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (R.w / 200)) =
        β * R.w / (1200 * (1 + b) * n) := by
      unfold rate
      field_simp
      ring
    rw [h1, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hw
    calc (B + (a + 9) + 5) * x * (1200 * (1 + b) * n)
        ≤ (B + (a + 9) + 5) * x * (1200 * (1 + b) * (7 * ((a : ℝ) + 9) * x)) := by gcongr
      _ = _ := by ring
  have e2 : (B + 10) * t ≤ rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * R.hmax) := by
    have h1 : rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * R.hmax) = β * R.hmax / (6 * (1 + b) * n) := by
      unfold rate
      field_simp
      ring
    rw [h1, le_div_iff₀ (by positivity)]
    calc (B + 10) * t * (6 * (1 + b) * n) ≤ (B + 10) * t * (6 * x * (7 * ((a : ℝ) + 9) * x)) := by
          have := h.y_le
          gcongr
      _ = 42 * ((a : ℝ) + 9) * (B + 10) * (x ^ 2 * t) := by ring
      _ ≤ β * Γ * (x ^ 2 * t) := by gcongr
      _ = β * (Γ * x ^ 2 * t) := by ring
      _ ≤ β * (t * t) := by
          have := h.sq_le
          gcongr
      _ ≤ β * R.hmax := by
          have := h.sq_t_le.trans hs
          gcongr
  have f1 : (R.nearCount : ℝ) * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (R.w / 200)))) ≤
      Real.exp (-((B + 5) * x)) := by
    calc (R.nearCount : ℝ) * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * (R.w / 200))))
        ≤ (R.s : ℝ) ^ (a + 9) * Real.exp (-((B + (a + 9) + 5) * x)) := by gcongr
      _ = _ := by
          rw [h.s_eq, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have f2 : (R.r : ℝ) ^ 5 * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * R.hmax))) ≤
      Real.exp (-((B + 5) * x)) := by
    calc (R.r : ℝ) ^ 5 * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (3 * n) * R.hmax)))
        ≤ (R.r : ℝ) ^ 5 * Real.exp (-((B + 10) * t)) := by gcongr
      _ = Real.exp (5 * l - (B + 10) * t) := by
          rw [h.r_eq, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := h.l_le
          have h2 : (B + 5) * x ≤ (B + 5) * t := mul_le_mul_of_nonneg_left h.x_le_t (by linarith)
          nlinarith
  unfold markovError
  calc beltConst q ((2 * ρ₀ + 1) ^ 2) * (1 + b) ^ 2 * _
      ≤ Real.exp (3 * x) * (Real.exp (-((B + 5) * x)) + Real.exp (-((B + 5) * x))) := by
        refine mul_le_mul (prefactor_le h hc) (add_le_add f1 f2) ?_ (Real.exp_pos _).le
        positivity
    _ = 2 * Real.exp (-((B + 2) * x)) := by
        rw [← two_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (2 * x) * Real.exp (-((B + 2) * x)) := by
        have := Real.add_one_le_exp (2 * x)
        gcongr
        linarith
    _ = Real.exp (-(B * x)) := by rw [← Real.exp_add]; congr 1; ring

/-- **The Markov error away from the ends**, for the smaller of the two level gaps. -/
theorem markov_far (h : Lengths R Γ b x l t) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hr : 42 * ((a : ℝ) + 9) * (markovExp a + 10) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ)
    (hs : (R.s : ℝ) ≤ R.hmax) :
    markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 ((R.r : ℝ) ^ 5) (min (1 / (3 * steps a l)) (1 / (3 * steps a x)))
      R.hmax R.hmax ≤ Real.exp (-(markovExp a * l)) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hB := markovExp_nonneg a
  have hx := h.x_ge
  have ht := h.t_ge
  have hl : 1000 ≤ l := hx.trans h.x_le_l
  have hy : 0 < 1 + b := by linarith [h.b_nonneg]
  have hn1 : (1 : ℝ) ≤ steps a x := by exact_mod_cast one_le_steps a (by linarith)
  have hn2 := steps_le a (by linarith : 1 ≤ x)
  have hn3 : (1 : ℝ) ≤ steps a l := by exact_mod_cast one_le_steps a (by linarith)
  have hn4 := steps_le a (by linarith : 1 ≤ l)
  set β := beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ with hβ
  have hβ0 : 0 < β := beltRate_pos q _ ρ₀
  set B := markovExp a with hBdef
  have hd : 1 / (21 * ((a : ℝ) + 9) * t) ≤ min (1 / (3 * (steps a l : ℝ))) (1 / (3 * steps a x)) := by
    have h1 : 7 * ((a : ℝ) + 9) * l ≤ 7 * ((a : ℝ) + 9) * t :=
      mul_le_mul_of_nonneg_left h.l_le (by positivity)
    have h2 : 7 * ((a : ℝ) + 9) * x ≤ 7 * ((a : ℝ) + 9) * t :=
      mul_le_mul_of_nonneg_left h.x_le_t (by positivity)
    refine le_min ?_ ?_ <;> refine one_div_le_one_div_of_le (by positivity) ?_ <;> linarith
  set d := min (1 / (3 * (steps a l : ℝ))) (1 / (3 * steps a x)) with hddef
  have hrate := rate_pos q ((2 * ρ₀ + 1) ^ 2) ρ₀ h.b_nonneg
  have hh0 : (0 : ℝ) ≤ R.hmax := Nat.cast_nonneg _
  have e2 : (B + 10) * t ≤ rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (d * R.hmax) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hh0) hrate.le)
    have h1 : rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (1 / (21 * ((a : ℝ) + 9) * t) * R.hmax) =
        β * R.hmax / (42 * ((a : ℝ) + 9) * (1 + b) * t) := by
      unfold rate
      field_simp
      ring
    rw [h1, le_div_iff₀ (by positivity)]
    calc (B + 10) * t * (42 * ((a : ℝ) + 9) * (1 + b) * t)
        ≤ (B + 10) * t * (42 * ((a : ℝ) + 9) * x * t) := by
          have := h.y_le
          gcongr
      _ = 42 * ((a : ℝ) + 9) * (B + 10) * (x * t ^ 2) := by ring
      _ ≤ β * Γ * (x * t ^ 2) := by gcongr
      _ ≤ β * Γ * (x ^ 2 * t ^ 2) := by
          have h2 := h.one_le_Γ
          have h3 : x ≤ x ^ 2 := by nlinarith
          gcongr
      _ = β * (Γ * x ^ 2 * t ^ 2) := by ring
      _ ≤ β * (t * t ^ 2) := by
          have := h.sq_le
          gcongr
      _ = β * t ^ 3 := by ring
      _ ≤ β * R.hmax := by
          have := h.cube_le.trans hs
          gcongr
  have f2 : (R.r : ℝ) ^ 5 * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (d * R.hmax))) ≤
      Real.exp (-((B + 5) * l)) := by
    calc (R.r : ℝ) ^ 5 * Real.exp (-(rate q ((2 * ρ₀ + 1) ^ 2) ρ₀ b * (d * R.hmax)))
        ≤ (R.r : ℝ) ^ 5 * Real.exp (-((B + 10) * t)) := by gcongr
      _ = Real.exp (5 * l - (B + 10) * t) := by
          rw [h.r_eq, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have h2 : (B + 10) * l ≤ (B + 10) * t := mul_le_mul_of_nonneg_left h.l_le (by linarith)
          nlinarith
  unfold markovError
  rw [zero_mul, zero_add]
  calc beltConst q ((2 * ρ₀ + 1) ^ 2) * (1 + b) ^ 2 * _
      ≤ Real.exp (3 * x) * Real.exp (-((B + 5) * l)) := by
        refine mul_le_mul (prefactor_le h hc) f2 ?_ (Real.exp_pos _).le
        positivity
    _ ≤ Real.exp (3 * l) * Real.exp (-((B + 5) * l)) := by
        have := h.x_le_l
        gcongr
    _ = Real.exp (-((B + 2) * l)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(B * l)) := Real.exp_le_exp.mpr (by nlinarith)

end Parameters

end RingPressure

end Part5

section Part6
open Reg GibbsMarkov RingMarkov

namespace RingPressure

/-! ### All conditions on the parameters -/

section Parameters
variable {L : ℕ} {R : RingData L} {Γ b x l t : ℝ} {q ρ₀ a : ℕ}

/-- The sizes of the near sites and of the sectors are at most `s^{a+9}`. -/
theorem sizes_near (h : Lengths R Γ b x l t) {CΛ : ℝ} (hCΛ : CΛ ≤ Γ) (hq : (q : ℝ) ≤ Γ)
    (h64 : 1289618 ≤ Γ) (hh : (R.hmax : ℝ) ≤ (R.s : ℝ) ^ 2) (hK : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a) :
    (R.nearCount : ℝ) ≤ (R.s : ℝ) ^ (a + 9) ∧ R.nearCount * Real.log q ≤ (R.s : ℝ) ^ (a + 9) ∧
      CΛ * (1 + b) * (R.s : ℝ) ^ 2 * (R.nearCount + 1) ≤ (R.s : ℝ) ^ (a + 9) ∧
      4 * (R.K : ℝ) + 1 ≤ (R.s : ℝ) ^ (a + 9) := by
  have hn := nearCount_le hK hh
  have hs := h.s_ge
  have hΓs : Γ ≤ R.s := h.Γ_le_t.trans h.t_le_s
  have hxs : x ≤ R.s := h.x_le_t.trans h.t_le_s
  have hb := h.b_nonneg
  have hs1 : (1 : ℝ) ≤ R.s := by linarith
  have hlogq : Real.log q ≤ R.s := by
    have h1 := Real.log_le_sub_one_of_pos (x := (q : ℝ) + 1) (by positivity)
    have h2 : Real.log q ≤ Real.log (q + 1) := by
      rcases Nat.eq_zero_or_pos q with h3 | h3
      · rw [h3]; simp
      · exact Real.log_le_log (by exact_mod_cast h3) (by linarith)
    linarith
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hp : 1 ≤ (R.s : ℝ) ^ (a + 4) := one_le_pow₀ hs1
  have h644 : 644809 * (R.s : ℝ) ^ (a + 4) ≤ (R.s : ℝ) ^ (a + 5) := by
    calc 644809 * (R.s : ℝ) ^ (a + 4) ≤ R.s * (R.s : ℝ) ^ (a + 4) := by gcongr; linarith
      _ = _ := by ring
  have hn1 : (R.nearCount : ℝ) ≤ (R.s : ℝ) ^ (a + 5) := hn.trans h644
  refine ⟨hn1.trans (pow_le_pow_right₀ hs1 (by omega)), ?_, ?_, ?_⟩
  · calc R.nearCount * Real.log q ≤ (R.s : ℝ) ^ (a + 5) * R.s := by gcongr
      _ = (R.s : ℝ) ^ (a + 6) := by ring
      _ ≤ _ := pow_le_pow_right₀ hs1 (by omega)
  · have h1 : (R.nearCount : ℝ) + 1 ≤ (R.s : ℝ) ^ (a + 5) := by
      calc (R.nearCount : ℝ) + 1 ≤ 644809 * (R.s : ℝ) ^ (a + 4) + 644809 * (R.s : ℝ) ^ (a + 4) := by linarith
        _ = 1289618 * (R.s : ℝ) ^ (a + 4) := by ring
        _ ≤ R.s * (R.s : ℝ) ^ (a + 4) := by gcongr; linarith
        _ = _ := by ring
    calc CΛ * (1 + b) * (R.s : ℝ) ^ 2 * (R.nearCount + 1)
        ≤ R.s * R.s * (R.s : ℝ) ^ 2 * (R.s : ℝ) ^ (a + 5) := by
          have h2 := hCΛ.trans hΓs
          have h3 := h.y_le.trans hxs
          gcongr
      _ = _ := by ring
  · calc 4 * (R.K : ℝ) + 1 ≤ (R.s : ℝ) ^ a + (R.s : ℝ) ^ a := add_le_add hK (one_le_pow₀ hs1)
      _ = 2 * (R.s : ℝ) ^ a := by ring
      _ ≤ R.s * (R.s : ℝ) ^ a := by gcongr; linarith
      _ = (R.s : ℝ) ^ (a + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hs1 (by omega)

/-- The sizes of all sites and terms are at most `r^{a+9}`. -/
theorem sizes_all (h : Lengths R Γ b x l t) {CΛ : ℝ} (hCΛ : CΛ ≤ Γ) (hq : (q : ℝ) ≤ Γ)
    (hK : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a) :
    (R.r : ℝ) ^ 5 * Real.log q ≤ (R.r : ℝ) ^ (a + 9) ∧
      CΛ * (1 + b) * (R.s : ℝ) ^ 2 * (9 * (R.r : ℝ) ^ 2 + 1) ≤ (R.r : ℝ) ^ (a + 9) ∧
      b * (R.r : ℝ) ^ 5 + 4 * R.K * R.N + (R.r : ℝ) ^ a ≤ (R.r : ℝ) ^ (a + 9) := by
  have hsr := h.s_le_r
  have hs := h.s_ge
  have hr : 1000 ≤ (R.r : ℝ) := hs.trans hsr
  have hΓs : Γ ≤ R.r := (h.Γ_le_t.trans h.t_le_s).trans hsr
  have hxs : x ≤ R.r := (h.x_le_t.trans h.t_le_s).trans hsr
  have hb := h.b_nonneg
  have hr1 : (1 : ℝ) ≤ R.r := by linarith
  have hlogq : Real.log q ≤ R.r := by
    have h1 := Real.log_le_sub_one_of_pos (x := (q : ℝ) + 1) (by positivity)
    have h2 : Real.log q ≤ Real.log (q + 1) := by
      rcases Nat.eq_zero_or_pos q with h3 | h3
      · rw [h3]; simp
      · exact Real.log_le_log (by exact_mod_cast h3) (by linarith)
    linarith
  have hNr : (R.N : ℝ) ≤ R.r := by
    have h1 := R.scales
    have h2 : R.N * 1 ≤ R.N * R.g := Nat.mul_le_mul_left _ R.one_le_g
    exact_mod_cast (by omega : R.N ≤ R.r)
  refine ⟨?_, ?_, ?_⟩
  · calc (R.r : ℝ) ^ 5 * Real.log q ≤ (R.r : ℝ) ^ 5 * R.r := by gcongr
      _ = (R.r : ℝ) ^ 6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
  · have h1 : 9 * (R.r : ℝ) ^ 2 + 1 ≤ R.r * (R.r : ℝ) ^ 2 := by nlinarith
    calc CΛ * (1 + b) * (R.s : ℝ) ^ 2 * (9 * (R.r : ℝ) ^ 2 + 1)
        ≤ R.r * R.r * (R.r : ℝ) ^ 2 * (R.r * (R.r : ℝ) ^ 2) := by
          have h2 := hCΛ.trans hΓs
          have h3 := h.y_le.trans hxs
          gcongr
      _ = (R.r : ℝ) ^ 7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
  · have h1 : b * (R.r : ℝ) ^ 5 ≤ (R.r : ℝ) ^ (a + 6) := by
      calc b * (R.r : ℝ) ^ 5 ≤ R.r * (R.r : ℝ) ^ 5 := by
            have := h.y_le
            gcongr
            linarith
        _ = (R.r : ℝ) ^ 6 := by ring
        _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
    have h2 : 4 * (R.K : ℝ) * R.N ≤ (R.r : ℝ) ^ (a + 6) := by
      calc 4 * (R.K : ℝ) * R.N ≤ (R.r : ℝ) ^ a * R.r := by
            have h3 : (R.s : ℝ) ^ a ≤ (R.r : ℝ) ^ a := by gcongr
            have h4 := hK.trans h3
            gcongr
        _ = (R.r : ℝ) ^ (a + 1) := by ring
        _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
    have h3 : (R.r : ℝ) ^ a ≤ (R.r : ℝ) ^ (a + 6) := pow_le_pow_right₀ hr1 (by omega)
    calc b * (R.r : ℝ) ^ 5 + 4 * R.K * R.N + (R.r : ℝ) ^ a ≤ 3 * (R.r : ℝ) ^ (a + 6) := by linarith
      _ ≤ R.r * (R.r : ℝ) ^ (a + 6) := by gcongr; linarith
      _ = (R.r : ℝ) ^ (a + 7) := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)

/-- The annulus has at most `e^{3 s^{1/8}}` sites. -/
theorem annulus_le (h : Lengths R Γ b x l t) : 9 * (R.r : ℝ) ^ 2 ≤ Real.exp (3 * t) := by
  have h1 : (9 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t, h.t_ge]
  calc 9 * (R.r : ℝ) ^ 2 ≤ Real.exp t * Real.exp t ^ 2 := by
        have := h.l_le
        rw [h.r_eq]
        gcongr
    _ = Real.exp (3 * t) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

variable [NeZero q]

/-- **All conditions of the comparison hold** for `n₁ = ⌈6 (a + 9) log r⌉`, `n₂ = ⌈6 (a + 9) log s⌉`,
`Λ₀ = Λ₁ = s^{a+9}`, `Λ = r^{a+9}` and `H₀ = r^{12 (a+9)}`. -/
theorem ringParams (h : Lengths R Γ b x l t) {Cm : ℕ} {CΛ : ℝ} (hCΛ0 : 0 ≤ CΛ) (hCΛ : CΛ ≤ Γ)
    (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hr : 42 * ((a : ℝ) + 9) * (markovExp a + 10) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ) (hq : (q : ℝ) ≤ Γ)
    (h64 : 1289618 ≤ Γ) (hρ : 8400 * ((a : ℝ) + 9) * ρ₀ < Γ) (hm : (2 * Cm + 1) * R.s ≤ R.hmax)
    (hh : (R.hmax : ℝ) ≤ (R.s : ℝ) ^ 2) (hw1 : x ^ 2 ≤ R.w)
    (hw : 8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) * ((1 + b) * x ^ 2) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w) (hK : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a) :
    RingParams R q ρ₀ b ((R.r : ℝ) ^ 5) ((R.r : ℝ) ^ a) (steps a l) (steps a x) (Cm * R.s) (Real.exp (3 * t))
      (CΛ * (1 + b) * (R.s : ℝ) ^ 2) ((R.r : ℝ) ^ (a + 9)) ((R.s : ℝ) ^ (a + 9)) ((R.s : ℝ) ^ (a + 9))
      ((R.r : ℝ) ^ (12 * (a + 9))) (Real.exp (-(markovExp a * x))) (Real.exp (-(markovExp a * l))) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx := h.x_ge
  have hl : 1000 ≤ l := hx.trans h.x_le_l
  have hsr := h.s_le_r
  have hs := h.s_ge
  have hs1 : (1 : ℝ) ≤ R.s := by linarith
  have hb := h.b_nonneg
  have hρ0 : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
  have hsh : (R.s : ℝ) ≤ R.hmax := by
    have h1 : R.s ≤ (2 * Cm + 1) * R.s := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h1.trans hm
  obtain ⟨n1, n2, n3, n4⟩ := sizes_near (q := q) h hCΛ hq h64 hh hK
  obtain ⟨m1, m2, m3⟩ := sizes_all (q := q) h hCΛ hq hK
  have hmono : (R.s : ℝ) ^ (a + 9) ≤ (R.r : ℝ) ^ (a + 9) := pow_le_pow_left₀ (by linarith) hsr _
  refine
  { steps₁ := one_le_steps a (by linarith)
    steps₂ := one_le_steps a (by linarith)
    width := ?_
    height := ?_
    margin := ?_
    sites_le := annulus_le h
    cs_nonneg := by positivity
    one_le_near := one_le_pow₀ hs1
    near_le := hmono
    sectors := n4
    sectors_le := hmono
    near_dim := n2
    near_ref := n3
    dim := m1
    ref := m2
    norm := m3
    cap_pos := by have : (0 : ℝ) < R.r := by linarith
                  positivity
    markov := markov_near h hc hr hsh n1 hw
    markov' := markov_far h hc hr hsh }
  · have h1 := steps_le a (by linarith : 1 ≤ x)
    have h2 : 1200 * (steps a x : ℝ) * ρ₀ < R.w := by
      calc 1200 * (steps a x : ℝ) * ρ₀ ≤ 1200 * (7 * ((a : ℝ) + 9) * x) * ρ₀ := by gcongr
        _ = 8400 * ((a : ℝ) + 9) * ρ₀ * x := by ring
        _ < Γ * x := by gcongr
        _ ≤ x * x := by have := h.le_x; gcongr
        _ = x ^ 2 := by ring
        _ ≤ R.w := hw1
    exact_mod_cast h2
  · have h1 := steps_le a (by linarith : 1 ≤ l)
    have h2 : 6 * (steps a l : ℝ) * ρ₀ < R.hmax := by
      calc 6 * (steps a l : ℝ) * ρ₀ ≤ 6 * (7 * ((a : ℝ) + 9) * l) * ρ₀ := by gcongr
        _ = 42 * ((a : ℝ) + 9) * ρ₀ * l := by ring
        _ ≤ 8400 * ((a : ℝ) + 9) * ρ₀ * l := by gcongr; norm_num
        _ < Γ * l := by gcongr
        _ ≤ t * t := by
            have h3 := h.Γ_le_t
            have h4 := h.l_le
            have h5 := h.t_ge
            gcongr
        _ ≤ R.hmax := h.sq_t_le.trans hsh
    exact_mod_cast h2
  · refine le_trans ?_ hm
    calc 2 * (Cm * R.s) = 2 * Cm * R.s := by ring
      _ ≤ (2 * Cm + 1) * R.s := Nat.mul_le_mul_right _ (by omega)

end Parameters

end RingPressure

end Part6

section Part7
open Reg GibbsMarkov RingMarkov RingPressure

/-! ### The final theorem -/

/-- **The reference states of Section 12.5 as they are used here**, for interactions of range `ρ₀` between
spins of dimension `q`. For every rate `ρ` there are constants, such that for large cells, `log s ≥ C₀ (1 +
b)`, the ordinary Hamiltonians have reference states with the margin `Cm s` and with errors at most `e^{-ρ
s^{1/8}}`, on all regions with at most `e^{3 s^{1/8}}` sites. See `referenceStates` for the proof. -/
def ReferenceStates (ρ₀ q : ℕ) [NeZero q] : Prop :=
  ∀ ρ : ℝ, ∃ (C₀ : ℝ) (Cm : ℕ) (CΛ : ℝ), ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
    (G : Scales L ρ₀), G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s →
      HasReference H (Cm * G.s) (Real.exp (3 * (G.s : ℝ) ^ (1 / 8 : ℝ)))
        (Real.exp (-(ρ * (G.s : ℝ) ^ (1 / 8 : ℝ)))) (CΛ * (1 + b) * (G.s : ℝ) ^ 2)

/-- `3 s^{1/8} ≤ s^{1/3}` for large `s`. -/
theorem RingPressure.three_mul_le {s : ℕ} (hs : 6 ≤ Real.log s) :
    3 * (s : ℝ) ^ (1 / 8 : ℝ) ≤ (s : ℝ) ^ (1 / 3 : ℝ) := by
  have hs0 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hs; linarith
    · exact_mod_cast h
  rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0]
  have h1 : (3 : ℝ) ≤ Real.exp (5 / 4) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := (5 / 4 : ℝ)) (by norm_num)
    norm_num at h2 ⊢
    linarith
  calc 3 * Real.exp (Real.log s * (1 / 8)) ≤ Real.exp (5 / 4) * Real.exp (Real.log s * (1 / 8)) := by gcongr
    _ = Real.exp (5 / 4 + Real.log s * (1 / 8)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **The reference states exist**, by `exists_ordinary_reference`. -/
theorem referenceStates (ρ₀ q : ℕ) [NeZero q] : ReferenceStates ρ₀ q := by
  intro ρ
  obtain ⟨C₀, Cm, CΛ, h1, h2, h⟩ := exists_ordinary_reference ρ₀ q (max ρ 0)
  refine ⟨C₀ + 6, Cm, CΛ, ?_⟩
  intro L _ b H G hM hs F C M J D₀ hMC hJM hF hdist hD₀ hcard
  have hb := Restoration.strength_nonneg H
  have hs6 : 6 ≤ Real.log G.s := by nlinarith
  have h3 := RingPressure.three_mul_le hs6
  have hp8 : (0 : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hsup : SupportedOn C (∑ Z ∈ F, H.term Z) :=
    SupportedOn.sum fun Z hZ => (H.support Z).mono (hF Z hZ).2
  obtain ⟨κ, hκ, ℓ, ℓM, T, h4⟩ := h H G hM
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs) F hMC hJM
    (fun Z hZ _ => (hF Z hZ).2) hdist hD₀ (hcard.trans (Real.exp_le_exp.mpr h3))
    (Kc := restrict C (∑ Z ∈ F, H.term Z)) (place_restrict hsup)
  refine ⟨κ, hκ, ℓ, ℓM, T, SeparationReference.stripReference_mono h4 ?_ le_rfl le_rfl⟩
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  calc ρ * (G.s : ℝ) ^ (1 / 8 : ℝ) ≤ max ρ 0 * (G.s : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp8
    _ ≤ max ρ 0 * (G.s : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

namespace RingData
variable {L : ℕ} [NeZero L] (R : RingData L)

/-- **Admissible fields** for the openings `σ`: the field on an arc `α` is Hermitian, acts on the sites
`R.fld σ α` of the arc with level at least `-30`, and has norm at most `cap`. -/
def Admissible {q : ℕ} (cap : ℝ) (σ : R.Choice) (P : R.Arc → Op (Site L) q) : Prop :=
  ∀ α, (P α).IsHermitian ∧ SupportedOn (R.fld σ α) (P α) ∧ ‖P α‖ ≤ cap

/-- **The opened Hamiltonian**: the terms of `F` that reach outside of the ring and do not touch the openings,
minus the separate fields. -/
def opened {q ρ₀ : ℕ} {b : ℝ} (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L))) (σ : R.Choice)
    (P : R.Arc → Op (Site L) q) : Op (Site L) q :=
  ∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ α, P α

/-- The openings of a ring with admissible fields. -/
abbrev Opening (q : ℕ) (cap : ℝ) : Type :=
  {ξ : R.Choice × (R.Arc → Op (Site L) q) // R.Admissible cap ξ.1 ξ.2}

end RingData

namespace RingPressure

section Final
variable {L : ℕ} [NeZero L] {R : RingData L} {Γ b x l t : ℝ} {q ρ₀ a : ℕ}

/-- The number of sites of the disk and of the interior of the ring. -/
theorem sites_le (h : Lengths R Γ b x l t) {n : ℕ} (hn : n ≤ R.r ^ 4) :
    (n : ℝ) + (2 * (R.r : ℝ) + 1) ^ 2 ≤ (R.r : ℝ) ^ 5 := by
  have h1 : (n : ℝ) ≤ (R.r : ℝ) ^ 4 := by exact_mod_cast hn
  have h2 : 1000 ≤ (R.r : ℝ) := h.s_ge.trans h.s_le_r
  have h3 : (2 * (R.r : ℝ) + 1) ^ 2 ≤ (R.r : ℝ) ^ 4 := by
    calc (2 * (R.r : ℝ) + 1) ^ 2 ≤ (R.r * R.r) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      _ = (R.r : ℝ) ^ 4 := by ring
  calc (n : ℝ) + (2 * (R.r : ℝ) + 1) ^ 2 ≤ 2 * (R.r : ℝ) ^ 4 := by linarith
    _ ≤ R.r * (R.r : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (R.r : ℝ) ^ 5 := by ring

/-- The error for the parameters in `ringParams`. -/
theorem error_le (h : Lengths R Γ b x l t) (haΓ : (a : ℝ) + 10 ≤ Γ) :
    ringError (steps a l) (steps a x) ((R.r : ℝ) ^ (a + 9)) ((R.s : ℝ) ^ (a + 9)) ((R.s : ℝ) ^ (a + 9))
      ((R.r : ℝ) ^ (12 * (a + 9))) (Real.exp (-(markovExp a * x))) (Real.exp (-(markovExp a * l)))
      (Real.exp (-(4 * ((a : ℝ) + 9) * t))) ≤ 1 / (R.s : ℝ) ^ a := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx := h.x_ge
  have h1 : ((a : ℝ) + 9) * l ≤ (a + 9) * t := mul_le_mul_of_nonneg_left h.l_le (by positivity)
  have h2 : (a : ℝ) + 10 ≤ t := haΓ.trans h.Γ_le_t
  have h3 : 1 + ((a : ℝ) + 9) * l ≤ Real.exp x := by
    rw [← h.s_eq]
    refine le_trans ?_ h.sq_t_le
    have := h.t_ge
    nlinarith
  rw [h.s_eq, h.r_eq]
  exact ringError_le (by linarith) h.x_le_l h3 (le_steps a l) (le_steps a x)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h.l_le (by positivity))))

/-- The conditions on the cost `v` of one trial. -/
theorem cost_le (h : Lengths R Γ b x l t) {v : ℝ} (hw1 : x ^ 2 ≤ R.w)
    (hv1 : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v) (hv2 : v ≤ R.s) (h1 : trialThreshold ρ₀ a * (1 + b) ≤ x) :
    x ≤ v ∧ trialThreshold ρ₀ a * v ≤ R.s * x := by
  have hx := h.x_ge
  have hb := h.b_nonneg
  have hwpos : (0 : ℝ) ≤ R.w := Nat.cast_nonneg _
  have hv3 : x ≤ v := by
    refine le_trans ?_ hv1
    have h2 : x ≤ R.w := le_trans (by nlinarith) hw1
    have h3 : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ 12 * (ρ₀ + 1) * (1 + b) := by nlinarith
    exact h2.trans (le_mul_of_one_le_left hwpos h4)
  refine ⟨hv3, ?_⟩
  have h2 : trialThreshold ρ₀ a ≤ x := by
    have h3 := (one_le_cutThreshold ρ₀).trans (cutThreshold_le_trialThreshold ρ₀ a)
    exact le_trans (by nlinarith) h1
  calc trialThreshold ρ₀ a * v ≤ x * v := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ ≤ x * R.s := mul_le_mul_of_nonneg_left hv2 (by linarith)
    _ = R.s * x := mul_comm _ _

variable [NeZero q]

/-- The comparison for given lengths, if the constant `Γ` in `Lengths` is large enough. -/
theorem comparison_of_lengths {H : Interaction L q ρ₀ b} {Dsk : Finset (Site L)}
    {F : Finset (Finset (Site L))} {D₀ : ℕ} {v : ℝ} (hg : R.Separated)
    (h : Lengths R Γ b (Real.log R.s) l t) {Cm : ℕ} {CΛ : ℝ}
    (hCΛ0 : 0 ≤ CΛ) (hCΛ : CΛ ≤ Γ) (hc : beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ)
    (hr : 42 * ((a : ℝ) + 9) * (markovExp a + 10) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ) (hq : (q : ℝ) ≤ Γ)
    (h64 : 1289618 ≤ Γ) (hρΓ : 8400 * ((a : ℝ) + 9) * ρ₀ < Γ) (haΓ : (a : ℝ) + 10 ≤ Γ)
    (href : HasReference H (Cm * R.s) (Real.exp (3 * t)) (Real.exp (-(4 * ((a : ℝ) + 9) * t)))
      (CΛ * (1 + b) * (R.s : ℝ) ^ 2))
    (hρ : ρ₀ ≤ R.r₀) (hth : trialThreshold ρ₀ a * (1 + b) ≤ Real.log R.s) (hm : (2 * Cm + 1) * R.s ≤ R.hmax)
    (hh : R.hmax ≤ R.s ^ 2) (hw1 : Real.log R.s ^ 2 ≤ R.w)
    (hw : 8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) * ((1 + b) * Real.log R.s ^ 2) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w)
    (hv1 : 12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v) (hv2 : v ≤ R.s)
    (hN1 : (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N)
    (hN2 : R.N ≤ Real.exp ((trialCost a + 2) * v)) (hK : 4 * R.K ≤ R.s ^ a) (hDsk : #Dsk ≤ R.r ^ 4)
    (hD₀ : R.g ≤ D₀) (hF : ∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) :
    PressureComparison (R.farSites Dsk D₀) (∑ Z ∈ F, H.term Z)
      (fun ξ : R.Opening q ((R.r : ℝ) ^ (12 * (a + 9))) => R.opened H F ξ.1.1 ξ.1.2) ((R.r : ℝ) ^ a)
      (2 / (R.s : ℝ) ^ a) := by
  have hK' : 4 * (R.K : ℝ) ≤ (R.s : ℝ) ^ a := by exact_mod_cast hK
  have hpar := ringParams (q := q) (ρ₀ := ρ₀) (a := a) h hCΛ0 hCΛ hc hr hq h64 hρΓ hm (by exact_mod_cast hh)
    hw1 hw hK'
  obtain ⟨hv3, hv4⟩ := cost_le (a := a) h hw1 hv1 hv2 hth
  intro B₁ B₂ hB₁ hB₂ sB₁ sB₂ nB₁ nB₂ η₀ hop
  have key := RingData.pressure_le_explicit (H := H) hg hρ hF hv1 hth hv3 hv4 hK' hN1 hN2
    (sites_le h hDsk) hpar
    href hD₀ hB₁ hB₂ sB₁ sB₂ nB₁ nB₂ (η₀ := η₀) fun σ P hP => hop ⟨(σ, P), hP⟩
  refine le_trans ?_ key
  have h1 : 2 / (R.s : ℝ) ^ a = 1 / (R.s : ℝ) ^ a + 1 / (R.s : ℝ) ^ a := by ring
  have h2 := error_le h haΓ
  linarith

/-- The constants `Γ`, `Cw` and the lower bound for `log s`. -/
theorem exists_constants (ρ₀ q a : ℕ) [NeZero q] {CΛ : ℝ} (hCΛ : 0 ≤ CΛ) : ∃ Γ Cw : ℝ, 1 ≤ Cw ∧
    CΛ ≤ Γ ∧ beltConst q ((2 * ρ₀ + 1) ^ 2) ≤ Γ ∧
    42 * ((a : ℝ) + 9) * (markovExp a + 10) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Γ ∧ (q : ℝ) ≤ Γ ∧
    1289618 ≤ Γ ∧ 8400 * ((a : ℝ) + 9) * ρ₀ < Γ ∧ (a : ℝ) + 10 ≤ Γ ∧
    8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) ≤ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * Cw := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hβ0 : 0 < beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ := beltRate_pos q _ ρ₀
  have hc0 := (beltConst_pos q ((2 * ρ₀ + 1) ^ 2)).le
  have hB := markovExp_nonneg a
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hρ0 : (0 : ℝ) ≤ 8400 * ((a : ℝ) + 9) * ρ₀ := by positivity
  obtain ⟨W, hW0, hW⟩ : ∃ W : ℝ, 0 ≤ W ∧ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * W =
      8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) := ⟨_, by positivity, mul_div_cancel₀ _ hβ0.ne'⟩
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧ beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * V =
      42 * ((a : ℝ) + 9) * (markovExp a + 10) := ⟨_, by positivity, mul_div_cancel₀ _ hβ0.ne'⟩
  refine ⟨CΛ + beltConst q ((2 * ρ₀ + 1) ^ 2) + V + q + 8400 * ((a : ℝ) + 9) * ρ₀ + (a + 10) + 1289618, 1 + W,
    by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith, by linarith, ?_⟩
  · rw [← hV]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le
  · rw [← hW]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ0.le

end Final

end RingPressure

/-- **Propositions 12 and 13 of the paper for one ring.** Two Hamiltonians on a disk have the same ordinary
terms, and they differ by operators `B⁺`, `B⁻` far outside of a ring. Suppose that for every choice of the
openings, and for all separate fields of norm at most `r^{12 (a + 9)}` on the arcs, the pressures of the
opened Hamiltonians are ordered up to `η₀`. Then the pressures of the two Hamiltonians are ordered up to `η₀
+ 2 s^{-a}`.

The constants `Ch`, `Cw` and `C` depend only on the range `ρ₀`, on `q` and on the exponent `a`. The
conditions are as follows, where `s` is the size of the cells, `r` the radius of the ring and `v` the cost
of one trial.
* (S0) The candidates at a mark are separated, `R.Separated`: their spacing `g` is large compared with `w`,
  `hmax`, `r₀` and `s`.
* (S1) `log s ≥ C (1 + b)`, and `Ch s ≤ hmax ≤ s²`.
* (S2) `w ≥ Cw (1 + b) (log s)²`.
* (S3) `12 (ρ₀ + 1) (1 + b) w ≤ v ≤ s`, and the number `N` of candidates satisfies the two conditions of
  Eq. (346), see `exists_trial_count`.
* (S4) `4 K ≤ s^a` for the number `4 K` of marks.
* (S5) `log r ≤ s^{1/8}`, the disk has at most `r⁴` sites, and `B⁺`, `B⁻` act at distance at least `D₀ ≥ g`
  from the square of radius `r`.
* (S6) `B⁺` and `B⁻` have norm at most `r^a`. -/
theorem exists_ring_comparison (ρ₀ q : ℕ) [NeZero q] (a : ℕ) :
    ∃ (Ch : ℕ) (Cw C : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
      (G : Scales L ρ₀) (R : RingData L) {Dsk : Finset (Site L)} {F : Finset (Finset (Site L))} {D₀ : ℕ}
      {v : ℝ},
      G.M = 10000 → R.s = G.s → ρ₀ ≤ R.r₀ → R.Separated →
      C * (1 + b) ≤ Real.log R.s → Ch * R.s ≤ R.hmax → R.hmax ≤ R.s ^ 2 →
      Cw * (1 + b) * Real.log R.s ^ 2 ≤ R.w →
      12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v → v ≤ R.s →
      (4 * a + 4) * Real.log R.s * Real.exp ((trialCost a + 1) * v) ≤ R.N →
      R.N ≤ Real.exp ((trialCost a + 2) * v) →
      4 * R.K ≤ R.s ^ a →
      Real.log R.r ≤ (R.s : ℝ) ^ (1 / 8 : ℝ) → #Dsk ≤ R.r ^ 4 → R.g ≤ D₀ →
      (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) →
      PressureComparison (R.farSites Dsk D₀) (∑ Z ∈ F, H.term Z)
        (fun ξ : R.Opening q ((R.r : ℝ) ^ (12 * (a + 9))) => R.opened H F ξ.1.1 ξ.1.2) ((R.r : ℝ) ^ a)
        (2 / (R.s : ℝ) ^ a) := by
  obtain ⟨C₀, Cm, CΛ', href⟩ := referenceStates ρ₀ q (4 * ((a : ℝ) + 9))
  obtain ⟨CΛ, hCΛ0, hCΛ'⟩ : ∃ CΛ : ℝ, 0 ≤ CΛ ∧ CΛ' ≤ CΛ := ⟨max CΛ' 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨Γ, Cw, hCw, k1, k2, k3, k4, k5, k6, k7, k8⟩ := exists_constants ρ₀ q a hCΛ0
  obtain ⟨X, hX1, hX⟩ := exists_large Γ
  have ay := abs_nonneg C₀
  have at' := abs_nonneg (trialThreshold ρ₀ a)
  refine ⟨2 * Cm + 1, Cw, X + |C₀| + |trialThreshold ρ₀ a|, by omega, hCw, by linarith, ?_⟩
  intro L _ b H G R Dsk F D₀ v hM hsG hρ hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hDsk hD₀ hF
  have hb := Restoration.strength_nonneg H
  have hy1 : 1 ≤ 1 + b := by linarith
  -- the consequences of the first condition
  have use : ∀ {c : ℝ}, c ≤ X + |C₀| + |trialThreshold ρ₀ a| → c * (1 + b) ≤ Real.log R.s := fun hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hC
  have c1 : X ≤ Real.log R.s :=
    (le_mul_of_one_le_right (by linarith) hy1).trans (use (by linarith))
  have c2 : C₀ * (1 + b) ≤ Real.log G.s := by
    rw [← hsG]
    exact use (by linarith [le_abs_self C₀])
  have c4 : 1 + b ≤ Real.log R.s := (le_mul_of_one_le_left (by linarith) le_rfl).trans (use (by linarith))
  obtain ⟨g1, g2⟩ := hX _ c1
  have hlen := Lengths.of_log R hb (by linarith) g1 g2 c4 hlr
  have hs0 : (0 : ℝ) < R.s := by linarith [hlen.s_ge]
  have ht8 : (R.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (Real.log R.s / 8) := by
    rw [Real.rpow_def_of_pos hs0]
    congr 1
    ring
  have hy0 : 0 ≤ (1 + b) * Real.log R.s ^ 2 := by positivity
  have hw' : Cw * ((1 + b) * Real.log R.s ^ 2) ≤ R.w := by rw [← mul_assoc]; exact hw
  have hw1 : Real.log R.s ^ 2 ≤ R.w :=
    ((le_mul_of_one_le_left (by positivity) hy1).trans (le_mul_of_one_le_left hy0 hCw)).trans hw'
  have hw2 : 8400 * ((a : ℝ) + 9) * (markovExp a + (a + 9) + 5) * ((1 + b) * Real.log R.s ^ 2) ≤
      beltRate q ((2 * ρ₀ + 1) ^ 2) ρ₀ * R.w := by
    refine (mul_le_mul_of_nonneg_right k8 hy0).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw' (beltRate_pos q _ ρ₀).le
  -- the reference states
  have h1 := href H G hM c2
  rw [← hsG, ht8] at h1
  have href' := h1.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCΛ' (by linarith)) (by positivity : (0 : ℝ) ≤ (R.s : ℝ) ^ 2))
  have c3 := use (c := trialThreshold ρ₀ a) (by linarith [le_abs_self (trialThreshold ρ₀ a)])
  exact comparison_of_lengths hg hlen hCΛ0 k1 k2 k3 k4 k5 k6 k7 href' hρ c3 hh1 hh2 hw1 hw2 hv1 hv2 hN1 hN2 hK
    hDsk hD₀ hF

/-- **The comparison in the form of the specification**, with the error `s^{-a}`. The hypotheses are those of
`exists_ring_comparison` for the exponent `a + 1`, and the comparison for the opened Hamiltonians is written
out. -/
theorem exists_ring_pressure (ρ₀ q : ℕ) [NeZero q] (a : ℕ) :
    ∃ (Ch : ℕ) (Cw C : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
      (G : Scales L ρ₀) (R : RingData L) {Dsk : Finset (Site L)} {F : Finset (Finset (Site L))} {D₀ : ℕ}
      {v : ℝ},
      G.M = 10000 → R.s = G.s → ρ₀ ≤ R.r₀ → R.Separated →
      C * (1 + b) ≤ Real.log R.s → Ch * R.s ≤ R.hmax → R.hmax ≤ R.s ^ 2 →
      Cw * (1 + b) * Real.log R.s ^ 2 ≤ R.w →
      12 * (ρ₀ + 1) * (1 + b) * R.w ≤ v → v ≤ R.s →
      (4 * (a + 1 : ℕ) + 4) * Real.log R.s * Real.exp ((trialCost (a + 1) + 1) * v) ≤ R.N →
      R.N ≤ Real.exp ((trialCost (a + 1) + 2) * v) →
      4 * R.K ≤ R.s ^ (a + 1) →
      Real.log R.r ≤ (R.s : ℝ) ^ (1 / 8 : ℝ) → #Dsk ≤ R.r ^ 4 → R.g ≤ D₀ →
      (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ Dsk) →
      ∀ {Bp Bm : Op (Site L) q}, Bp.IsHermitian → Bm.IsHermitian →
      SupportedOn ({p ∈ Dsk | R.r + D₀ ≤ R.rho p} : Finset (Site L)) Bp →
      SupportedOn ({p ∈ Dsk | R.r + D₀ ≤ R.rho p} : Finset (Site L)) Bm →
      ‖Bp‖ ≤ (R.r : ℝ) ^ (a + 1) → ‖Bm‖ ≤ (R.r : ℝ) ^ (a + 1) → ∀ η₀ : ℝ,
      (∀ (σ : R.Choice) (P : R.Arc → Op (Site L) q), (∀ α, (P α).IsHermitian ∧
          SupportedOn (R.fld σ α) (P α) ∧ ‖P α‖ ≤ (R.r : ℝ) ^ (12 * (a + 10))) →
        Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ α, P α + Bm) - η₀ ≤
          Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ α, P α + Bp)) →
      Reg.pressure (∑ Z ∈ F, H.term Z + Bm) - η₀ - (R.s : ℝ) ^ (-(a : ℝ)) ≤
        Reg.pressure (∑ Z ∈ F, H.term Z + Bp) := by
  obtain ⟨Ch, Cw, C, h1, h2, h3, h⟩ := exists_ring_comparison ρ₀ q (a + 1)
  refine ⟨Ch, Cw, C, h1, h2, h3, ?_⟩
  intro L _ b H G R Dsk F D₀ v hM hsG hρ hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hDsk hD₀ hF Bp Bm hBp hBm
    sBp sBm nBp nBm η₀ hop
  have key := h H G R hM hsG hρ hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hDsk hD₀ hF Bp Bm hBp hBm sBp sBm nBp
    nBm η₀ fun ξ => hop ξ.1.1 ξ.1.2 ξ.2
  have hb := Restoration.strength_nonneg H
  have hs2 : (2 : ℝ) ≤ R.s := by
    have h4 : 1 ≤ Real.log R.s := by nlinarith
    have h5 : (0 : ℝ) < R.s := by
      rcases Nat.eq_zero_or_pos R.s with h6 | h6
      · rw [h6, Nat.cast_zero, Real.log_zero] at h4; linarith
      · exact_mod_cast h6
    have h6 := Real.add_one_le_exp (Real.log R.s)
    rw [Real.exp_log h5] at h6
    linarith
  have e1 : 2 / (R.s : ℝ) ^ (a + 1) ≤ (R.s : ℝ) ^ (-(a : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, pow_succ, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  linarith

end Part7

section Part8
open RingPressure

/-! ### The disks of the mesh -/

/-- **The comparison for a disk of the mesh**, in the form of the hypothesis of `exists_order_disk`. The
numerical conditions are those of `exists_ring_comparison` for the ring of the disk. -/
theorem exists_disk_comparison (ρ₀ q : ℕ) [NeZero q] (a : ℕ) :
    ∃ (Ch : ℕ) (Cw C : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
      {G : Scales L ρ₀} (S : DiskData G) {v : ℝ}, G.M = 10000 → S.s = G.s → S.toRingData.Separated →
      C * (1 + b) ≤ Real.log S.s → Ch * S.s ≤ S.hmax → S.hmax ≤ S.s ^ 2 →
      Cw * (1 + b) * Real.log S.s ^ 2 ≤ S.w →
      12 * (ρ₀ + 1) * (1 + b) * S.w ≤ v → v ≤ S.s →
      (4 * a + 4) * Real.log S.s * Real.exp ((trialCost a + 1) * v) ≤ S.N →
      S.N ≤ Real.exp ((trialCost a + 2) * v) →
      4 * S.K ≤ S.s ^ a → Real.log S.r ≤ (S.s : ℝ) ^ (1 / 8 : ℝ) →
      PressureComparison (S.disk \ S.deep) (S.diskHam H)
        (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) ((S.r : ℝ) ^ a)
        (2 / (S.s : ℝ) ^ a) := by
  obtain ⟨Ch, Cw, C, h1, h2, h3, h⟩ := exists_ring_comparison ρ₀ q a
  refine ⟨Ch, Cw, C, h1, h2, h3, ?_⟩
  intro L _ b H G S v hM hsG hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr
  have h4 := S.lengths
  have h5 := S.toRingData.scales
  have hcard : #S.disk ≤ S.r ^ 4 := by
    refine S.card_disk_le.trans ?_
    have h6 : 10 ≤ S.r := by omega
    calc 100 * S.r ^ 2 = 10 ^ 2 * S.r ^ 2 := by norm_num
      _ ≤ S.r ^ 2 * S.r ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h6 2)
      _ = S.r ^ 4 := by ring
  have key := h H G S.toRingData (Dsk := S.disk) (F := {Z | Z.Nonempty ∧ Z ⊆ S.disk}) (D₀ := S.g) hM hsG
    S.range_eq.ge hg hC hh1 hh2 hw hv1 hv2 hN1 hN2 hK hlr hcard le_rfl fun Z hZ _ =>
      ((mem_filter_univ Z).mp hZ).2
  have e1 : ∀ σ : S.Choice,
      ({Z ∈ ({Z | Z.Nonempty ∧ Z ⊆ S.disk} : Finset (Finset (Site L))) | S.IsOuter σ Z} :
        Finset (Finset (Site L))) =
      ({Z | Z ⊆ S.disk ∧ S.IsOuter σ Z} : Finset (Finset (Site L))) := fun σ => by
    ext Z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h6⟩, h7⟩
      exact ⟨h6, h7⟩
    · rintro ⟨h6, h7⟩
      obtain ⟨p, hp, -⟩ := h7.2
      exact ⟨⟨⟨p, hp⟩, h6⟩, h7⟩
  have e2 : (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) =
      fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) =>
        S.toRingData.opened H {Z | Z.Nonempty ∧ Z ⊆ S.disk} ξ.1.1 ξ.1.2 := by
    funext ξ
    unfold DiskData.openedHam RingData.opened
    rw [e1]
  rw [e2]
  refine PressureComparison.mono key (fun p hp => ?_) le_rfl le_rfl
  have h6 := DiskData.le_rho_of_mem_sdiff_deep hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1, by omega⟩

namespace RingPressure

/-- The number of marks for the lengths in `MeshScales.lean`. -/
theorem marks_le (K : LengthConsts) {y : ℝ} {L ρ₀ a : ℕ} {G : Scales L ρ₀} (h : K.Good y G.s ρ₀)
    (hM : G.M = 10000) (hL : 100 * K.ringRadius y G.s ≤ L) (ha : 9 ≤ a) (hs : 10 ^ 7 ≤ G.s) :
    4 * (K.diskLengths y G h hM hL).K ≤ G.s ^ a := by
  set ℓ := K.diskLengths y G h hM hL with hℓ
  have h1 := ℓ.scales
  have hu : ℓ.u ≤ ℓ.step := by
    have : ℓ.step = 3 * ℓ.u / 2 := rfl
    omega
  have hu0 : 0 < ℓ.u := by omega
  have hr : ℓ.r = 10 ^ 12 * G.s ^ 7 * ℓ.u := by
    change K.ringRadius y G.s = 10 ^ 12 * G.s ^ 7 * K.markGap y G.s
    unfold LengthConsts.ringRadius LengthConsts.margin LengthConsts.endWidth
    ring
  have h2 : ℓ.K ≤ 2 * (10 ^ 12 * G.s ^ 7) + 1 := by
    have h3 : 2 * (ℓ.r - 20 * ℓ.u) / ℓ.step ≤ 2 * ℓ.r / ℓ.u :=
      Nat.div_le_div (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hu hu0.ne'
    have h4 : 2 * ℓ.r / ℓ.u = 2 * (10 ^ 12 * G.s ^ 7) := by
      rw [hr, ← mul_assoc, Nat.mul_div_cancel _ hu0]
    exact Nat.add_le_add_right (h3.trans h4.le) 1
  have h5 : 1 ≤ G.s ^ 7 := Nat.one_le_pow _ _ (by omega)
  calc 4 * ℓ.K ≤ 4 * (2 * (10 ^ 12 * G.s ^ 7) + 1) := Nat.mul_le_mul_left _ h2
    _ ≤ (10 ^ 7) ^ 2 * G.s ^ 7 := by omega
    _ ≤ G.s ^ 2 * G.s ^ 7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
    _ = G.s ^ 9 := by ring
    _ ≤ G.s ^ a := Nat.pow_le_pow_right (by omega) ha

end RingPressure

/-- **The comparison for the lengths in `MeshScales.lean`.** All numerical conditions hold for the disks
with these lengths, if the constants `Ch`, `Cw` and `Cv` are large enough and if the cells are large, `log s
≥ C (1 + b)`. The exponent is at least `9`, since a ring has at most `s^9` marks. -/
theorem exists_mesh_comparison (ρ₀ q : ℕ) [NeZero q] {a : ℕ} (ha : 9 ≤ a) :
    ∃ (Ch : ℕ) (Cw : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ ∀ K : LengthConsts, K.a = a → Ch ≤ K.Ch → Cw ≤ K.Cw →
      12 * ((ρ₀ : ℝ) + 1) ≤ K.Cv → ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b)
        {G : Scales L ρ₀} (h : K.Good (1 + b) G.s ρ₀) (hM : G.M = 10000)
        (hL : 100 * K.ringRadius (1 + b) G.s ≤ L) (c : Site L) (h₁ : G.IsEdge c.1) (h₂ : G.IsEdge c.2),
        C * (1 + b) ≤ Real.log G.s →
        let S := (K.diskLengths (1 + b) G h hM hL).disk c h₁ h₂
        PressureComparison (S.disk \ S.deep) (S.diskHam H)
          (fun ξ : S.Repl q ((S.r : ℝ) ^ (12 * (a + 9))) => S.openedHam H ξ.1.1 ξ.1.2) ((S.r : ℝ) ^ a)
          (2 / (G.s : ℝ) ^ a) := by
  obtain ⟨Ch, Cw, C₀, h1, h2, h3, hmain⟩ := exists_disk_comparison ρ₀ q a
  refine ⟨Ch, Cw, h1, h2, fun K hKa hKh hKw hKv => ?_⟩
  obtain ⟨Cr, hCr0, hCr⟩ := K.exists_log_ringRadius_le
  obtain ⟨X, hX1, hX⟩ := exists_large (Cr + 2 * K.Cv * K.Cw + K.Ch + 10 ^ 7)
  have hw1 := K.one_le_Cw
  have hv1 := K.one_le_Cv
  have hvw : 0 ≤ K.Cv * K.Cw := by positivity
  have hCh0 : (0 : ℝ) ≤ K.Ch := Nat.cast_nonneg _
  refine ⟨C₀ + X, by linarith, ?_⟩
  intro L _ b H G h hM hL c h₁ h₂ hC
  have hb := Restoration.strength_nonneg H
  have hy1 : 1 ≤ 1 + b := by linarith
  have use : ∀ {c : ℝ}, c ≤ C₀ + X → c * (1 + b) ≤ Real.log G.s := fun hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hC
  have c1 : X ≤ Real.log G.s := (le_mul_of_one_le_right (by linarith) hy1).trans (use (by linarith))
  have c2 : 1 + b ≤ Real.log G.s := (le_mul_of_one_le_left (by linarith) hX1).trans (use (by linarith))
  obtain ⟨g1, g2⟩ := hX _ c1
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  set x := Real.log G.s with hx
  have hx1 : 1 ≤ x := by linarith
  have hex : Real.exp x = G.s := Real.exp_log hs0
  have hxs : x ≤ G.s := by
    have := Real.add_one_le_exp x
    rw [hex] at this
    linarith
  have hy2 : (1 + b) ^ 2 * x ^ 2 ≤ x ^ 4 := by
    calc (1 + b) ^ 2 * x ^ 2 ≤ x ^ 2 * x ^ 2 := by gcongr
      _ = x ^ 4 := by ring
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have he8 : Real.exp (x / 8) ≤ G.s := by
    rw [← hex]
    exact Real.exp_le_exp.mpr (by linarith)
  -- the conditions
  have hprice : K.trialPrice (1 + b) G.s ≤ G.s := by
    refine le_trans ?_ (g2.trans he8)
    calc K.trialPrice (1 + b) G.s = K.Cv * (1 + b) * K.width (1 + b) G.s := rfl
      _ ≤ K.Cv * (1 + b) * (2 * (K.Cw * (1 + b) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left h.width_le (by positivity)
      _ = 2 * K.Cv * K.Cw * ((1 + b) ^ 2 * x ^ 2) := by ring
      _ ≤ 2 * K.Cv * K.Cw * x ^ 4 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx4
  have hlogr : Real.log (K.ringRadius (1 + b) G.s) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := by
    have e1 : (G.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (x / 8) := by
      rw [Real.rpow_def_of_pos hs0]
      congr 1
      ring
    rw [e1]
    refine (hCr h).2.trans (le_trans ?_ g2)
    calc Cr * ((1 + b) ^ 2 * x ^ 2) ≤ Cr * x ^ 4 := mul_le_mul_of_nonneg_left hy2 hCr0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hx4
  have hChs : K.Ch * G.s ≤ G.s ^ 2 := by
    have h4 : (K.Ch : ℝ) ≤ G.s := le_trans (by nlinarith) hxs
    have h5 : K.Ch ≤ G.s := by exact_mod_cast h4
    rw [sq]
    exact Nat.mul_le_mul_right _ h5
  have hs7 : 10 ^ 7 ≤ G.s := by
    have h4 : ((10 ^ 7 : ℕ) : ℝ) ≤ G.s := by
      push_cast
      exact le_trans (by nlinarith) hxs
    exact_mod_cast h4
  subst hKa
  refine hmain H ((K.diskLengths (1 + b) G h hM hL).disk c h₁ h₂) (v := K.trialPrice (1 + b) G.s) hM rfl
    (K.disk_separated h hM hL c h₁ h₂) (use (by linarith)) (Nat.mul_le_mul_right _ hKh) hChs ?_ ?_ hprice
    h.le_cand h.cand_le (marks_le K h hM hL ha hs7) hlogr
  · refine le_trans ?_ h.le_width
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hKw (by positivity)
  · change 12 * ((ρ₀ : ℝ) + 1) * (1 + b) * K.width (1 + b) G.s ≤ K.Cv * (1 + b) * K.width (1 + b) G.s
    gcongr

end Part8

end GibbsDepth
