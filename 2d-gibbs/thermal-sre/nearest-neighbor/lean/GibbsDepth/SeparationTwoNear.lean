import GibbsDepth.SeparationReference

/-!
# The separation theorem with two near sets (Sections 14.4-14.6)

In the separation theorem the sites near the ends of the sectors are used at two places, and they need two
different accuracies. This file separates them.

* **The sweep** leaves information of the order of the log dimension `Λₛ` of its near sites after the first
  group of steps. The second group halves this information `n₂` times, so `n₂` is of the order `log Λₛ`. The
  level gap of one step is `1 / (3 n₂)`, and the Markov error `ε₀` for this gap has to be small compared
  with powers of `Λₛ` and of the number `Λ₁` of sectors.
* **The strip next to the overlap** is completed by a reference state, whose logarithm depends on the near
  sites with the size `Λ₀`. Its privacy is tested with belts of the full width, where the level gap is one.
  The Markov error `π₀` for this gap has to be small compared with powers of `Λ₀`.

In the theorems of `GibbsDepth.SeparationReference` both near sets are the same. Then the second group of
steps has to be long enough for `Λ₀`, and the Markov error of these steps is compared with powers of `Λ₀`.
For the first ring of Section 14 the number `Λ₀` is a power of the cell size `s`, but `Λₛ` is only a power
of `log s`. So the openings can be smaller by a factor `log s`.

## Main results

* `pressure_le_of_twoNear_of_reference`: the separation theorem with separate errors for the sweep and for
  the strip, in explicit form. The data `Sectors.TwoScale` are only used for the sweep.
* `pressure_le_of_gaps_twoNear_of_reference`: the same from Markov bounds for regions with level gaps.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

/-! ### The separation theorem -/

section TwoNear
open Reg Separation SeparationTwoScale SeparationReference
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ D₁ Q Q₁ M : Finset W}
  {η η₀ H₀ Λ Λ₀ Λₛ Λ₁ ε₀ ε₀' ε₁ ε₁' π₁ π₁' : ℝ}

/-- **The separation theorem with separate errors for the sweep and for the strip.** The hypothesis `h` is
only used for the sweep. Its near sites have the size `Λₛ`, and `ε₀`, `ε₁` are its Markov error and its
error of the detectors for all sites. The strip next to the overlap has its own sets `Q`, `D₀`, its own size
`Λ₀`, and the errors `π₁`, `π₁'` for the privacy. The size `Λ₀` is not multiplied with an error of the
sweep, and it does not enter the information that the sweep leaves. -/
theorem pressure_le_of_twoNear_of_reference
    (h : g.TwoScale v Kp Km Kc Nr D₁ Q₁ η η₀ H₀ Λ Λₛ Λ₁ ε₀ ε₀' ε₁ ε₁') (hΛ₀ : 1 ≤ Λ₀)
    (hpriv : ∀ i, Shielded₂ (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-6) 6)ᶜ {x ∈ Q | g.sec x = i}
      ({x ∈ Q | g.sec x = i} \ D₀) π₁ π₁')
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {ℓ : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
    {ℓM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Reg.Part S g.C) (Reg.Part S M) ℂ} {ε : ℝ}
    (hs : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) (hε₁ : 0 ≤ ε₁) (hε₁' : 0 ≤ ε₁') :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      (Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 448 * Λₛ ^ 3 * ε₀ ^ (1 / 6 : ℝ) + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * ε₁') +
        24 * (2 * Λ * √ε + Λ₀ * (Λ₁ * √(2 * π₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * π₁')) +
          4 * Λ ^ 2 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛₛ := h.near_one
  have hΛ₁ := h.sectors_one
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity (g.gibbs Km Kc) := isDensity_gibbsState hK
  -- the paired information
  have hpair : ∀ {N N' : Finset W} {a b : ℝ}, N ⊆ N' → bufferInfo (g.gibbs Km Kc) N N' ≤ a →
      bufferInfo (g.gibbs Km Kc) (N \ Nr) N' ≤ b →
      cmi (canonical (g.gibbs Km Kc)) (both N) (both N'ᶜ) (orig (N' \ N)) ≤
        112 * Λₛ ^ 3 * a ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * b ^ (1 / 6 : ℝ) := fun hN h1 h2 =>
    cmi_canonical_buffer_le' hσd hN hΛₛ h.near_size h.site_dim h.dim_le h.near_dim h1 h2
  have hVC : g.V ⊆ g.C := fun x hx => by simp at hx ⊢; linarith
  have hε₀ : 0 ≤ ε₀ := (bufferInfo_nonneg hσd hVC).trans h.markov_overlap
  have hε₀' : 0 ≤ ε₀' := (bufferInfo_nonneg hσd (sdiff_subset.trans hVC)).trans h.markov_overlap_far
  set a := ε₀ ^ (1 / 6 : ℝ) with ha
  set b := ε₀' ^ (1 / 6 : ℝ) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hε₀ _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hε₀' _
  set μ := 112 * Λₛ ^ 3 * a + 224 * Λ ^ 3 * b with hμ
  set μ' := 336 * Λ ^ 3 * b with hμ'
  have hμ0 : 0 ≤ μ := by positivity
  have hμ0' : 0 ≤ μ' := by positivity
  have hstep : ∀ i, ∀ k < n₁ + n₂, g.block i (v.p₁ k) (v.q₀ k) ⊆ g.block i (v.p₀ k) (v.q₁ k) := by
    intro i k hk x hx
    have va := v.left_le k hk
    have vb := v.right_le k hk
    simp at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩
  have hY : ∀ i, {x ∈ Q | g.sec x = i} ⊆ g.block i (-6) 6 := fun i x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    have h3 := hQ x h1
    have h4 := hMC (hQM h1)
    simp at h4 ⊢
    exact ⟨h2, by linarith, by linarith⟩
  obtain ⟨κ, _, κ', _, ω, hF, hcost, hpr, hpr', hsites⟩ := exists_state (v := v)
    (Ex := fun k => if k < n₁ then Nr else ∅)
    (Y := fun i => {x ∈ Q | g.sec x = i}) (Y' := fun i => {x ∈ Q | g.sec x = i} \ D₀) (cA := μ) (cB := μ)
    (c₁ := μ' + 4 * Λₛ + ε₁') (c₂ := μ + ε₁) (e := fun k => if k < n₁ then μ' else μ)
    (e' := fun k => if k < n₁ then ε₁' else ε₁) (l := fun k => if k < n₁ then Λₛ else 0) (n₁ := n₁)
    h.toComparison rfl (Nat.le_add_right _ _) hY (fun i => sdiff_subset.trans (hY i)) hpriv
    (fun i k hk => by
      dsimp only
      split_ifs with hk1
      · exact h.detector_far i k hk1
      · rw [sdiff_empty]
        exact h.detector_full i k (not_lt.mp hk1) hk)
    (hpair hVC h.markov_overlap h.markov_overlap_far)
    (fun i => hpair (fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩)
      (h.markov_copies i) (h.markov_copies_far i))
    (fun i k hk => by
      dsimp only
      split_ifs with hk1
      · have h1 := h.markov_far i k hk
        have h2 : Λₛ ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (by linarith) h.near_size 3
        refine (hpair (a := ε₀') (b := ε₀') (sdiff_subset.trans (hstep i k hk)) h1
          (by rw [Finset.sdiff_idem]; exact h1)).trans ?_
        rw [← hb, hμ']
        nlinarith
      · rw [sdiff_empty]
        exact hpair (hstep i k hk) (h.markov_full i k (not_lt.mp hk1) hk) (h.markov_far i k hk))
    (fun k _ => by
      dsimp only
      split_ifs
      · exact h.near_dim
      · simp)
    (by positivity) (by positivity)
    (fun k hk => by
      dsimp only
      rw [if_pos hk, if_pos hk, if_pos hk])
    (fun k _ hk => by
      dsimp only
      rw [if_neg (not_lt.mpr hk), if_neg (not_lt.mpr hk), if_neg (not_lt.mpr hk)]
      linarith)
  -- the trace defects
  have hdef : ∀ {Y : 𝒥 → Finset W} {E : 𝒥 → Finset (Regs W 𝒥 (n₁ + n₂))} {ε : ℝ},
      (∀ i, E i = up (orig (Y i))) → (∀ i, E i ⊆ (overlap g (n₁ + n₂)).G i) →
      (∀ i, cmi ω (up (orig (Y i))) ((overlap g (n₁ + n₂)).N i) (overlap g (n₁ + n₂)).Rec ≤ ε) →
      (overlap g (n₁ + n₂)).defect ω E ≤ Λ₁ * √(2 * ε) := by
    intro Y E ε hE hG h1
    refine (Overlap.defect_le hF.dens hF.classical hG).trans ?_
    have h2 : ∀ i ∈ (univ : Finset 𝒥), √(2 * cmi ω (E i) ((overlap g (n₁ + n₂)).N i)
        (overlap g (n₁ + n₂)).Rec) ≤ √(2 * ε) := by
      intro i _
      rw [hE]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h1 i) zero_le_two)
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right h.sectors_le (Real.sqrt_nonneg _)
  have hE : ∀ i, (overlap g (n₁ + n₂)).G i ∩ up (orig Q) = up (orig {x ∈ Q | g.sec x = i}) := by
    intro i
    ext z
    rcases z with ⟨x, c⟩ | r
    · have h3 := hQ x
      have h4 : x ∈ Q → -1 ≤ g.lev x := fun h => by simpa using hMC (hQM h)
      simp [Overlap.G, overlap]
      grind
    · simp
  have hE' : ∀ i, ((overlap g (n₁ + n₂)).G i ∩ up (orig Q)) \ up (orig D₀) =
      up (orig ({x ∈ Q | g.sec x = i} \ D₀)) := by
    intro i
    rw [hE]
    ext z
    rcases z with ⟨x, c⟩ | r
    · simp
      grind
    · simp
  have d1 := hdef hE (fun i => inter_subset_left) hpr
  have d2 := hdef hE' (fun i => sdiff_subset.trans inter_subset_left) hpr'
  -- the split of the strip in the large family
  have hJ1 : (g.A ∩ g.C).map (side false) = orig g.A ∩ orig g.C := map_inter _ _
  have hJ2 : (orig g.A ∩ orig g.C).map (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 (n₁ + n₂)) =
      (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C := map_inter _ _
  have hup : ∀ {X Y : Finset W}, X ⊆ Y → (up (orig X) : Finset (Regs W 𝒥 (n₁ + n₂))) ⊆ up (orig Y) :=
    fun h => map_subset_map.mpr (map_subset_map.mpr h)
  have hJQ' : (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C ⊆ up (orig Q) := by
    rw [← hJ2, ← hJ1]
    exact hup hJQ
  have hMC' : up (orig M) ⊆ (overlap g (n₁ + n₂)).C := hup hMC
  have r1 := (stripReference_lift_iff (R := Doubled S) (side false) (C := g.C) (M := M) (J := g.A ∩ g.C)
    (D₀ := D₀) (C' := orig g.C) (M' := orig M) (J' := orig g.A ∩ orig g.C) (D₀' := orig D₀)
    rfl rfl hJ1 rfl (map_subset_map.mpr hMC) (hJ1 ▸ map_subset_map.mpr (hJQ.trans hQM))).mpr hs
  have r2 := (stripReference_lift_iff (R := Fam S κ κ') Function.Embedding.inl (C := orig g.C) (M := orig M)
    (J := orig g.A ∩ orig g.C) (D₀ := orig D₀) (C' := (overlap g (n₁ + n₂)).C)
    (M' := up (orig M)) (J' := (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C)
    (D₀' := up (orig D₀)) rfl rfl hJ2 rfl hMC' (hJQ'.trans (hup hQM))).mpr r1
  have r3 := stripReference_mono r2 le_rfl (show Λ ≤ 2 * Λ by linarith) le_rfl
  have key : pressure (place g.A Km + place g.C Kc) - η₀ - η - (overlap g (n₁ + n₂)).cost ω -
      24 * (Λ₀ * (Λ₁ * √(2 * π₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * π₁')) + 2 * Λ * √ε +
        (2 * Λ) ^ 2 / √H₀) ≤ pressure (place g.A Kp + place g.C Kc) := by
    rw [← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Km Kc,
      ← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Kp Kc]
    refine pressure_le_of_fields_of_reference hF (M := up (orig M)) (Q := up (orig Q)) (D₀ := up (orig D₀))
      hMC' hJQ' (hup hQM) ?_ ?_ r3 hΛ₀ ?_ d1 d2
    · intro z hz
      rcases z with ⟨x, c⟩ | r
      · simp at hz
        have h3 := hQ x hz.1
        simp [Overlap.S, Overlap.E, overlap, hz.2]
        by_cases h4 : g.lev x ≤ 1
        · exact Or.inl h4
        · exact Or.inr ⟨by linarith, by linarith⟩
      · simp at hz
    · intro z hz
      rcases z with ⟨x, c⟩ | r
      · simp at hz ⊢
        exact ⟨hDQ (mem_sdiff.mpr ⟨hz.1.1, fun h => by simpa [hz.1.2] using hz.2 h⟩), hz.1.2⟩
      · simp at hz
    · exact (hsites Q).trans (margSub_gibbs_big Km Kc _).symm
  -- collect the errors
  have p1 : (0 : ℝ) < 2 ^ n₁ := by positivity
  have p2 : (1 : ℝ) ≤ 2 ^ n₂ := one_le_pow₀ (by norm_num)
  have hc₁ : (μ' + 4 * Λₛ + ε₁') / 2 ^ n₂ ≤ 4 * Λₛ / 2 ^ n₂ + (μ' + ε₁') := by
    have h1 : (μ' + ε₁') / 2 ^ n₂ ≤ μ' + ε₁' := div_le_self (by linarith) p2
    have h2 : (μ' + 4 * Λₛ + ε₁') / 2 ^ n₂ = 4 * Λₛ / 2 ^ n₂ + (μ' + ε₁') / 2 ^ n₂ := by ring
    linarith
  have k1 : (Fintype.card 𝒥 : ℝ) * (μ + (4 * Λ / 2 ^ (n₁ + n₂) +
      2 * (μ' + 4 * Λₛ + ε₁') / 2 ^ (n₁ + n₂ - n₁) + 2 * (μ + ε₁))) ≤
      Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) := by
    have h1 : 0 ≤ 4 * Λ / 2 ^ (n₁ + n₂) := by positivity
    have h2 : 0 ≤ 2 * (μ' + 4 * Λₛ + ε₁') / 2 ^ (n₁ + n₂ - n₁) := by positivity
    refine (mul_le_mul_of_nonneg_right h.sectors_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h3 : 4 * Λ / 2 ^ (n₁ + n₂) = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ := by rw [pow_add, div_div]
    have h4 : (4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ + 2 * (4 * Λₛ / 2 ^ n₂) := by ring
    have h5 : 2 * (μ' + 4 * Λₛ + ε₁') / 2 ^ (n₁ + n₂ - n₁) = 2 * ((μ' + 4 * Λₛ + ε₁') / 2 ^ n₂) := by
      rw [Nat.add_sub_cancel_left, mul_div_assoc]
    rw [h3, h4, h5]
    linarith
  have k2 : μ ≤ Λ₁ * μ := le_mul_of_one_le_left hμ0 hΛ₁
  have k3 : Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) + Λ₁ * μ =
      Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 448 * Λₛ ^ 3 * a + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * b + 2 * ε₁') := by
    rw [hμ, hμ']
    ring
  have k4 : (2 * Λ) ^ 2 / √H₀ = 4 * Λ ^ 2 / √H₀ := by ring
  rw [k4] at key
  linarith

end TwoNear

/-! ### The version from level gaps -/

namespace SeparationTwoNear
open Reg Separation SeparationTwoScale SeparationReference MarkovShields

/-- A bound with an additional term `c / 2 ^ m` for every `m` holds without this term. -/
theorem le_of_forall_two_pow {a b c : ℝ} (h : ∀ m : ℕ, a ≤ b + c / 2 ^ m) : a ≤ b := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (c / δ) (one_lt_two : (1 : ℝ) < 2)
  refine (h m).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hm
  linarith

/-- **The sum of all errors**, for errors at most one. The part of the sweep and the part of the strip are two
cases of `MarkovShields.two_scale_sum`. -/
theorem two_near_sum {n₁ n₂ : ℕ} {Λ Λ₀ Λₛ Λ₁ ε₀ ε₀' π₀ π₀' η' H : ℝ} (hₛ : 1 ≤ Λₛ) (hₛ' : Λₛ ≤ Λ)
    (h0 : 1 ≤ Λ₀) (h0' : Λ₀ ≤ Λ) (h1 : 1 ≤ Λ₁) (h1' : Λ₁ ≤ Λ) (e1 : 0 ≤ ε₀) (e1' : ε₀ ≤ 1) (e2 : 0 ≤ ε₀')
    (e2' : ε₀' ≤ 1) (p1 : 0 ≤ π₀) (p1' : π₀ ≤ 1) (p2 : 0 ≤ π₀') (p2' : π₀' ≤ 1) (hη : 0 ≤ η') (hH : 0 < H) :
    Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 448 * Λₛ ^ 3 * ε₀ ^ (1 / 6 : ℝ) +
        2 * (1000 * Λₛ ^ 2 * (1 + Real.log Λ) * ε₀ ^ (1 / 14000 : ℝ) +
          1000 * Λ ^ 3 * ε₀' ^ (1 / 14000 : ℝ))) +
      Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * (100 * Λ ^ 3 * ε₀' ^ (1 / 2000 : ℝ))) +
      24 * (η' + Λ₀ * (Λ₁ * √(2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * π₀ ^ (1 / 14000 : ℝ) +
          1000 * Λ ^ 3 * π₀' ^ (1 / 14000 : ℝ)))) ^ (1 / 4 : ℝ) +
        2 * Λ * √(Λ₁ * √(2 * (100 * Λ ^ 3 * π₀' ^ (1 / 2000 : ℝ)))) + 4 * Λ ^ 2 / √H) ≤
      16000 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
        Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + π₀' ^ (1 / 112000 : ℝ) + 1 / √H)) := by
  have hΛ : 1 ≤ Λ := hₛ.trans hₛ'
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have q1 := two_scale_sum (n₁ := n₁) (n₂ := n₂) hₛ hₛ' h1 h1' e1 (by linarith) e2 e2' le_rfl hH
  have q2 := fun m => two_scale_sum (n₁ := n₁) (n₂ := m) h0 h0' h1 h1' p1 (by linarith) p2 p2' hη hH
  -- the parts that are dropped
  obtain ⟨X, hX⟩ : ∃ X, X = Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λₛ) / 2 ^ n₂ + 448 * Λₛ ^ 3 * ε₀ ^ (1 / 6 : ℝ) +
      2 * (1000 * Λₛ ^ 2 * (1 + Real.log Λ) * ε₀ ^ (1 / 14000 : ℝ) +
        1000 * Λ ^ 3 * ε₀' ^ (1 / 14000 : ℝ))) +
      Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * (100 * Λ ^ 3 * ε₀' ^ (1 / 2000 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = η' + Λ₀ * (Λ₁ * √(2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) *
      π₀ ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * π₀' ^ (1 / 14000 : ℝ)))) ^ (1 / 4 : ℝ) +
      2 * Λ * √(Λ₁ * √(2 * (100 * Λ ^ 3 * π₀' ^ (1 / 2000 : ℝ)))) + 4 * Λ ^ 2 / √H := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have r1 : X ≤ 8000 * (Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
      Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
      Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H)) := by
    rw [← hX] at q1
    have h2 : 0 ≤ 0 + Λₛ * (Λ₁ * √(2 * (1000 * Λₛ ^ 2 * (1 + Real.log Λ) * ε₀ ^ (1 / 14000 : ℝ) +
        1000 * Λ ^ 3 * ε₀' ^ (1 / 14000 : ℝ)))) ^ (1 / 4 : ℝ) +
        2 * Λ * √(Λ₁ * √(2 * (100 * Λ ^ 3 * ε₀' ^ (1 / 2000 : ℝ)))) + 4 * Λ ^ 2 / √H := by positivity
    linarith
  have r2 : 42 * Y ≤ 8000 * (η' + Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) +
      Λ ^ 5 * (π₀' ^ (1 / 112000 : ℝ) + 1 / √H)) := by
    refine le_of_forall_two_pow (c := 8000 * (Λ₁ * (Λ / 2 ^ n₁ + Λ₀))) fun m => ?_
    have h2 := q2 m
    rw [← hY] at h2
    have h3 : 0 ≤ Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ m + 448 * Λ₀ ^ 3 * π₀ ^ (1 / 6 : ℝ) +
        2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * π₀ ^ (1 / 14000 : ℝ) +
          1000 * Λ ^ 3 * π₀' ^ (1 / 14000 : ℝ))) +
        Λ₁ * (1568 * Λ ^ 3 * π₀' ^ (1 / 6 : ℝ) + 2 * (100 * Λ ^ 3 * π₀' ^ (1 / 2000 : ℝ))) := by
      positivity
    have h4 : 8000 * (Λ₁ * (Λ / 2 ^ n₁ + Λ₀)) / 2 ^ m = 8000 * (Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ m)) := by
      ring
    rw [h4]
    linarith
  rw [← hX, ← hY]
  -- all terms on the right are nonnegative
  have z1 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) := by positivity
  have z2 : 0 ≤ Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by positivity
  have z3 : 0 ≤ Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) := by positivity
  have z4 : 0 ≤ Λ ^ 5 * ε₀' ^ (1 / 112000 : ℝ) := by positivity
  have z5 : 0 ≤ Λ ^ 5 * π₀' ^ (1 / 112000 : ℝ) := by positivity
  rw [mul_add (Λ ^ 5)] at r1 r2
  rw [mul_add (Λ ^ 5), mul_add (Λ ^ 5)]
  linarith

end SeparationTwoNear

section Gaps
open Reg Separation SeparationTwoScale SeparationReference MarkovShields
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ} {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
  {Nr Nr' D₀ Q M : Finset W} {η η₀ H₀ Λ Λ₀ Λₛ Λ₁ ε₀ ε₀' π₀ π₀' : ℝ}

/-- **The separation theorem with two near sets, from level gaps.** The sweep has the levels
`SweepLevels.twoGroups n₁ n₂` and a reference state completes the strip, as in
`pressure_le_of_gaps_twoGroups_of_reference`. There are two sets of sites near the ends of the sectors.

* The small set `Nr` of log dimension at most `Λₛ` belongs to the sweep. The Markov error `ε₀` is for
  regions with the level gap `1 / (3 n₂)`, and `ε₀'` is for the smaller one of the two level gaps and for
  regions without sites of `Nr`.
* The set `Nr'` of log dimension at most `Λ₀` belongs to the strip next to the overlap. Here the level gap
  is one. The Markov error is `π₀` for all regions, and `π₀'` for regions without sites of `Nr'`.

So the errors at the ends need two different accuracies: `ε₀` is compared with powers of `Λₛ`, and `π₀` with
powers of `Λ₀`. The sweep leaves the information `Λ₁ Λₛ / 2 ^ n₂`, which does not depend on `Λ₀`. All errors
are at most one. -/
theorem pressure_le_of_gaps_twoNear_of_reference (h : g.Comparison Kp Km Kc η η₀ H₀ Λ)
    (s1 : 1 ≤ Λₛ) (s2 : Λₛ ≤ Λ) (s3 : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λₛ)
    (s4 : ∀ x, Real.log (Fintype.card (S x)) ≤ Λₛ) (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ)
    (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁) (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hUV' : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀')
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap (1 / (3 * n₂)) N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀)
    (hM' : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → Disjoint N Nr →
      g.Gap (min (1 / (3 * n₁)) (1 / (3 * n₂))) N N' → bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀')
    (hε₀ : ε₀ ≤ 1) (hε₀' : ε₀' ≤ 1)
    (t1 : 1 ≤ Λ₀) (t2 : Λ₀ ≤ Λ) (t3 : ∑ x ∈ Nr', Real.log (Fintype.card (S x)) ≤ Λ₀)
    (t4 : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (hP : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap 1 N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ π₀)
    (hP' : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → Disjoint N Nr' → g.Gap 1 N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ π₀')
    (hπ₀ : 0 ≤ π₀) (hπ₁ : π₀ ≤ 1) (hπ₀' : 0 ≤ π₀') (hπ₁' : π₀' ≤ 1)
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q) (hQD : Q ∩ Nr' ⊆ D₀)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {ℓ : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
    {ℓM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Reg.Part S g.C) (Reg.Part S M) ℂ} {ε : ℝ}
    (hs : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      16000 * (2 * Λ * √ε + Λ₁ * ((Λ / 2 ^ n₁ + Λₛ) / 2 ^ n₂) +
        Λ₁ * Λₛ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * π₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + π₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤
      pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  -- the sweep, without a strip
  have hm : g.MarkovTwo (SweepLevels.twoGroups n₁ n₂) Kp Km Kc Nr ∅ ∅ (g.memory ∅) η η₀ H₀ Λ Λₛ Λ₁ ε₀ ε₀' :=
    .of_gaps h s1 s2 s3 s4 h5 h6 h7 (fun x hx => absurd hx (notMem_empty x)) (by simp)
      (one_div_three_mul_le n₂) ((min_le_right _ _).trans (one_div_three_mul_le n₂))
      (fun _ hk _ => SweepLevels.stepGap_twoGroups_second n₂ hk)
      (fun k _ => SweepLevels.stepGap_twoGroups n₁ n₂ k) hUV hUV' hM hM'
  obtain ⟨h0, h0'⟩ := hm.nonneg
  -- the privacy of the strip
  have hQ' : ∀ x ∈ Q, -1 ≤ g.lev x ∧ g.lev x ≤ 2 := fun x hx => ⟨Sectors.mem_C.mp (hMC (hQM hx)), hQ x hx⟩
  have hmem : ∀ (i : 𝒥) {j : ℕ}, j < 4 → g.memory Q i (j + 1) ⊆ g.block i (-10) 20 := by
    intro i j hj
    have h4 : (j : ℝ) + 1 ≤ 4 := by exact_mod_cast hj
    rw [Sectors.memory_succ]
    exact block_subset (by linarith) (by linarith)
  have hpriv := fun i => shielded₂_of_bufferInfo (N := g.memory Q i) (Nr := Nr') (D₀ := D₀)
    (isDensity_gibbs h) (fun j _ => (Sectors.memory_gap hQ' i j).1) t1 t2 t4 h.dim_le t3
    (fun j hj => hP i _ _ (Sectors.memory_gap hQ' i j).1 (hmem i hj) (Sectors.memory_gap hQ' i j).2)
    (fun j hj => hP' i _ _ (sdiff_subset.trans (Sectors.memory_gap hQ' i j).1) (hmem i hj) sdiff_disjoint
      ((Sectors.memory_gap hQ' i j).2.mono sdiff_subset))
    (by
      rw [g.memory_zero]
      exact (inter_subset_inter_right (filter_subset _ _)).trans hQD)
  have key := pressure_le_of_twoNear_of_reference hm.twoScale t1 (fun i => by
      have h1 := hpriv i
      rwa [g.memory_zero, g.memory_four] at h1)
    hMC hJQ hQM hDQ (fun x hx => (hQ x hx).trans (by norm_num)) hs (by positivity) (by positivity)
  have hsum := SeparationTwoNear.two_near_sum (n₁ := n₁) (n₂ := n₂) s1 s2 t1 t2 h5 h6 h0 hε₀ h0' hε₀' hπ₀
    hπ₁ hπ₀' hπ₁' (by positivity : 0 ≤ 2 * Λ * √ε) h.field_pos
  linarith

end Gaps

end GibbsDepth
