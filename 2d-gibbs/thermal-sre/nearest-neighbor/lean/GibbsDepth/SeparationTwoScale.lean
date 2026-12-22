import GibbsDepth.Separation
import GibbsDepth.StripByFields

/-!
# The separation theorem with two scales (Sections 14.3-14.6, the first ring)

Near the ends of the sectors the first ring is narrow. There the hypotheses on correlations hold only with
errors that are small compared with a shorter length. This file proves the separation theorem of
`GibbsDepth.Separation` with two error levels. The sites in `Nr` are near the ends. The errors `ε₀'` and `ε₁'`
for the other sites may be multiplied by powers of the size `Λ` of the whole system. The errors `ε₀` and `ε₁`
for all sites are multiplied only by powers of the log dimension `Λ₀` of the near sites and of the number `Λ₁`
of sectors.

## Main definitions and results

* `Sectors.TwoScale` are the hypotheses. The levels of the sweep are arbitrary up to their order, for
  instance `SweepLevels.twoGroups n₁ n₂`.
* `pressure_le_of_twoScale`: the comparison of the pressures with an error of at most `1600` times
  `η' + Λ₁ (Λ 2^{-n₁} + Λ₀) 2^{-n₂} + Λ₁ Λ₀³ (ε₀^{1/8} + ε₁^{1/8}) + Λ⁴ (ε₀'^{1/8} + ε₁'^{1/8} + H₀^{-1/8})`.
* `pressure_le_of_twoScale'`: the same with the errors in explicit form.

## The two groups of steps, Section 14.6

A sweep with `n` steps multiplies the information by `2⁻ⁿ`, and it starts from a multiple of `Λ`. Near the
ends there is no room for `log Λ` steps with belts that are wide enough. Hence there are two groups.

* In the first `n₁` steps only the far sites `P_R \ Nr` of the right belt are tested. The near sites between
  the belts are moved into the conditioner, and the hypotheses have the errors `ε₀'` and `ε₁'`. Undoing the
  extra conditioning costs `4 Λ₀` in every step. After this group the information is at most a multiple of
  `Λ 2^{-n₁} + Λ₀`.
* In the last `n₂` steps the belts are full, and the hypotheses have the errors `ε₀` and `ε₁`. The bound for
  the far sites is needed in this group as well: the paired information (153) is a sum over all sites between
  the belts, and only the near ones may see the error `ε₀`.

The last step is `pressure_le_of_fields_of_split`, with the split of `K_C` along a strip that stays away from
the near sites. `stripSplit_lift` carries these data over to the large family of registers.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace SeparationTwoScale
open Reg Registers Separation

/-! ### The split of the strip in a larger family of registers -/

section Split
variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type*}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] (φ : ι' ↪ ι)

/-- The data of `StripSplit` for a subfamily of registers give those for the larger family. -/
theorem stripSplit_lift {C M C₁ J D₀ : Finset ι'} {C' M' C₁' J' D₀' : Finset ι} (hC : C.map φ = C')
    (hM : M.map φ = M') (hC₁ : C₁.map φ = C₁') (hJ : J.map φ = J') (hD : D₀.map φ = D₀') {h1 : M ⊆ C}
    {h2 : C₁ ⊆ C} {h3 : J ⊆ M} (h1' : M' ⊆ C') (h2' : C₁' ⊆ C') (h3' : J' ⊆ M')
    {Kc : Matrix (Reg.Part (fun j => R (φ j)) C) (Reg.Part (fun j => R (φ j)) C) ℂ}
    {KM : Matrix (Reg.Part (fun j => R (φ j)) M) (Reg.Part (fun j => R (φ j)) M) ℂ}
    {K' : Matrix (Reg.Part (fun j => R (φ j)) C₁) (Reg.Part (fun j => R (φ j)) C₁) ℂ} {η' H₀ Λ Λ₀ : ℝ}
    (h : StripSplit h1 h2 h3 D₀ Kc KM K' η' H₀ Λ Λ₀) :
    StripSplit (R := R) h1' h2' h3' D₀' (lift φ hC Kc) (lift φ hM KM) (lift φ hC₁ K') η' H₀ Λ Λ₀ where
  cover := by
    rw [← hC, ← hM, ← hC₁, ← map_union]
    exact map_subset_map.mpr h.cover
  avoid := by
    rw [← hM, ← hC₁, ← hJ, ← hD, ← map_union, ← map_inter]
    exact (disjoint_map φ).mpr h.avoid
  herm := lift_isHermitian φ hM h.herm
  herm' := lift_isHermitian φ hC₁ h.herm'
  split := by rw [h.split, lift_add, lift_placeSub φ hM hC h1 h1', lift_placeSub φ hC₁ hC h2 h2']
  joint P hP hn := by
    have k1 := h.joint (unlift φ hJ P) (unlift_isHermitian φ hJ hP) ((norm_unlift φ hJ P).le.trans hn)
    have k2 := compatiblePressure_lift (R := R) φ hM hC₁ k1
    rwa [lift_sub, lift_placeSub φ hJ hM h3 h3', lift_unlift] at k2
  local_ := by
    obtain ⟨Kf, k1, k2, k3⟩ := h.local_
    have hS : (M \ D₀).map φ = M' \ D₀' := by rw [map_sdiff, hM, hD]
    refine ⟨lift φ hS Kf, lift_isHermitian φ hS k1, (norm_lift φ hS Kf).le.trans k2, ?_⟩
    rw [← lift_placeSub φ hS hM sdiff_subset, ← lift_sub, norm_lift]
    exact k3
  norm_le := (norm_lift φ hM KM).le.trans h.norm_le
  norm_le' := (norm_lift φ hC₁ K').le.trans h.norm_le'
  dim_le := by
    subst hC
    rw [sum_map]
    exact h.dim_le
  dim_near_le := by
    subst hD
    rw [sum_map]
    exact h.dim_near_le

omit [Fintype ι'] [DecidableEq ι'] in
/-- A larger bound for the total size. -/
theorem stripSplit_mono {C M C₁ J D₀ : Finset ι} {h1 : M ⊆ C} {h2 : C₁ ⊆ C} {h3 : J ⊆ M}
    {Kc : Matrix (Reg.Part R C) (Reg.Part R C) ℂ} {KM : Matrix (Reg.Part R M) (Reg.Part R M) ℂ}
    {K' : Matrix (Reg.Part R C₁) (Reg.Part R C₁) ℂ} {η' H₀ Λ Λ' Λ₀ : ℝ}
    (h : StripSplit h1 h2 h3 D₀ Kc KM K' η' H₀ Λ Λ₀) (hΛ : Λ ≤ Λ') :
    StripSplit h1 h2 h3 D₀ Kc KM K' η' H₀ Λ' Λ₀ :=
  { h with
    local_ := by
      obtain ⟨Kf, k1, k2, k3⟩ := h.local_
      exact ⟨Kf, k1, k2.trans hΛ, k3⟩
    norm_le := h.norm_le.trans hΛ
    norm_le' := h.norm_le'.trans hΛ
    dim_le := h.dim_le.trans hΛ }

end Split

end SeparationTwoScale

namespace Sectors
open Reg
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The hypotheses of the separation theorem with two scales**, for a sweep with `n₁` steps with shortened
belts and `n₂` steps with full belts, Section 14.6. The sites in `Nr` are near the ends of the sectors. The
bounds `ε₀'` and `ε₁'` for the other sites are compared with powers of the size `Λ` of the whole system. The
bounds `ε₀` and `ε₁` for all sites are compared only with powers of the log dimension `Λ₀` of the near sites
and of the number `Λ₁` of sectors. The set `Q` is the accessible part `J T_g` of the strip next to the
overlap, and `D₀` contains the sites near the ends, as in `StripSplit`. -/
structure TwoScale {n₁ n₂ : ℕ} (g : Sectors W 𝒥) (v : SweepLevels (n₁ + n₂))
    (Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ) (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ)
    (Nr D₀ Q : Finset W) (η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁' : ℝ) : Prop
    extends g.Comparison Kp Km Kc η η₀ H₀ Λ where
  near_one : 1 ≤ Λ₀
  near_size : Λ₀ ≤ Λ
  /-- The log dimension of the near sites. -/
  near_dim : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀
  /-- The log dimension of a single site. -/
  site_dim : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀
  sectors_one : 1 ≤ Λ₁
  sectors_size : Λ₁ ≤ Λ
  /-- The number of sectors. -/
  sectors_le : (Fintype.card 𝒥 : ℝ) ≤ Λ₁
  /-- `I(U : V | J)` for the whole overlap. -/
  markov_overlap : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀
  /-- The part of the far sites. The near sites of `V` are in the conditioner. -/
  markov_overlap_far : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀'
  /-- The Markov bound for the copies: the inside is `|v / H| ≤ 6`, the belts end at `|v / H| = 10`. -/
  markov_copies : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-10) 10) ≤ ε₀
  markov_copies_far : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6 \ Nr) (g.block i (-10) 10) ≤ ε₀'
  /-- The Markov bound with full belts, only for the steps of the second group. -/
  markov_full : ∀ i, ∀ k, n₁ ≤ k → k < n₁ + n₂ → bufferInfo (g.gibbs Km Kc)
    (g.block i (v.p₁ k) (v.q₀ k)) (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀
  /-- The Markov bound for the far sites between the belts, for all steps. The conditioner consists of the
  belts and of the near sites between them. -/
  markov_far : ∀ i, ∀ k < n₁ + n₂, bufferInfo (g.gibbs Km Kc)
    (g.block i (v.p₁ k) (v.q₀ k) \ Nr) (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀'
  /-- A measurement of the copies of the sites with `|v / H| ≤ 6` protects `Rᵢ = Jᵢ T_{g,i}` up to `ε₁`, and
  `Rᵢ \ D₀` up to `ε₁'`. -/
  privacy : ∀ i, Shielded₂ (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-6) 6)ᶜ {x ∈ Q | g.sec x = i}
    ({x ∈ Q | g.sec x = i} \ D₀) ε₁ ε₁'
  /-- In the second group a measurement of the copies of the strip that is removed on the right protects
  `P_R`. -/
  detector_full : ∀ i, ∀ k, n₁ ≤ k → k < n₁ + n₂ → Shielded (g.gibbs Km Kc) (g.rim i (v.b (k + 1)) (v.b k))
    (g.rim i (v.b (k + 1)) (v.b k))ᶜ (g.rim i (v.q₀ k) (v.q₁ k)) ε₁
  /-- In the first group such a measurement protects the far sites of `P_R`. -/
  detector_far : ∀ i, ∀ k < n₁, Shielded (g.gibbs Km Kc) (g.rim i (v.b (k + 1)) (v.b k))
    (g.rim i (v.b (k + 1)) (v.b k))ᶜ (g.rim i (v.q₀ k) (v.q₁ k) \ Nr) ε₁'

end Sectors

section Theorem2
open Reg Separation SeparationTwoScale
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ Q M C₁ : Finset W}
  {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁' η' : ℝ}

/-- The separation theorem with two scales, with the errors in explicit form. -/
theorem pressure_le_of_twoScale' (h : g.TwoScale v Kp Km Kc Nr D₀ Q η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁')
    (hMC : M ⊆ g.C) (hC₁ : C₁ ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {KM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ}
    {K' : Matrix (Reg.Part S C₁) (Reg.Part S C₁) ℂ}
    (hs : StripSplit hMC hC₁ (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) (hε₁ : 0 ≤ ε₁) (hε₁' : 0 ≤ ε₁') :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      (Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * ε₀ ^ (1 / 6 : ℝ) + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * ε₁') +
        42 * (η' + Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * ε₁')) +
          4 * Λ ^ 2 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity (g.gibbs Km Kc) := isDensity_gibbsState hK
  -- the paired information
  have hpair : ∀ {N N' : Finset W} {a b : ℝ}, N ⊆ N' → bufferInfo (g.gibbs Km Kc) N N' ≤ a →
      bufferInfo (g.gibbs Km Kc) (N \ Nr) N' ≤ b →
      cmi (canonical (g.gibbs Km Kc)) (both N) (both N'ᶜ) (orig (N' \ N)) ≤
        112 * Λ₀ ^ 3 * a ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * b ^ (1 / 6 : ℝ) := fun hN h1 h2 =>
    cmi_canonical_buffer_le' hσd hN hΛ₀ h.near_size h.site_dim h.dim_le h.near_dim h1 h2
  have hVC : g.V ⊆ g.C := fun x hx => by simp at hx ⊢; linarith
  have hε₀ : 0 ≤ ε₀ := (bufferInfo_nonneg hσd hVC).trans h.markov_overlap
  have hε₀' : 0 ≤ ε₀' := (bufferInfo_nonneg hσd (sdiff_subset.trans hVC)).trans h.markov_overlap_far
  set a := ε₀ ^ (1 / 6 : ℝ) with ha
  set b := ε₀' ^ (1 / 6 : ℝ) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hε₀ _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hε₀' _
  set μ := 112 * Λ₀ ^ 3 * a + 224 * Λ ^ 3 * b with hμ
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
    (c₁ := μ' + 4 * Λ₀ + ε₁') (c₂ := μ + ε₁) (e := fun k => if k < n₁ then μ' else μ)
    (e' := fun k => if k < n₁ then ε₁' else ε₁) (l := fun k => if k < n₁ then Λ₀ else 0) (n₁ := n₁)
    h.toComparison rfl (Nat.le_add_right _ _) hY (fun i => sdiff_subset.trans (hY i)) h.privacy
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
        have h2 : Λ₀ ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (by linarith) h.near_size 3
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
  have hC₁' : up (orig C₁) ⊆ (overlap g (n₁ + n₂)).C := hup hC₁
  have r1 := stripSplit_lift (R := Doubled S) (side false) (C := g.C) (M := M) (C₁ := C₁) (J := g.A ∩ g.C)
    (D₀ := D₀) (C' := orig g.C) (M' := orig M) (C₁' := orig C₁) (J' := orig g.A ∩ orig g.C) (D₀' := orig D₀)
    rfl rfl rfl hJ1 rfl (map_subset_map.mpr hMC) (map_subset_map.mpr hC₁)
    (hJ1 ▸ map_subset_map.mpr (hJQ.trans hQM)) hs
  have r2 := stripSplit_lift (R := Fam S κ κ') Function.Embedding.inl (C := orig g.C) (M := orig M)
    (C₁ := orig C₁) (J := orig g.A ∩ orig g.C) (D₀ := orig D₀) (C' := (overlap g (n₁ + n₂)).C)
    (M' := up (orig M)) (C₁' := up (orig C₁)) (J' := (overlap g (n₁ + n₂)).A ∩ (overlap g (n₁ + n₂)).C)
    (D₀' := up (orig D₀)) rfl rfl rfl hJ2 rfl hMC' hC₁' (hJQ'.trans (hup hQM)) r1
  have r3 := stripSplit_mono r2 (show Λ ≤ 2 * Λ by linarith)
  have key : pressure (place g.A Km + place g.C Kc) - η₀ - η - (overlap g (n₁ + n₂)).cost ω -
      42 * (η' + Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) + 2 * Λ * √(Λ₁ * √(2 * ε₁')) +
        (2 * Λ) ^ 2 / √H₀) ≤ pressure (place g.A Kp + place g.C Kc) := by
    rw [← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Km Kc,
      ← pressure_big (κ := κ) (κ' := κ') (n := n₁ + n₂) Kp Kc]
    refine pressure_le_of_fields_of_split hF (M := up (orig M)) (C' := up (orig C₁))
      (Q := up (orig Q)) (D₀ := up (orig D₀)) hMC' hC₁' hJQ' (hup hQM) ?_ ?_ r3 hΛ₀ ?_ d1 d2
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
  have hc₁ : (μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂ ≤ 4 * Λ₀ / 2 ^ n₂ + (μ' + ε₁') := by
    have h1 : (μ' + ε₁') / 2 ^ n₂ ≤ μ' + ε₁' := div_le_self (by linarith) p2
    have h2 : (μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂ = 4 * Λ₀ / 2 ^ n₂ + (μ' + ε₁') / 2 ^ n₂ := by ring
    linarith
  have k1 : (Fintype.card 𝒥 : ℝ) * (μ + (4 * Λ / 2 ^ (n₁ + n₂) +
      2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) + 2 * (μ + ε₁))) ≤
      Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) := by
    have h1 : 0 ≤ 4 * Λ / 2 ^ (n₁ + n₂) := by positivity
    have h2 : 0 ≤ 2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) := by positivity
    refine (mul_le_mul_of_nonneg_right h.sectors_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h3 : 4 * Λ / 2 ^ (n₁ + n₂) = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ := by rw [pow_add, div_div]
    have h4 : (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ = 4 * Λ / 2 ^ n₁ / 2 ^ n₂ + 2 * (4 * Λ₀ / 2 ^ n₂) := by ring
    have h5 : 2 * (μ' + 4 * Λ₀ + ε₁') / 2 ^ (n₁ + n₂ - n₁) = 2 * ((μ' + 4 * Λ₀ + ε₁') / 2 ^ n₂) := by
      rw [Nat.add_sub_cancel_left, mul_div_assoc]
    rw [h3, h4, h5]
    linarith
  have k2 : μ ≤ Λ₁ * μ := le_mul_of_one_le_left hμ0 hΛ₁
  have k3 : Λ₁ * (3 * μ + (4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 2 * (μ' + ε₁') + 2 * ε₁) + Λ₁ * μ =
      Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * a + 2 * ε₁) +
        Λ₁ * (1568 * Λ ^ 3 * b + 2 * ε₁') := by
    rw [hμ, hμ']
    ring
  have k4 : (2 * Λ) ^ 2 / √H₀ = 4 * Λ ^ 2 / √H₀ := by ring
  rw [k4] at key
  linarith

end Theorem2

section Theorem2
open Reg Separation SeparationTwoScale
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ Q M C₁ : Finset W}
  {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁' η' : ℝ}

/-- `√(a √(2 e))` is at most a multiple of `a e^{1/4}`. -/
theorem SeparationTwoScale.sqrt_defect_le {a e : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e) :
    √(a * √(2 * e)) ≤ 6 / 5 * (a * e ^ (1 / 4 : ℝ)) := by
  rw [← FieldsToPressure.sqrt_sqrt_eq e he]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have e2 : √(2 * e) = √2 * √e := Real.sqrt_mul zero_le_two _
  have e3 : √√e ^ 2 = √e := Real.sq_sqrt (Real.sqrt_nonneg _)
  have e4 : √2 ≤ 36 / 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [mul_pow, mul_pow, e3, e2]
  have h5 : a ≤ a ^ 2 := by nlinarith
  have h6 := Real.sqrt_nonneg e
  calc a * (√2 * √e) ≤ a ^ 2 * (36 / 25 * √e) := by gcongr
    _ = _ := by ring

/-- The fourth root of `a √(2 e)` is at most a multiple of `a e^{1/8}`. -/
theorem SeparationTwoScale.rpow_defect_le {a e : ℝ} (ha : 1 ≤ a) (he : 0 ≤ e) :
    (a * √(2 * e)) ^ (1 / 4 : ℝ) ≤ 6 / 5 * (a * e ^ (1 / 8 : ℝ)) := by
  have h0 : 0 ≤ a * √(2 * e) := by positivity
  have e1 := (FieldsToPressure.sqrt_sqrt_eq _ h0).symm
  have e2 : e ^ (1 / 8 : ℝ) = √(e ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he]; norm_num
  have h1 : 0 ≤ e ^ (1 / 4 : ℝ) := Real.rpow_nonneg he _
  rw [e1, e2]
  refine (Real.sqrt_le_sqrt (sqrt_defect_le ha he)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, mul_pow, Real.sq_sqrt h1]
  have h5 : a ≤ a ^ 2 := by nlinarith
  have h6 : a * e ^ (1 / 4 : ℝ) ≤ a ^ 2 * e ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h5 h1
  have h7 : 0 ≤ a ^ 2 * e ^ (1 / 4 : ℝ) := by positivity
  linarith

/-- **The separation theorem with two scales.** Powers of the size `Λ` of the whole system multiply only the
errors `ε₀'` and `ε₁'` for the sites away from the ends, and the inverse of the bound `H₀` for the fields. The
errors `ε₀` and `ε₁` for all sites are multiplied only by powers of the log dimension `Λ₀` of the near sites
and of the number `Λ₁` of sectors. The first group of `n₁` steps reduces the information from `Λ` to `Λ₀`, and
the second group of `n₂` steps reduces it further. -/
theorem pressure_le_of_twoScale (h : g.TwoScale v Kp Km Kc Nr D₀ Q η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' ε₁ ε₁')
    (hMC : M ⊆ g.C) (hC₁ : C₁ ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {KM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ}
    {K' : Matrix (Reg.Part S C₁) (Reg.Part S C₁) ℂ}
    (hs : StripSplit hMC hC₁ (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) (hε₀ : ε₀ ≤ 1) (hε₁ : 0 ≤ ε₁)
    (hε₁1 : ε₁ ≤ 1) (hε₁' : 0 ≤ ε₁') :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      1600 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) + Λ₁ * Λ₀ ^ 3 * (ε₀ ^ (1 / 8 : ℝ) + ε₁ ^ (1 / 8 : ℝ)) +
        Λ ^ 4 * (ε₀' ^ (1 / 8 : ℝ) + ε₁' ^ (1 / 8 : ℝ) + H₀ ^ (-(1 / 8) : ℝ))) ≤
          pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hσd : IsDensity (g.gibbs Km Kc) :=
    isDensity_gibbsState ((isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm))
  have hVC : g.V ⊆ g.C := fun x hx => by simp at hx ⊢; linarith
  have hε₀0 : 0 ≤ ε₀ := (bufferInfo_nonneg hσd hVC).trans h.markov_overlap
  have hε₀0' : 0 ≤ ε₀' := (bufferInfo_nonneg hσd (sdiff_subset.trans hVC)).trans h.markov_overlap_far
  have hη' : 0 ≤ η' := by
    have h1 := hs.joint 0 isHermitian_zero (by simpa using h.field_pos.le)
    rw [map_zero, sub_zero] at h1
    exact FieldsToPressure.joint_loss_nonneg hs.herm hs.herm' h1
  have a0 : 0 ≤ ε₀ ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε₀0 _
  have a1 : 0 ≤ ε₁ ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε₁ _
  have a2 : 0 ≤ ε₀' ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε₀0' _
  have a3 : 0 ≤ ε₁' ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε₁' _
  have a4 : 0 ≤ H₀ ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg h.field_pos.le _
  have p1 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) := by positivity
  have p2 : 0 ≤ Λ₁ * Λ₀ ^ 3 := by positivity
  have p3 : (1 : ℝ) ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have p4 : Λ ≤ Λ ^ 4 := by nlinarith
  have p5 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have p6 : 1 ≤ Λ₀ ^ 3 := one_le_pow₀ hΛ₀
  have p7 : Λ₀ ≤ Λ₀ ^ 3 := by nlinarith [sq_nonneg (Λ₀ - 1), sq_nonneg Λ₀]
  by_cases hc : ε₀' ≤ 1 ∧ ε₁' ≤ 1 ∧ 1 ≤ H₀
  · obtain ⟨h1, h2, h3⟩ := hc
    have key := pressure_le_of_twoScale' h hMC hC₁ hJQ hQM hDQ hQ hs hε₁ hε₁'
    -- the information
    have c1 : Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂) ≤ 8 * (Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂)) := by
      have e : 8 * (Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂)) =
          Λ₁ * ((8 * (Λ / 2 ^ n₁) + 8 * Λ₀) / 2 ^ n₂) := by ring
      rw [e, mul_div_assoc]
      have : 0 ≤ Λ / 2 ^ n₁ := by positivity
      gcongr
      norm_num
    have b1 : ε₀ ^ (1 / 6 : ℝ) ≤ ε₀ ^ (1 / 8 : ℝ) :=
      rpow_le_rpow_of_le_one hε₀0 hε₀ (by norm_num) (by norm_num)
    have b2 : ε₁ ≤ ε₁ ^ (1 / 8 : ℝ) := by
      simpa using rpow_le_rpow_of_le_one hε₁ hε₁1 (b := 1 / 8) (a := 1) (by norm_num) (by norm_num)
    have b3 : ε₀' ^ (1 / 6 : ℝ) ≤ ε₀' ^ (1 / 8 : ℝ) :=
      rpow_le_rpow_of_le_one hε₀0' h1 (by norm_num) (by norm_num)
    have b4 : ε₁' ≤ ε₁' ^ (1 / 8 : ℝ) := by
      simpa using rpow_le_rpow_of_le_one hε₁' h2 (b := 1 / 8) (a := 1) (by norm_num) (by norm_num)
    have b5 : ε₁' ^ (1 / 4 : ℝ) ≤ ε₁' ^ (1 / 8 : ℝ) :=
      rpow_le_rpow_of_le_one hε₁' h2 (by norm_num) (by norm_num)
    have b6 : 1 / √H₀ ≤ H₀ ^ (-(1 / 8) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h.field_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
    have c2 : Λ₁ * (448 * Λ₀ ^ 3 * ε₀ ^ (1 / 6 : ℝ)) ≤ 448 * (Λ₁ * Λ₀ ^ 3 * ε₀ ^ (1 / 8 : ℝ)) := by
      have e : 448 * (Λ₁ * Λ₀ ^ 3 * ε₀ ^ (1 / 8 : ℝ)) = Λ₁ * (448 * Λ₀ ^ 3 * ε₀ ^ (1 / 8 : ℝ)) := by ring
      rw [e]
      gcongr
    have c3 : Λ₁ * (2 * ε₁) ≤ 2 * (Λ₁ * Λ₀ ^ 3 * ε₁ ^ (1 / 8 : ℝ)) := by
      calc Λ₁ * (2 * ε₁) = 2 * (Λ₁ * 1 * ε₁) := by ring
        _ ≤ 2 * (Λ₁ * Λ₀ ^ 3 * ε₁ ^ (1 / 8 : ℝ)) := by gcongr
    have c4 : Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) ≤ 6 / 5 * (Λ₁ * Λ₀ ^ 3 * ε₁ ^ (1 / 8 : ℝ)) := by
      calc Λ₀ * (Λ₁ * √(2 * ε₁)) ^ (1 / 4 : ℝ) ≤ Λ₀ ^ 3 * (6 / 5 * (Λ₁ * ε₁ ^ (1 / 8 : ℝ))) := by
            gcongr
            exact rpow_defect_le hΛ₁ hε₁
        _ = _ := by ring
    have q1 : Λ₁ * Λ ^ 3 ≤ Λ ^ 4 := by
      calc Λ₁ * Λ ^ 3 ≤ Λ * Λ ^ 3 := by gcongr; exact h.sectors_size
        _ = Λ ^ 4 := by ring
    have c5 : Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ)) ≤ 1568 * (Λ ^ 4 * ε₀' ^ (1 / 8 : ℝ)) := by
      calc Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ)) = 1568 * (Λ₁ * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have c6 : Λ₁ * (2 * ε₁') ≤ 2 * (Λ ^ 4 * ε₁' ^ (1 / 8 : ℝ)) := by
      calc Λ₁ * (2 * ε₁') = 2 * (Λ₁ * ε₁') := by ring
        _ ≤ _ := by gcongr; exact h.sectors_size.trans p4
    have c7 : 2 * Λ * √(Λ₁ * √(2 * ε₁')) ≤ 12 / 5 * (Λ ^ 4 * ε₁' ^ (1 / 8 : ℝ)) := by
      calc 2 * Λ * √(Λ₁ * √(2 * ε₁')) ≤ 2 * Λ * (6 / 5 * (Λ₁ * ε₁' ^ (1 / 4 : ℝ))) := by
            gcongr
            exact sqrt_defect_le hΛ₁ hε₁'
        _ = 12 / 5 * (Λ * Λ₁ * ε₁' ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 12 / 5 * (Λ ^ 4 * ε₁' ^ (1 / 8 : ℝ)) := by
            gcongr
            calc Λ * Λ₁ ≤ Λ * Λ := by gcongr; exact h.sectors_size
              _ = Λ ^ 2 := by ring
              _ ≤ Λ ^ 4 := p5
    have c8 : 4 * Λ ^ 2 / √H₀ ≤ 4 * (Λ ^ 4 * H₀ ^ (-(1 / 8) : ℝ)) := by
      calc 4 * Λ ^ 2 / √H₀ = 4 * (Λ ^ 2 * (1 / √H₀)) := by ring
        _ ≤ _ := by gcongr
    have r1 : 0 ≤ Λ₁ * Λ₀ ^ 3 * ε₀ ^ (1 / 8 : ℝ) := by positivity
    have r2 : 0 ≤ Λ₁ * Λ₀ ^ 3 * ε₁ ^ (1 / 8 : ℝ) := by positivity
    have r3 : 0 ≤ Λ ^ 4 * ε₀' ^ (1 / 8 : ℝ) := by positivity
    have r4 : 0 ≤ Λ ^ 4 * ε₁' ^ (1 / 8 : ℝ) := by positivity
    have r5 : 0 ≤ Λ ^ 4 * H₀ ^ (-(1 / 8) : ℝ) := by positivity
    have s1 : Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * ε₀ ^ (1 / 6 : ℝ) + 2 * ε₁) =
        Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂) + Λ₁ * (448 * Λ₀ ^ 3 * ε₀ ^ (1 / 6 : ℝ)) +
          Λ₁ * (2 * ε₁) := by ring
    have s2 : Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ) + 2 * ε₁') =
        Λ₁ * (1568 * Λ ^ 3 * ε₀' ^ (1 / 6 : ℝ)) + Λ₁ * (2 * ε₁') := by ring
    rw [s1, s2] at key
    linarith
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ ε₀' ^ (1 / 8 : ℝ) + ε₁' ^ (1 / 8 : ℝ) + H₀ ^ (-(1 / 8) : ℝ) := by
      by_cases h1 : ε₀' ≤ 1
      · by_cases h2 : ε₁' ≤ 1
        · have h3 : H₀ < 1 := not_le.mp fun h3 => hc ⟨h1, h2, h3⟩
          have : 1 ≤ H₀ ^ (-(1 / 8) : ℝ) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.field_pos h3.le (by norm_num)
          linarith
        · have : 1 ≤ ε₁' ^ (1 / 8 : ℝ) := Real.one_le_rpow (not_le.mp h2).le (by norm_num)
          linarith
      · have : 1 ≤ ε₀' ^ (1 / 8 : ℝ) := Real.one_le_rpow (not_le.mp h1).le (by norm_num)
        linarith
    have b2 : Λ ≤ Λ ^ 4 * (ε₀' ^ (1 / 8 : ℝ) + ε₁' ^ (1 / 8 : ℝ) + H₀ ^ (-(1 / 8) : ℝ)) :=
      p4.trans (le_mul_of_one_le_right (by positivity) b1)
    have b3 : 0 ≤ Λ₁ * Λ₀ ^ 3 * (ε₀ ^ (1 / 8 : ℝ) + ε₁ ^ (1 / 8 : ℝ)) := by positivity
    linarith

end Theorem2

end GibbsDepth
