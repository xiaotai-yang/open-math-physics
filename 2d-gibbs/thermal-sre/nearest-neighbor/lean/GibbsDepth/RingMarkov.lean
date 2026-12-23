import GibbsDepth.SeparationReference
import GibbsDepth.CorridorPressure
import GibbsDepth.Trials
import GibbsDepth.DiskGeometry

/-!
# The comparison of pressures for a ring with fixed openings (Sections 14.3-14.6)

A disk contains a ring with openings (`GibbsDepth.RingGeometry`). At every mark one candidate has been
selected by the trials of Section 14.2. This file compares the pressures of two Hamiltonians for a fixed
choice `σ` of the openings. The Hamiltonians differ only far outside of the ring. If their pressures are
ordered after the ring has been opened, with arbitrary separate fields on the arcs, then they are ordered.
The sum over the choices `σ` and the choice of all parameters are in `GibbsDepth.RingPressure`.

## The levels

The separation theorem needs levels and sectors on the occupied sites. Near the ring the level is `v / H`,
as in Eq. (348), and the sectors are the arcs. The Hamiltonian also contains the additions of the failed
squares. They are not ordinary, and the reference state of Section 12.5 is only available for ordinary
terms. So the sites deep inside form **one further sector**, where the level is `60 - v / hmax`:

* `RingData.slev`: the minimum of `v / H` and of `RingData.innerLev = 60 - v / hmax`.
* `RingData.ssec`: the arc, or the inner sector where the second function is smaller.

The sites of level less than `-1` are the outside of the ring and the sites with `v > 61 hmax`. The latter
contain the failed squares (`v_ge_of_failed`) and the rooms for the copies (`v_ge_of_room`). The remaining
sites form an annulus with ordinary terms only. The field on the inner sector and the terms deep inside are
common to both Hamiltonians, and they do not interact with the outside. So they drop out of the comparison
for the separate fields, which becomes the one for the opened Hamiltonians.

## Main results

* `RingMarkov.pressure_add_of_disjoint`: the pressure of a sum of operators on disjoint sets of sites.
* `HeightTerms`, `HeightTerms.pressure_le`: the separation theorem for terms with levels and with a height
  that controls the distances. The Markov bounds are computed from the heights, see
  `RingMarkov.markovError`.
* `RingData.overlap_dist`, `RingData.sector_dist`: the distances for the levels `slev` and the sectors
  `ssec`.
* `HasReference`: reference states for the ordinary Hamiltonians of an interaction. This is a hypothesis
  here.
* `RingTerms`: the terms that remain after the successes, on the occupied sites.
* `RingTerms.fields_of_opened`: the comparison for the replacements of Eq. (320) follows from the one for
  the opened Hamiltonians of `GibbsDepth.DiskGeometry` with fields on the sets `RingData.fld σ a`.
* `RingTerms.pressure_le`: the comparison for a fixed choice of the openings, with explicit errors.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

namespace RingMarkov
open Reg

/-! ### Operators on disjoint sets of sites -/

section Disjoint
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V} {A B : Op V q}

omit [NeZero q] in
/-- The exponential of an operator on `Z` acts on `Z`. -/
theorem supportedOn_exp (hA : SupportedOn Z A) : SupportedOn Z (NormedSpace.exp A) := by
  obtain ⟨M, rfl⟩ := hA.exists_embed
  rw [← embed_exp]
  exact supportedOn_embed Z _

omit [NeZero q] in
/-- The normalized trace of a product of operators on disjoint sets. -/
theorem trace_mul_of_disjoint (hA : SupportedOn Z A) (hB : SupportedOn Zᶜ B) :
    (A * B).trace = ((q : ℂ) ^ Fintype.card V)⁻¹ * A.trace * B.trace := by
  have h1 : expect Zᶜ B = (((q : ℂ) ^ Fintype.card V)⁻¹ * B.trace) • 1 := by
    have h2 : expect Z B = B := expect_eq_self hB
    conv_lhs => rw [← h2, expect_expect, union_comm, union_compl, expect_univ]
  have h3 : (A * B).trace = (A * expect Zᶜ B).trace := by
    conv_lhs => rw [← expect_compl_eq_self hA]
    exact trace_expect_mul Zᶜ A B
  rw [h3, h1, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  ring

/-- **The pressure of a sum of operators on disjoint sets of sites.** -/
theorem pressure_add_of_disjoint (hA : A.IsHermitian) (hB : B.IsHermitian) (sA : SupportedOn Z A)
    (sB : SupportedOn Zᶜ B) :
    Reg.pressure (A + B) = Reg.pressure A + Reg.pressure B - Fintype.card V * Real.log q := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : Commute (-A) (-B) :=
    (EvoAux.commute_of_disjoint sA sB disjoint_compl_right).neg_left.neg_right
  have h1 : (NormedSpace.exp (-(A + B))).trace = (((((q : ℝ) ^ Fintype.card V)⁻¹ *
      partFn A * partFn B : ℝ)) : ℂ) := by
    rw [neg_add, Matrix.exp_add_of_commute _ _ hc, trace_mul_of_disjoint (supportedOn_exp sA.neg)
      (supportedOn_exp sB.neg), Trials.trace_exp_neg hA, Trials.trace_exp_neg hB]
    push_cast
    ring
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  have pA := Trials.partFn_pos hA
  have pB := Trials.partFn_pos hB
  have hp : (0 : ℝ) < ((q : ℝ) ^ Fintype.card V)⁻¹ := by positivity
  rw [Reg.pressure, h1, Complex.ofReal_re, Real.log_mul (mul_pos hp pA).ne' pB.ne',
    Real.log_mul hp.ne' pA.ne', Real.log_inv, Real.log_pow]
  change _ + Reg.pressure A + Reg.pressure B = _
  ring

/-- A common operator on other sites does not change a comparison of pressures. -/
theorem pressure_add_le_iff {A₁ A₂ : Op V q} (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian)
    (hB : B.IsHermitian) (s₁ : SupportedOn Z A₁) (s₂ : SupportedOn Z A₂) (sB : SupportedOn Zᶜ B) {η : ℝ} :
    Reg.pressure (A₁ + B) - η ≤ Reg.pressure (A₂ + B) ↔ Reg.pressure A₁ - η ≤ Reg.pressure A₂ := by
  rw [pressure_add_of_disjoint h₁ hB s₁ sB, pressure_add_of_disjoint h₂ hB s₂ sB]
  constructor <;> intro h <;> linarith

end Disjoint

/-! ### Moving operators between families of registers -/

section Move
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {q : ℕ} [NeZero q]

/-- The restriction of an operator to a region `A` that contains its support is moved by an injection of `A`
like the operator itself by an injection of all registers that agrees with it on the support. -/
theorem push_restrict {A Z : Finset V} {K : Op V q} (hK : SupportedOn Z K) (hZ : Z ⊆ A) (ψ : A ↪ U)
    (χ : V ↪ U) (h : ∀ x (hx : x ∈ Z), ψ ⟨x, hZ hx⟩ = χ x) :
    push ψ (restrict A K : Op A q) = push χ K := by
  have h1 : push χ K = push ((Function.Embedding.subtype (· ∈ Z)).trans χ) (restrict Z K : Op Z q) := by
    rw [← push_push, ← place_eq_push, place_restrict hK]
  have h2 : (restrict A K : Op A q) = placeSub (R := fun _ : V => Fin q) hZ (restrict Z K) :=
    (placeSub_restrict hZ hK).symm
  have h3 : (Subtype.impEmbedding (· ∈ Z) (· ∈ A) fun _ hx => hZ hx).trans ψ =
      (Function.Embedding.subtype (· ∈ Z)).trans χ := by
    ext x
    exact h x.1 x.2
  rw [h1, h2, push_placeSub ψ hZ, h3]

omit [NeZero q] in
/-- The restriction to the sites in `D`, moved back, is the operator itself. -/
theorem push_subtype_restrict {D : Finset V} {K : Op V q} (hK : SupportedOn D K) :
    push (Function.Embedding.subtype (· ∈ D)) (restrict D K : Op D q) = K := by
  rw [← place_eq_push, place_restrict hK]

end Move

/-- Ordinary terms, as operators on the sites in `D`. -/
theorem ordinaryTerms_restrict {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} {dst : V → V → ℕ}
    {E : Finset ι} {k : ι → Op V q} {Sp : ι → Finset V} {ord : ι → Prop} [DecidablePred ord] {κ r₀ : ℕ}
    {b : ℝ} (h : OrdinaryTerms dst E k Sp ord κ r₀ b) (D : Finset V) :
    OrdinaryTerms (fun x y : D => dst x y) E (fun e => (restrict D (k e) : Op D q))
      (fun e => (Sp e).subtype (· ∈ D)) ord κ r₀ b where
  herm e he := restrict_isHermitian D (h.herm e he)
  supp e he := CorridorPressure.supportedOn_restrict D (h.supp e he)
  nonneg := h.nonneg
  triangle x y z := h.triangle x y z
  card e he ho := by
    rw [card_subtype]
    exact (card_filter_le _ _).trans (h.card e he ho)
  diam e he ho x hx y hy := h.diam e he ho x (mem_subtype.mp hx) y (mem_subtype.mp hy)
  incident x := by
    simp only [mem_subtype]
    exact (sum_le_sum fun e _ => norm_restrict_le D (k e)).trans (h.incident x)

end RingMarkov

/-! ### Terms with levels and heights -/

/-- **Terms on sites with levels, sectors and heights.** The height `ht x` is a length that controls distances
at the site `x`, like the half height `H` of the band in Eq. (348).

* The ordinary terms have range `r₀` and strength `b`. All other terms lie at levels below `-10`.
* A site above the overlap has distance at least `ht x` from the sites below the overlap.
* A site `x` with a level in `[-10, 20]` has distance at least `d ht x / 2` from every site of another sector,
  and from every site of its own sector whose level differs by at least `d ≤ 1`.
* The heights are at least `w`, and at least `h` outside the set `Nr` of near sites. -/
structure HeightTerms {W 𝒥 : Type} [Fintype W] [DecidableEq W] {q : ℕ} {ι : Type*} (g : Sectors W 𝒥)
    (dst : W → W → ℕ) (ht : W → ℝ) (Nr : Finset W) (E : Finset ι) (k : ι → Op W q) (Sp : ι → Finset W)
    (ord : ι → Prop) [DecidablePred ord] (κ r₀ : ℕ) (b w h : ℝ) : Prop where
  terms : Reg.OrdinaryTerms dst E k Sp ord κ r₀ b
  large : ∀ e ∈ E, ¬ ord e → ∀ x ∈ Sp e, g.lev x < -10
  overlap : ∀ x y, 1 < g.lev x → g.lev y < -1 → ht x ≤ dst x y
  sector : ∀ x y, ∀ d : ℝ, d ≤ 1 → -10 ≤ g.lev x → g.lev x ≤ 20 →
    (g.sec y = g.sec x → d ≤ |g.lev x - g.lev y|) → d * ht x ≤ 2 * dst x y
  low_nonneg : 0 ≤ w
  low : ∀ x, w ≤ ht x
  far : ∀ x ∉ Nr, h ≤ ht x

namespace RingMarkov
open Reg

/-- The rate of the Markov bounds, for the strength `b`. -/
def rate (q κ r₀ : ℕ) (b : ℝ) : ℝ := beltRate q κ r₀ / (2 * (1 + b))

theorem rate_pos (q κ r₀ : ℕ) [NeZero q] {b : ℝ} (hb : 0 ≤ b) : 0 < rate q κ r₀ b :=
  div_pos (beltRate_pos q κ r₀) (by positivity)

/-- **The error of the Markov bounds**: `n` sites have a height of at least `w`, and `m` sites a height of at
least `h`. The level gap is `d`. -/
def markovError (q κ r₀ : ℕ) (b n m d w h : ℝ) : ℝ :=
  beltConst q κ * (1 + b) ^ 2 *
    (n * Real.exp (-(rate q κ r₀ b * (d * w))) + m * Real.exp (-(rate q κ r₀ b * (d * h))))

theorem markovError_nonneg (q κ r₀ : ℕ) [NeZero q] {b n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (d w h : ℝ) :
    0 ≤ markovError q κ r₀ b n m d w h := by
  have := (beltConst_pos q κ).le
  unfold markovError; positivity

/-- The error decreases with the heights and with the gap, and it increases with the numbers of sites. -/
theorem markovError_mono (q κ r₀ : ℕ) [NeZero q] {b n n' m m' d d' w w' h h' : ℝ} (hb : 0 ≤ b)
    (hn0 : 0 ≤ n) (hm0 : 0 ≤ m) (hn : n ≤ n') (hm : m ≤ m') (h1 : d' * w' ≤ d * w) (h2 : d' * h' ≤ d * h) :
    markovError q κ r₀ b n m d w h ≤ markovError q κ r₀ b n' m' d' w' h' := by
  have hr := (rate_pos q κ r₀ hb).le
  have hc := (beltConst_pos q κ).le
  have hn' := hn0.trans hn
  have hm' := hm0.trans hm
  unfold markovError
  gcongr

section Sums
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [DecidableEq 𝒥] {q : ℕ} [NeZero q] {ι : Type*}
  {g : Sectors W 𝒥} {dst : W → W → ℕ} {ht : W → ℝ} {Nr : Finset W} {E : Finset ι} {k : ι → Op W q}
  {Sp : ι → Finset W} {ord : ι → Prop} [DecidablePred ord] {κ r₀ : ℕ} {b w h : ℝ}

/-- The sum of the weights over a set of sites. -/
theorem sum_weights_le (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h) {X N : Finset W} (hX : X ⊆ N)
    {d w' : ℝ} (hd : 0 ≤ d) (hw' : ∀ x ∈ N, w' ≤ ht x) :
    ∑ v ∈ X, Real.exp (-(beltRate q κ r₀ * (d * ht v / 2) / (1 + b))) ≤
      #(N ∩ Nr) * Real.exp (-(rate q κ r₀ b * (d * w'))) +
        Fintype.card W * Real.exp (-(rate q κ r₀ b * (d * h))) := by
  have hb := H.terms.nonneg
  have hr := (rate_pos q κ r₀ hb).le
  have e : ∀ v, beltRate q κ r₀ * (d * ht v / 2) / (1 + b) = rate q κ r₀ b * (d * ht v) := fun v => by
    rw [rate, mul_div_assoc', div_mul_eq_mul_div, div_div]
  simp only [e]
  rw [← sum_filter_add_sum_filter_not X (· ∈ Nr)]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ (Real.exp (-(rate q κ r₀ b * (d * w')))) fun v hv => ?_).trans ?_
    · have h1 := hw' v (hX (mem_filter.mp hv).1)
      gcongr
    · rw [nsmul_eq_mul]
      gcongr
      exact fun v hv => mem_inter.mpr ⟨hX (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  · refine (sum_le_card_nsmul _ _ (Real.exp (-(rate q κ r₀ b * (d * h)))) fun v hv => ?_).trans ?_
    · have h1 := H.far v (mem_filter.mp hv).2
      gcongr
    · rw [nsmul_eq_mul]
      gcongr
      exact card_le_univ _

/-- **Markov bounds from heights.** The sites of `N` have height at least `w'`, and their distance from the
outside of `N'` is at least `d ht x / 2`. -/
theorem _root_.GibbsDepth.HeightTerms.bufferInfo_le (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h)
    {N N' : Finset W} (hN : N ⊆ N') (hN' : ∀ x ∈ N', -10 ≤ g.lev x) {d w' : ℝ} (hd : 0 ≤ d)
    (hw' : ∀ x ∈ N, w' ≤ ht x) (hsep : 2 * r₀ < d * w')
    (hgap : ∀ x ∈ N, ∀ y ∉ N', d * ht x ≤ 2 * dst x y) {K : Op W q} (hK : K = ∑ e ∈ E, k e) :
    bufferInfo (R := fun _ : W => Fin q) (gibbsState K) N N' ≤
      markovError q κ r₀ b #(N ∩ Nr) (Fintype.card W) d w' h := by
  have hc := (beltConst_pos q κ).le
  have hbelt : BeltTerms dst N N'ᶜ E k Sp κ r₀ b := by
    refine H.terms.belt (disjoint_compl_right.mono_left hN) (fun e he ho => Or.inr fun x hx => ?_)
      fun x hx y hy => ?_
    · rw [mem_compl]
      intro h1
      linarith [hN' x h1, H.large e he ho x hx]
    · have h1 := hgap x hx y (mem_compl.mp hy)
      have h2 := mul_le_mul_of_nonneg_left (hw' x hx) hd
      have h3 : (r₀ : ℝ) < dst x y := by linarith
      exact_mod_cast h3
  refine (bufferInfo_le_of_dist (g := fun v => d * ht v / 2) hN hK hbelt fun x hx y hy => ?_).trans ?_
  · linarith [hgap x (crossSites_subset _ _ _ hx) y hy]
  · rw [markovError]
    exact mul_le_mul_of_nonneg_left (sum_weights_le H (crossSites_subset _ _ _) hd hw') (by positivity)

/-- **Eq. (311) from heights**, for Hamiltonians on the sites below and above the overlap. -/
theorem _root_.GibbsDepth.HeightTerms.compatiblePressure
    (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h) (hsep : 2 * r₀ < w) {KA : Op g.A q} {KC : Op g.C q}
    (hA : KA.IsHermitian) (hC : KC.IsHermitian)
    (hK : place (R := fun _ : W => Fin q) g.A KA + place (R := fun _ : W => Fin q) g.C KC =
      ∑ e ∈ E, k e) :
    CompatiblePressure (R := fun _ : W => Fin q) KA KC
      (markovError q κ r₀ b #Nr (Fintype.card W) 1 w h) := by
  have hc := (beltConst_pos q κ).le
  have hV : ∀ x ∈ g.C \ g.A, 1 < g.lev x := fun x hx => by
    rw [mem_sdiff, Sectors.mem_A] at hx
    exact not_le.mp hx.2
  have hU : ∀ x ∈ g.A \ g.C, g.lev x < -1 := fun x hx => by
    rw [mem_sdiff, Sectors.mem_C] at hx
    exact not_le.mp hx.2
  have hgap : ∀ x ∈ g.C \ g.A, ∀ y ∈ g.A \ g.C, ht x ≤ dst x y := fun x hx y hy =>
    H.overlap x y (hV x hx) (hU y hy)
  have hbelt : BeltTerms dst (g.C \ g.A) (g.A \ g.C) E k Sp κ r₀ b := by
    refine H.terms.belt disjoint_sdiff_sdiff (fun e he ho => Or.inr fun x hx => ?_) fun x hx y hy => ?_
    · have h1 := H.large e he ho x hx
      rw [mem_sdiff, Sectors.mem_A, Sectors.mem_C]
      exact ⟨by linarith, by linarith⟩
    · have h1 := (H.low x).trans (hgap x hx y hy)
      have h2 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
      have h3 : (r₀ : ℝ) < dst x y := by linarith
      exact_mod_cast h3
  refine (compatiblePressure_of_dist' (g := fun v => 1 * ht v / 2) hA hC hK hbelt fun x hx y hy => ?_).mono ?_
  · have h1 := hgap x (crossSites_subset _ _ _ hx) y hy
    have h2 : 0 ≤ ht x := H.low_nonneg.trans (H.low x)
    linarith
  · have h1 := sum_weights_le H (crossSites_subset E Sp (g.C \ g.A)) zero_le_one fun x _ => H.low x
    have h2 : (#((g.C \ g.A) ∩ Nr) : ℝ) ≤ #Nr := by exact_mod_cast card_le_card inter_subset_right
    rw [markovError]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
    gcongr

/-- A further operator at levels below `-10` may be added. -/
theorem _root_.GibbsDepth.HeightTerms.addLarge (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h)
    {B : Op W q} (hB : B.IsHermitian) {Z : Finset W} (sB : SupportedOn Z B) (hZ : ∀ x ∈ Z, g.lev x < -10) :
    HeightTerms g dst ht Nr (E.disjSum {()}) (Sum.elim k fun _ => B) (Sum.elim Sp fun _ => Z)
      (onLeft (ι' := Unit) ord) κ r₀ b w h :=
  { H with
    terms := H.terms.addLarge (fun _ _ => hB) fun _ _ => sB
    large := fun o ho hn x hx => by
      rcases o with e | e
      · exact H.large e (inl_mem_disjSum.mp ho) hn x hx
      · exact hZ x hx }

theorem sum_addLarge (E : Finset ι) (k : ι → Op W q) (B : Op W q) :
    ∑ o ∈ E.disjSum {()}, Sum.elim k (fun _ : Unit => B) o = ∑ e ∈ E, k e + B := by
  rw [sum_disjSum, sum_singleton]
  rfl

end Sums

end RingMarkov

open Reg RingMarkov in
/-- **The separation theorem for terms with levels and heights.** The Hamiltonian is the sum of the terms `k
e` and of an operator `B⁺` or `B⁻` at levels below `-10`. The terms that meet the levels below `-1` form
`K_A`, and all others form `K_C`. For `K_C` a reference state with a margin `M` of the overlap is given. If
the pressures of the replacements `K_A - ∑ P i + B^∓` compare for all separate fields up to `η₀`, then so do
those of the full Hamiltonians, with the errors of `pressure_le_of_gaps_twoGroups_of_reference`. The Markov
errors are computed from the heights: `ε₀` bounds the error for the level gap `1 / (3 n₂)` and all sites,
and `ε₀'` bounds the one for the smaller of the level gaps `1 / (3 n₁)`, `1 / (3 n₂)` and the sites that are
not near. -/
theorem HeightTerms.pressure_le {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {q : ℕ}
    [NeZero q] {ι : Type*} {g : Sectors W 𝒥} {dst : W → W → ℕ} {ht : W → ℝ} {Nr : Finset W} {E : Finset ι}
    {k : ι → Op W q} {Sp : ι → Finset W} {ord : ι → Prop} [DecidablePred ord] {κ r₀ n₁ n₂ : ℕ} {b w h : ℝ}
    (H : HeightTerms g dst ht Nr E k Sp ord κ r₀ b w h) {Bp Bm : Op W q} (hBp : Bp.IsHermitian)
    (hBm : Bm.IsHermitian) {J : Finset W} (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    (hJ : ∀ x ∈ J, g.lev x < -10) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hw : 6 * n₂ * r₀ < w)
    (hh₁ : 6 * n₁ * r₀ < h) (hh₂ : 6 * n₂ * r₀ < h) {Λ Λ₀ Λ₁ : ℝ} (h1 : 1 ≤ Λ₀) (h2 : Λ₀ ≤ Λ)
    (hNr : #Nr * Real.log q ≤ Λ₀) (hq : Real.log q ≤ Λ₀) (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ)
    (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁) (hdim : Fintype.card W * Real.log q ≤ Λ)
    (hnp : ∑ e ∈ E, ‖k e‖ + ‖Bp‖ ≤ Λ) (hnm : ∑ e ∈ E, ‖k e‖ + ‖Bm‖ ≤ Λ) {M Q D₀ : Finset W}
    (hMC : M ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q) (hQD : Q ∩ Nr ⊆ D₀)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {ℓ : Op g.C q} {ℓM : Op M q} {κ₀ : Type*} [Fintype κ₀]
    {T : κ₀ → Matrix (Word g.C q) (Word M q) ℂ} {ε ε₀ ε₀' : ℝ}
    (hε₀ : markovError q κ r₀ b #Nr (Fintype.card W) (1 / (3 * n₂)) w h ≤ ε₀)
    (hε₀' : markovError q κ r₀ b 0 (Fintype.card W) (min (1 / (3 * n₁)) (1 / (3 * n₂))) h h ≤ ε₀')
    (hs : StripReference (R := fun _ : W => Fin q) hMC (hJQ.trans hQM) D₀
      (restrict g.C (∑ e ∈ E with ¬ ∃ x ∈ Sp e, g.lev x < -1, k e)) ℓ ℓM T ε Λ Λ₀) {η₀ H₀ : ℝ}
    (hH₀ : 0 < H₀)
    (hF : ∀ P : ∀ i, Matrix (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i))
        (Reg.Part (Doubled fun _ : W => Fin q) (g.fieldRegs i)) ℂ,
      (∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) →
      Reg.pressure (g.replaced (S := fun _ : W => Fin q)
          (restrict g.A (∑ e ∈ E with ∃ x ∈ Sp e, g.lev x < -1, k e + Bm)) P) - η₀ ≤
        Reg.pressure (g.replaced (S := fun _ : W => Fin q)
          (restrict g.A (∑ e ∈ E with ∃ x ∈ Sp e, g.lev x < -1, k e + Bp)) P)) :
    Reg.pressure (∑ e ∈ E, k e + Bm) - η₀ - ε₀ -
      8000 * (2 * Λ * √ε + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤ Reg.pressure (∑ e ∈ E, k e + Bp) := by
  classical
  have hb := H.terms.nonneg
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₂' : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hw0 : 0 ≤ w := H.low_nonneg
  have hh0 : 0 ≤ h := le_trans (by positivity) hh₁.le
  have d1 : (1 : ℝ) / (3 * n₁) ≤ 1 := MarkovShields.one_div_three_mul_le n₁
  have d2 : (1 : ℝ) / (3 * n₂) ≤ 1 := MarkovShields.one_div_three_mul_le n₂
  have p1 : (0 : ℝ) < 1 / (3 * n₁) := by positivity
  have p2 : (0 : ℝ) < 1 / (3 * n₂) := by positivity
  set d := min (1 / (3 * (n₁ : ℝ))) (1 / (3 * n₂)) with hd
  have p3 : 0 < d := lt_min p1 p2
  have d3 : d ≤ 1 := (min_le_left _ _).trans d1
  have sep : ∀ {n : ℕ} {t : ℝ}, (1 : ℝ) ≤ n → 6 * n * r₀ < t → 2 * r₀ < 1 / (3 * (n : ℝ)) * t :=
    fun {n t} hn ht => by
      have hn0 : (0 : ℝ) < 3 * n := by linarith
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn0]
      linarith
  have sepd : 2 * r₀ < d * h := by
    rcases min_choice (1 / (3 * (n₁ : ℝ))) (1 / (3 * n₂)) with h3 | h3
    · rw [hd, h3]; exact sep hn₁' hh₁
    · rw [hd, h3]; exact sep hn₂' hh₂
  have hw1 : 2 * r₀ < w := by nlinarith
  -- the terms on both sides
  set EA : Finset ι := {e ∈ E | ∃ x ∈ Sp e, g.lev x < -1} with hEA
  set EC : Finset ι := {e ∈ E | ¬ ∃ x ∈ Sp e, g.lev x < -1} with hEC
  have hEAE : EA ⊆ E := filter_subset _ _
  have hECE : EC ⊆ E := filter_subset _ _
  have hsum : ∑ e ∈ EA, k e + ∑ e ∈ EC, k e = ∑ e ∈ E, k e := sum_filter_add_sum_filter_not _ _ _
  have low : ∀ e ∈ EA, ∀ y ∈ Sp e, g.lev y ≤ 1 := fun e he y hy => by
    obtain ⟨he, x, hx, hxl⟩ := mem_filter.mp he
    by_cases ho : ord e
    · by_contra h3
      have h4 := H.overlap y x (not_le.mp h3) hxl
      have h5 : (dst y x : ℝ) ≤ r₀ := by exact_mod_cast H.terms.diam e he ho y hy x hx
      linarith [H.low y]
    · linarith [H.large e he ho y hy]
  have sA : SupportedOn g.A (∑ e ∈ EA, k e) := SupportedOn.sum fun e he =>
    (H.terms.supp e (hEAE he)).mono fun y hy => Sectors.mem_A.mpr (low e he y hy)
  have sC : SupportedOn g.C (∑ e ∈ EC, k e) := SupportedOn.sum fun e he => by
    obtain ⟨he, h3⟩ := mem_filter.mp he
    refine (H.terms.supp e he).mono fun y hy => Sectors.mem_C.mpr ?_
    by_contra h4
    exact h3 ⟨y, hy, not_le.mp h4⟩
  have hJA : J ⊆ g.A := fun x hx => Sectors.mem_A.mpr ((hJ x hx).le.trans (by norm_num))
  have herA : (∑ e ∈ EA, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => H.terms.herm e (hEAE he)
  have herC : (∑ e ∈ EC, k e).IsHermitian := EvoAux.isHermitian_sum fun e he => H.terms.herm e (hECE he)
  have pAC : ∀ {B : Op W q}, SupportedOn J B →
      place (R := fun _ : W => Fin q) g.A (restrict g.A (∑ e ∈ EA, k e + B)) +
        place (R := fun _ : W => Fin q) g.C (restrict g.C (∑ e ∈ EC, k e)) = ∑ e ∈ E, k e + B := fun hB => by
    rw [place_restrict (sA.add (hB.mono hJA)), place_restrict sC, ← hsum]; abel
  -- the sizes
  have nA : ∀ {B : Op W q}, ∑ e ∈ E, ‖k e‖ + ‖B‖ ≤ Λ → ‖restrict g.A (∑ e ∈ EA, k e + B)‖ ≤ Λ := fun hB => by
    refine (norm_restrict_le _ _).trans ((norm_add_le _ _).trans (le_trans ?_ hB))
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg hEAE fun _ _ _ => norm_nonneg _)
  have nC : ‖restrict g.C (∑ e ∈ EC, k e)‖ ≤ Λ := by
    refine (norm_restrict_le _ _).trans ((norm_sum_le _ _).trans (le_trans ?_ hnp))
    exact (sum_le_sum_of_subset_of_nonneg hECE fun _ _ _ => norm_nonneg _).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  -- the Markov bounds
  have Hm := H.addLarge hBm sBm hJ
  have Hp := H.addLarge hBp sBp hJ
  have hn0 : (0 : ℝ) ≤ #Nr := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hgibbs : g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e)) = gibbsState (∑ e ∈ E, k e + Bm) := by
    rw [Sectors.gibbs, pAC sBm]
  have hK := (sum_addLarge E k Bm).symm
  have hC10 : ∀ x ∈ g.C, -10 ≤ g.lev x := fun x hx => by linarith [Sectors.mem_C.mp hx]
  have hVC : g.V ⊆ g.C := fun x hx => by rw [Sectors.mem_V] at hx; rw [Sectors.mem_C]; linarith
  have hover : ∀ x ∈ g.V, ∀ y ∉ g.C, 1 * ht x ≤ 2 * dst x y := fun x hx y hy => by
    have h3 := H.overlap x y (Sectors.mem_V.mp hx) (not_le.mp fun h4 => hy (Sectors.mem_C.mpr h4))
    have h4 := hw0.trans (H.low x)
    linarith
  have hUV : bufferInfo (g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e))) g.V g.C ≤ ε₀ := by
    rw [hgibbs]
    refine (Hm.bufferInfo_le hVC hC10 zero_le_one (fun x _ => H.low x) (by linarith) hover hK).trans
      (le_trans ?_ hε₀)
    refine markovError_mono q κ r₀ hb (Nat.cast_nonneg _) hm0 ?_ le_rfl ?_ ?_
    · exact_mod_cast card_le_card inter_subset_right
    · exact mul_le_mul_of_nonneg_right d2 hw0
    · exact mul_le_mul_of_nonneg_right d2 hh0
  have hfar : ∀ {N : Finset W}, Disjoint N Nr → ((#(N ∩ Nr) : ℕ) : ℝ) = 0 := fun hN => by
    rw [disjoint_iff_inter_eq_empty.mp hN, card_empty, Nat.cast_zero]
  have hht : ∀ {N : Finset W}, Disjoint N Nr → ∀ x ∈ N, h ≤ ht x := fun hN x hx =>
    H.far x (Finset.disjoint_left.mp hN hx)
  have hUV' : bufferInfo (g.gibbs (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bm))
      (restrict g.C (∑ e ∈ EC, k e))) (g.V \ Nr) g.C ≤ ε₀' := by
    rw [hgibbs]
    refine (Hm.bufferInfo_le (sdiff_subset.trans hVC) hC10 zero_le_one (hht sdiff_disjoint) ?_
      (fun x hx => hover x (mem_sdiff.mp hx).1) hK).trans (le_trans ?_ hε₀')
    · have := mul_le_mul_of_nonneg_right d3 hh0
      linarith
    · rw [hfar sdiff_disjoint]
      exact markovError_mono q κ r₀ hb le_rfl hm0 le_rfl le_rfl (mul_le_mul_of_nonneg_right d3 hh0)
        (mul_le_mul_of_nonneg_right d3 hh0)
  have hblock : ∀ {i : 𝒥} {N' : Finset W}, N' ⊆ g.block i (-10) 20 → ∀ x ∈ N', -10 ≤ g.lev x ∧ g.lev x ≤ 20 :=
    fun hN x hx => (Sectors.mem_block.mp (hN hx)).2
  -- the comparison for the separate fields
  have hcomp : g.Comparison (S := fun _ : W => Fin q) (restrict g.A (∑ e ∈ EA, k e + Bp))
      (restrict g.A (∑ e ∈ EA, k e + Bm)) (restrict g.C (∑ e ∈ EC, k e)) ε₀ η₀ H₀ Λ :=
  { Kp_herm := restrict_isHermitian _ (herA.add hBp)
    Km_herm := restrict_isHermitian _ (herA.add hBm)
    Kc_herm := restrict_isHermitian _ herC
    joint := (Hp.compatiblePressure hw1 (restrict_isHermitian _ (herA.add hBp)) (restrict_isHermitian _ herC)
      ((pAC sBp).trans (sum_addLarge E k Bp).symm)).mono
        ((markovError_mono q κ r₀ hb hn0 hm0 le_rfl le_rfl (mul_le_mul_of_nonneg_right d2 hw0)
          (mul_le_mul_of_nonneg_right d2 hh0)).trans hε₀)
    fields := hF
    field_pos := hH₀
    one_le := h1.trans h2
    dim_le := by simpa only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] using hdim
    card_le := h7.trans h6
    Kp_le := nA hnp
    Km_le := nA hnm
    Kc_le := nC }
  have key := pressure_le_of_gaps_twoGroups_of_reference (n₁ := n₁) (n₂ := n₂) (Nr := Nr) (ε₀ := ε₀)
    (ε₀' := ε₀') hcomp h1 h2 (by simpa only [Fintype.card_fin, sum_const, nsmul_eq_mul] using hNr)
    (fun _ => by simpa only [Fintype.card_fin] using hq) h5 h6 h7 hUV hUV'
    (fun i N N' hN hN' hgap => by
      rw [hgibbs]
      refine (Hm.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) p2.le (fun x _ => H.low x)
        (sep hn₂' hw) (fun x hx y hy => H.sector x y _ d2 (hblock hN' x (hN hx)).1 (hblock hN' x (hN hx)).2
          (hgap x hx y hy)) hK).trans (le_trans ?_ hε₀)
      refine markovError_mono q κ r₀ hb (Nat.cast_nonneg _) hm0 ?_ le_rfl le_rfl le_rfl
      exact_mod_cast card_le_card inter_subset_right)
    (fun i N N' hN hN' hd' hgap => by
      rw [hgibbs]
      have h3 := Hm.bufferInfo_le hN (fun x hx => (hblock hN' x hx).1) p3.le (hht hd') sepd
        (fun x hx y hy => H.sector x y _ d3 (hblock hN' x (hN hx)).1 (hblock hN' x (hN hx)).2
          (hgap x hx y hy)) hK
      rw [hfar hd'] at h3
      exact h3.trans hε₀')
    hMC hJQ hQM hDQ hQD hQ hs
  rw [pAC sBm, pAC sBp] at key
  exact key

/-! ### Levels and sectors for the ring -/

namespace RingData
variable {L : ℕ} (R : RingData L) (σ : R.Choice)

/-- The level in the inner sector. It decreases from `60` to `-∞` when `v` grows from `0` to `∞`. -/
def innerLev (p : Site L) : ℝ := 60 - R.v σ p / R.hmax

/-- **The levels for the separation theorem**: `v / H` near the ring, and `60 - v / hmax` deep inside. So the
sites below level `-1` are those outside of the ring and those with `v > 61 hmax`. The failed squares and the
rooms belong to the second part. -/
def slev (p : Site L) : ℝ := min (R.lev σ p) (R.innerLev σ p)

/-- **The sectors for the separation theorem**: the arcs of the ring, and one further sector for the sites
deep inside. -/
def ssec (p : Site L) : R.Arc ⊕ Unit := if R.lev σ p ≤ R.innerLev σ p then .inl (R.sec p) else .inr ()

variable {R σ} {p q : Site L}

theorem slev_le_lev : R.slev σ p ≤ R.lev σ p := min_le_left _ _

theorem slev_le_inn : R.slev σ p ≤ R.innerLev σ p := min_le_right _ _

theorem ssec_eq_inl_iff {a : R.Arc} : R.ssec σ p = .inl a ↔ R.lev σ p ≤ R.innerLev σ p ∧ R.sec p = a := by
  unfold ssec
  split_ifs with h
  · simp [h]
  · simp [h]

theorem ssec_eq_inr_iff : R.ssec σ p = .inr () ↔ R.innerLev σ p < R.lev σ p := by
  unfold ssec
  split_ifs with h
  · simp [h]
  · simpa using h

theorem slev_of_le (h : R.lev σ p ≤ R.innerLev σ p) : R.slev σ p = R.lev σ p := min_eq_left h

theorem slev_of_lt (h : R.innerLev σ p < R.lev σ p) : R.slev σ p = R.innerLev σ p := min_eq_right h.le

theorem hmax_pos (R : RingData L) : (0 : ℝ) < R.hmax := by
  obtain ⟨h1, h2, -⟩ := R.scales_real
  linarith

theorem v_eq_inn : R.v σ p = (60 - R.innerLev σ p) * R.hmax := by
  have := R.hmax_pos
  unfold innerLev
  field_simp
  ring

/-- In the arcs `v` is at most `30 hmax`. -/
theorem v_le_of_arc (hp : R.Occ σ p) (h : R.lev σ p ≤ R.innerLev σ p) : R.v σ p ≤ 30 * R.hmax := by
  have hm := R.hmax_pos
  rcases le_or_gt (R.v σ p) 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h1 : R.v σ p / R.hmax ≤ R.lev σ p := by
      rw [lev_of_occ hp]
      exact div_le_div_of_nonneg_left h0.le (R.H_pos σ p) (R.H_le_hmax σ p)
    unfold innerLev at h
    have h2 : R.v σ p / R.hmax ≤ 30 := by linarith
    rwa [div_le_iff₀ hm] at h2

/-- In the inner sector the level `v / H` is larger than `30`. -/
theorem lt_lev_of_inn (hp : R.Occ σ p) (h : R.innerLev σ p < R.lev σ p) : 30 < R.lev σ p := by
  have hm := R.hmax_pos
  have h0 : 0 < R.v σ p := by
    by_contra h0
    have h0 := not_lt.mp h0
    have h1 : R.lev σ p ≤ 0 := by
      rw [lev_of_occ hp]
      exact div_nonpos_of_nonpos_of_nonneg h0 (R.H_pos σ p).le
    have h2 : R.v σ p / R.hmax ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hm.le
    unfold innerLev at h
    linarith
  have h1 : R.v σ p / R.hmax ≤ R.lev σ p := by
    rw [lev_of_occ hp]
    exact div_le_div_of_nonneg_left h0.le (R.H_pos σ p) (R.H_le_hmax σ p)
  unfold innerLev at h
  linarith

theorem abs_v_sub_le_dist (σ : R.Choice) (p q : Site L) :
    |R.v σ p - R.v σ q| ≤ 101 / 100 * Site.dist p q := by
  refine (R.abs_v_sub_le σ p q).trans ?_
  have : (supDist p q : ℝ) ≤ Site.dist p q := by exact_mod_cast supDist_le_dist p q
  linarith

/-- **The overlap is wide.** The sites above and below the overlap have distance at least `H`. -/
theorem overlap_dist (hp : R.Occ σ p) (hq : R.Occ σ q) (h1 : 1 < R.slev σ p) (h2 : R.slev σ q < -1) :
    R.H σ p ≤ Site.dist p q := by
  have hm := R.hmax_pos
  have h3 : 1 < R.lev σ p := h1.trans_le slev_le_lev
  have h4 : 1 < R.innerLev σ p := h1.trans_le slev_le_inn
  rcases min_lt_iff.mp h2 with h5 | h5
  · have h6 := (level_gap hq hp (α := -1) (β := 1) (by norm_num) (by norm_num) h5.le h3.le).2
    rw [Site.dist_comm] at h6
    linarith
  · have h6 := (abs_le.mp (abs_v_sub_le_dist σ p q)).1
    rw [v_eq_inn (p := p), v_eq_inn (p := q)] at h6
    have h7 := R.H_le_hmax σ p
    nlinarith

/-- **Distances in the sectors.** Let `p` have a level in `[-10, 20]`. A site of another sector, or a site of
the same sector whose level differs by at least `d ≤ 1`, has distance at least `d H / 2`. -/
theorem sector_dist (hp : R.Occ σ p) (hq : R.Occ σ q) {d : ℝ} (hd : d ≤ 1) (h1 : -10 ≤ R.slev σ p)
    (h2 : R.slev σ p ≤ 20) (h : R.ssec σ q = R.ssec σ p → d ≤ |R.slev σ p - R.slev σ q|) :
    d * R.H σ p ≤ 2 * Site.dist p q := by
  have hm := R.hmax_pos
  have hH := R.H_pos σ p
  have hH' := R.H_le_hmax σ p
  have h0 : (0 : ℝ) ≤ Site.dist p q := Nat.cast_nonneg _
  rcases le_or_gt d 0 with hd0 | hd0
  · exact (mul_nonpos_of_nonpos_of_nonneg hd0 hH.le).trans (by positivity)
  have hv := abs_le.mp (abs_v_sub_le_dist σ p q)
  rcases le_or_gt (R.lev σ p) (R.innerLev σ p) with h3 | h3
  · -- `p` lies in an arc
    rw [slev_of_le h3] at h1 h2 h
    have h4 : |R.lev σ p| ≤ 25 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine exit_dist hp h4 hq hd ?_
    rcases le_or_gt (R.lev σ q) (R.innerLev σ q) with h5 | h5
    · by_cases h6 : R.sec q = R.sec p
      · right
        have h7 := h ((ssec_eq_inl_iff.mpr ⟨h5, h6⟩).trans (ssec_eq_inl_iff.mpr ⟨h3, rfl⟩).symm)
        rwa [slev_of_le h5, abs_sub_comm] at h7
      · exact Or.inl h6
    · right
      have h6 := lt_lev_of_inn hq h5
      exact le_trans (by linarith) (le_abs_self _)
  · -- `p` lies deep inside
    rw [slev_of_lt h3] at h1 h2 h
    have h4 := v_eq_inn (R := R) (σ := σ) (p := p)
    have h5 : d * R.H σ p ≤ d * R.hmax := mul_le_mul_of_nonneg_left hH' hd0.le
    refine h5.trans ?_
    rcases le_or_gt (R.lev σ q) (R.innerLev σ q) with h6 | h6
    · have h7 := v_le_of_arc hq h6
      nlinarith
    · have h7 := h ((ssec_eq_inr_iff.mpr h6).trans (ssec_eq_inr_iff.mpr h3).symm)
      rw [slev_of_lt h6] at h7
      have h8 := v_eq_inn (R := R) (σ := σ) (p := q)
      have h9 : d * R.hmax ≤ |R.v σ p - R.v σ q| := by
        rw [h4, h8, ← sub_mul, abs_mul, abs_of_pos hm]
        refine mul_le_mul_of_nonneg_right (h7.trans_eq ?_) hm.le
        rw [abs_sub_comm]
        congr 1
        ring
      have h10 := h9.trans (abs_le.mpr hv)
      linarith

/-! ### Positions of the large terms -/

/-- Sites far below the ring lie in the inner sector. -/
theorem inner_of_deep (h : 1000 * R.hmax ≤ R.v σ p) :
    R.Occ σ p ∧ R.ssec σ p = .inr () ∧ R.slev σ p ≤ -940 := by
  have hm := R.hmax_pos
  obtain ⟨h1, h2⟩ := le_lev_of_le_v (m := 1000) (by norm_num) h
  have h3 : R.innerLev σ p ≤ -940 := by
    have h4 : 1000 ≤ R.v σ p / R.hmax := (le_div_iff₀ hm).mpr h
    unfold innerLev
    linarith
  exact ⟨h1, ssec_eq_inr_iff.mpr (by linarith), slev_le_inn.trans h3⟩

/-- Sites far outside of the ring lie in the arcs. -/
theorem arc_of_far (h : R.r + 1000 * R.hmax ≤ R.rho p) :
    R.Occ σ p ∧ R.ssec σ p = .inl (R.sec p) ∧ R.slev σ p ≤ -1000 := by
  have hm := R.hmax_pos
  have h' : (R.r : ℝ) + 1000 * R.hmax ≤ R.rho p := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := lev_le_of_depth (σ := σ) (m := 1000) (by norm_num) h'
  have h3 : R.v σ p ≤ 0 := by
    rw [v_eq_lev_mul h1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (R.H_pos σ p).le
  have h4 : 60 ≤ R.innerLev σ p := by
    have := div_nonpos_of_nonpos_of_nonneg h3 hm.le
    unfold innerLev
    linarith
  exact ⟨h1, ssec_eq_inl_iff.mpr ⟨by linarith, rfl⟩, slev_le_lev.trans h2⟩

/-- **The failed squares lie deep inside**, if the candidates are separated. -/
theorem v_ge_of_failed [NeZero L] (hg : R.Separated) {μ : R.Mark} {k : Fin R.N} (hk : k < σ μ)
    (h : p ∈ thicken (R.Sq μ k) (R.w + R.s + R.r₀)) : 1000 * (R.hmax : ℝ) ≤ R.v σ p := by
  obtain ⟨q, hq, h1⟩ := mem_thicken.mp h
  have h2 : supDist q (R.ctr μ k) ≤ R.w := (mem_filter_univ q).mp hq
  have h3 := SeparatedSigns.supDist_triangle p q (R.ctr μ k)
  have h4 := supDist_le_dist p q
  have h5 := R.scales
  have h6 := dep_add_le k
  have h7 := dep_add_le_of_lt hk
  have h8 := SeparatedSigns.supDist_triangle p (R.ctr μ k) (R.mark μ)
  rw [supDist_ctr_mark] at h8
  have h9 : R.h σ p = R.dep (σ μ) := h_eq_dep (by omega)
  have h10 := R.rho_le_add p (R.ctr μ k)
  have h11 := rho_ctr μ k
  have h12 : (R.rho p : ℝ) + R.dep (σ μ) + 1000 * R.hmax ≤ R.r := by
    exact_mod_cast (by omega : R.rho p + R.dep (σ μ) + 1000 * R.hmax ≤ R.r)
  rw [v, h9]
  linarith

/-- **The rooms lie deep inside.** -/
theorem v_ge_of_room [NeZero L] {a : R.Arc} (h : p ∈ R.room a) : 1000 * (R.hmax : ℝ) ≤ R.v σ p := by
  have h1 := R.scales
  have h2 := (room_spec h).2.2.1
  have h3 := R.h_le σ p
  have h4 : (R.rho p : ℝ) + R.N * R.g + 1000 * R.hmax ≤ R.r := by
    exact_mod_cast (by omega : R.rho p + R.N * R.g + 1000 * R.hmax ≤ R.r)
  rw [v]
  linarith

/-- A site deep inside belongs to the disk of radius `r`. -/
theorem rho_le_of_deep (h : 1000 * R.hmax ≤ R.v σ p) : R.rho p ≤ R.r := by
  have h1 := R.h_nonneg σ p
  have h2 := R.hmax_pos
  rw [v] at h
  have h3 : (R.rho p : ℝ) ≤ R.r := by linarith
  exact_mod_cast h3

end RingData

namespace RingMarkov
open Reg Separation SeparationReference

/-! ### The reference state on a subset of the sites -/

section Reference
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {D : Finset V}

/-- The sites of `D`, inside of all sites. -/
abbrev incl (D : Finset V) : D ↪ V := Function.Embedding.subtype (· ∈ D)

/-- The two ways to restrict an operator to a region of `D` agree. -/
theorem lift_restrict {C : Finset D} {X : Op V q} (hX : SupportedOn (C.map (incl D)) X) :
    lift (R := fun _ : V => Fin q) (incl D) rfl (restrict C (restrict D X : Op D q) : Op C q) =
      restrict (C.map (incl D)) X := by
  have hD : C.map (incl D) ⊆ D := fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact y.2
  have hs : SupportedOn C (restrict D X : Op D q) := by
    refine (CorridorPressure.supportedOn_restrict D hX).mono fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := mem_map.mp (mem_subtype.mp hx)
    rwa [← Subtype.ext hyx]
  refine embed_injective (q := q) (C.map (incl D)) ?_
  rw [embed_restrict hX, ← place_eq_embed, place_eq_push]
  rw [push_lift (incl D) rfl _ ((incl C).trans (incl D)) (fun x => rfl), ← push_push, ← place_eq_push,
    ← place_eq_push, place_restrict hs, place_restrict (hX.mono hD)]

/-- **A reference state on the torus gives one on the sites of `D`.** -/
theorem exists_reference_restrict {C M J D₀ : Finset D} (hMC : M ⊆ C) (hJM : J ⊆ M) {X : Op V q}
    (hX : SupportedOn (C.map (incl D)) X) {ε Λ Λ₀ : ℝ}
    (h : ∃ (κ : Type) (_ : Fintype κ) (ℓ : Op (C.map (incl D)) q) (ℓM : Op (M.map (incl D)) q)
      (T : κ → Matrix (Word (C.map (incl D)) q) (Word (M.map (incl D)) q) ℂ),
      StripReference (R := fun _ : V => Fin q) (map_subset_map.mpr hMC) (map_subset_map.mpr hJM)
        (D₀.map (incl D)) (restrict (C.map (incl D)) X) ℓ ℓM T ε Λ Λ₀) :
    ∃ (κ : Type) (_ : Fintype κ) (ℓ : Op C q) (ℓM : Op M q) (T : κ → Matrix (Word C q) (Word M q) ℂ),
      StripReference (R := fun _ : D => Fin q) hMC hJM D₀ (restrict C (restrict D X : Op D q)) ℓ ℓM T
        ε Λ Λ₀ := by
  obtain ⟨κ, hκ, ℓ, ℓM, T, h⟩ := h
  let eC := mapPart (R := fun _ : V => Fin q) (incl D) (A := C) rfl
  let eM := mapPart (R := fun _ : V => Fin q) (incl D) (A := M) rfl
  refine ⟨κ, hκ, ℓ.submatrix eC eC, ℓM.submatrix eM eM, fun a => (T a).submatrix eC eM,
    (stripReference_lift_iff (R := fun _ : V => Fin q) (incl D) rfl rfl (J := J) rfl (D₀ := D₀) rfl
      (map_subset_map.mpr hMC) (map_subset_map.mpr hJM)).mp ?_⟩
  have e1 : lift (R := fun _ : V => Fin q) (incl D) (A := C) rfl (ℓ.submatrix eC eC) = ℓ := by
    ext i j
    simp [lift, eC]
  have e2 : lift (R := fun _ : V => Fin q) (incl D) (A := M) rfl (ℓM.submatrix eM eM) = ℓM := by
    ext i j
    simp [lift, eM]
  have e3 : (fun a => liftRect (R := fun _ : V => Fin q) (incl D) (A := C) (B := M) rfl rfl
      ((T a).submatrix eC eM)) = T := by
    funext a
    ext i j
    simp [liftRect, eC, eM]
  rw [e1, e2, e3, lift_restrict hX]
  exact h

end Reference

end RingMarkov

/-! ### The Hamiltonian after the successes -/

/-- **The terms that remain after the successes `σ`**, on a set `D` of occupied sites. The terms `H.term Z`
for `Z ∈ F` are ordinary, and none of them touches an opening. The operators `Φ c` are the additions of the
failed squares. They are arbitrary Hermitian operators deep inside, on the sets `Λ c`. -/
structure RingTerms {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) (R : RingData L) (σ : R.Choice)
    (D : Finset (Site L)) (F : Finset (Finset (Site L))) {κ : Type*} (Φ : κ → Op (Site L) q)
    (Λ : κ → Finset (Site L)) : Prop where
  range_le : ρ₀ ≤ R.r₀
  occ : ∀ p ∈ D, R.Occ σ p
  inside : ∀ Z ∈ F, Z ⊆ D
  nonempty : ∀ Z ∈ F, Z.Nonempty
  diam : ∀ Z ∈ F, DiamLE Z ρ₀
  herm : ∀ c, (Φ c).IsHermitian
  supp : ∀ c, SupportedOn (Λ c) (Φ c)
  deep_inside : ∀ c, Λ c ⊆ D
  deep_nonempty : ∀ c, (Λ c).Nonempty
  deep : ∀ c, ∀ p ∈ Λ c, 1000 * (R.hmax : ℝ) ≤ R.v σ p

namespace RingData
variable {L : ℕ} (R : RingData L) (σ : R.Choice) (D : Finset (Site L))

/-- The levels and sectors on the sites in `D`. -/
def ringSectors : Sectors D (R.Arc ⊕ Unit) := ⟨fun x => R.slev σ x, fun x => R.ssec σ x⟩

/-- The near sites: those within `400 hmax` of the centers of the openings. -/
def nearSites : Finset D := {x | R.z σ x ≤ 400 * R.hmax}

end RingData

namespace RingTerms
open RingData RingMarkov Reg

variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {R : RingData L} {σ : R.Choice}
  {D : Finset (Site L)} {F : Finset (Finset (Site L))} {κ : Type*} [Fintype κ] {Φ : κ → Op (Site L) q}
  {Λ : κ → Finset (Site L)}

/-- All terms, as operators on the sites in `D`. -/
def tm (H : Interaction L q ρ₀ b) (D : Finset (Site L)) (Φ : κ → Op (Site L) q)
    (e : Finset (Site L) ⊕ κ) : Op D q := restrict D (Sum.elim H.term Φ e)

/-- The supports of the terms in `D`. -/
def sp (D : Finset (Site L)) (Λ : κ → Finset (Site L)) (e : Finset (Site L) ⊕ κ) : Finset D :=
  (Sum.elim id Λ e).subtype (· ∈ D)

/-- The ordinary terms that are not outer terms but reach below level `-1`. They lie deep inside. -/
def innerTerms (R : RingData L) (σ : R.Choice) (F : Finset (Finset (Site L))) : Finset (Finset (Site L)) :=
  {Z ∈ F | (∃ p ∈ Z, R.slev σ p < -1) ∧ ¬ R.IsOuter σ Z}

/-- The ordinary terms of the annulus. -/
def ringTerms (R : RingData L) (σ : R.Choice) (F : Finset (Finset (Site L))) : Finset (Finset (Site L)) :=
  {Z ∈ F | ¬ ∃ p ∈ Z, R.slev σ p < -1}

theorem range_le_hmax (h : RingTerms H R σ D F Φ Λ) : (ρ₀ : ℝ) ≤ R.r₀ := by exact_mod_cast h.range_le

/-- Outer terms reach below level `-1`. -/
theorem slev_of_outer {Z : Finset (Site L)} (h : R.IsOuter σ Z) : ∃ p ∈ Z, R.slev σ p < -1 := by
  obtain ⟨-, p, hp, h1⟩ := h
  exact ⟨p, hp, slev_le_lev.trans_lt h1⟩

/-- **The terms with levels and heights.** -/
theorem heightTerms (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) :
    HeightTerms (R.ringSectors σ D) (fun x y : D => Site.dist x.1 y.1) (fun x => R.H σ x) (R.nearSites σ D)
      (F.disjSum univ) (tm H D Φ) (sp D Λ) (onLeft (ι' := κ) fun _ => True) ((2 * ρ₀ + 1) ^ 2) ρ₀ b
      (R.w / 200) R.hmax where
  terms := by
    have h1 := H.ordinaryTerms zero_le_one h.diam
    simp only [Complex.ofReal_one, one_smul, one_mul] at h1
    exact ordinaryTerms_restrict (h1.addLarge (E' := univ) (k' := Φ) (Sp' := Λ) (fun c _ => h.herm c)
      fun c _ => h.supp c) D
  large o ho hn x hx := by
    rcases o with Z | c
    · exact absurd trivial hn
    · have h1 := (RingData.inner_of_deep (h.deep c x (mem_subtype.mp hx))).2.2
      change R.slev σ x < -10
      linarith
  overlap x y h1 h2 := overlap_dist (h.occ x x.2) (h.occ y y.2) h1 h2
  sector x y d hd h1 h2 h3 := sector_dist (h.occ x x.2) (h.occ y y.2) hd h1 h2 h3
  low_nonneg := by positivity
  low x := by
    have := R.w_le_H (h.occ x x.2)
    linarith
  far x hx := by
    have h1 : ¬ R.z σ x ≤ 400 * R.hmax := fun h2 => hx ((mem_filter_univ x).mpr h2)
    exact (H_eq_hmax (by omega)).ge

/-- **The sites of the terms that reach below level `-1`.** Outer terms stay in the arcs, at levels at most
one. The other terms stay in the inner sector. -/
theorem outer_sites (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) {Z : Finset (Site L)}
    (hZ : Z ∈ F) (h1 : R.IsOuter σ Z) {y : Site L} (hy : y ∈ Z) :
    R.lev σ y ≤ R.innerLev σ y ∧ R.slev σ y ≤ 1 := by
  have hm := R.hmax_pos
  obtain ⟨hw1, hw2, -⟩ := R.scales_real
  obtain ⟨p, hp, hpl⟩ := h1.2
  have hop := h1.1 p hp
  have hoy := h1.1 y hy
  have hd : (Site.dist y p : ℝ) ≤ ρ₀ := by exact_mod_cast h.diam Z hZ y hy p hp
  have hw' : 200 * (ρ₀ : ℝ) < R.w := by exact_mod_cast hw
  have h2 : R.slev σ y ≤ 1 := by
    by_contra h3
    have h4 := overlap_dist hoy hop (not_le.mp h3) (slev_le_lev.trans_lt hpl)
    have h5 := R.w_le_H hoy
    linarith
  refine ⟨?_, h2⟩
  by_contra h3
  have h4 := not_le.mp h3
  rw [slev_of_lt h4] at h2
  have h5 := v_eq_inn (R := R) (σ := σ) (p := y)
  have h6 : R.v σ p ≤ 0 := by
    rw [v_eq_lev_mul hop]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (R.H_pos σ p).le
  have h7 := (abs_le.mp (abs_v_sub_le_dist σ y p)).2
  nlinarith

theorem inner_sites (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) {Z : Finset (Site L)}
    (hZ : Z ∈ innerTerms R σ F) {y : Site L} (hy : y ∈ Z) : R.innerLev σ y < R.lev σ y ∧ R.slev σ y ≤ 1 := by
  have hm := R.hmax_pos
  obtain ⟨hw1, hw2, -⟩ := R.scales_real
  obtain ⟨hZF, ⟨p, hp, hpl⟩, h1⟩ := mem_filter.mp hZ
  have hocc : ∀ p ∈ Z, R.Occ σ p := fun p hp => h.occ p (h.inside Z hZF hp)
  have h2 : ∀ p ∈ Z, -1 ≤ R.lev σ p := fun p hp => by
    by_contra h3
    exact h1 ⟨hocc, p, hp, not_le.mp h3⟩
  have h3 : R.innerLev σ p < -1 := (min_lt_iff.mp hpl).resolve_left (not_lt.mpr (h2 p hp))
  have hd : (Site.dist y p : ℝ) ≤ ρ₀ := by exact_mod_cast h.diam Z hZF y hy p hp
  have hw' : 200 * (ρ₀ : ℝ) < R.w := by exact_mod_cast hw
  have h4 := (abs_le.mp (abs_v_sub_le_dist σ y p)).1
  have h5 := v_eq_inn (R := R) (σ := σ) (p := p)
  have h6 := v_eq_inn (R := R) (σ := σ) (p := y)
  have h7 : R.innerLev σ y ≤ 1 := by
    by_contra h8
    have h8 := not_le.mp h8
    nlinarith
  refine ⟨?_, slev_le_inn.trans h7⟩
  by_contra h8
  have h9 := v_le_of_arc (hocc y hy) (not_lt.mp h8)
  nlinarith

/-- The terms above level `-1` are ordinary terms. -/
theorem sum_upper (h : RingTerms H R σ D F Φ Λ) :
    ∑ e ∈ F.disjSum univ with ¬ ∃ x ∈ sp D Λ e, (R.ringSectors σ D).lev x < -1, tm H D Φ e =
      restrict D (∑ Z ∈ ringTerms R σ F, H.term Z) := by
  rw [sum_filter, sum_disjSum, map_sum, ringTerms, sum_filter]
  have h1 : ∀ c, (if ¬ ∃ x ∈ sp D Λ (.inr c), (R.ringSectors σ D).lev x < -1 then tm H D Φ (.inr c)
      else 0) = 0 := fun c => by
    obtain ⟨p, hp⟩ := h.deep_nonempty c
    refine if_neg (not_not_intro ⟨⟨p, h.deep_inside c hp⟩, mem_subtype.mpr hp, ?_⟩)
    have h2 := (RingData.inner_of_deep (h.deep c p hp)).2.2
    change R.slev σ p < -1
    linarith
  rw [sum_eq_zero fun c _ => h1 c, add_zero]
  refine sum_congr rfl fun Z hZ => if_congr (not_congr ⟨?_, ?_⟩) rfl rfl
  · rintro ⟨x, hx, h2⟩
    exact ⟨x, mem_subtype.mp hx, h2⟩
  · rintro ⟨p, hp, h2⟩
    exact ⟨⟨p, h.inside Z hZ hp⟩, mem_subtype.mpr hp, h2⟩

/-- The terms that reach below level `-1` are the outer terms, the inner terms and the failures. -/
theorem sum_lower (h : RingTerms H R σ D F Φ Λ) :
    ∑ e ∈ F.disjSum univ with ∃ x ∈ sp D Λ e, (R.ringSectors σ D).lev x < -1, tm H D Φ e =
      restrict D (∑ Z ∈ F with R.IsOuter σ Z, H.term Z) +
        restrict D (∑ Z ∈ innerTerms R σ F, H.term Z + ∑ c, Φ c) := by
  rw [sum_filter, sum_disjSum, map_add, map_sum, map_sum, map_sum, ← add_assoc]
  have h1 : ∀ c, (if ∃ x ∈ sp D Λ (.inr c), (R.ringSectors σ D).lev x < -1 then tm H D Φ (.inr c)
      else 0) = restrict D (Φ c) := fun c => by
    obtain ⟨p, hp⟩ := h.deep_nonempty c
    refine if_pos ⟨⟨p, h.deep_inside c hp⟩, mem_subtype.mpr hp, ?_⟩
    have h2 := (RingData.inner_of_deep (h.deep c p hp)).2.2
    change R.slev σ p < -1
    linarith
  rw [sum_congr rfl fun c _ => h1 c]
  congr 1
  rw [innerTerms, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun Z hZ => ?_
  have h2 : (∃ x ∈ sp D Λ (.inl Z), (R.ringSectors σ D).lev x < -1) ↔ ∃ p ∈ Z, R.slev σ p < -1 := by
    constructor
    · rintro ⟨x, hx, h2⟩
      exact ⟨x, mem_subtype.mp hx, h2⟩
    · rintro ⟨p, hp, h2⟩
      exact ⟨⟨p, h.inside Z hZ hp⟩, mem_subtype.mpr hp, h2⟩
  by_cases h3 : R.IsOuter σ Z
  · rw [if_pos (h2.mpr (slev_of_outer h3)), if_pos h3, if_neg fun h4 => h4.2 h3, add_zero]
    rfl
  · by_cases h4 : ∃ p ∈ Z, R.slev σ p < -1
    · rw [if_pos (h2.mpr h4), if_neg h3, if_pos ⟨h4, h3⟩, zero_add]
      rfl
    · rw [if_neg fun h5 => h4 (h2.mp h5), if_neg h3, if_neg fun h5 => h4 h5.1, zero_add]

/-- The sum of all terms on the sites in `D`. -/
theorem sum_all (H : Interaction L q ρ₀ b) (D : Finset (Site L)) (F : Finset (Finset (Site L)))
    (Φ : κ → Op (Site L) q) :
    ∑ e ∈ F.disjSum univ, tm H D Φ e = restrict D (∑ Z ∈ F, H.term Z + ∑ c, Φ c) := by
  rw [sum_disjSum, map_add, map_sum, map_sum]
  rfl

end RingTerms

namespace RingTerms
open RingData RingMarkov Reg

variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {R : RingData L} {σ : R.Choice}
  {D : Finset (Site L)} {F : Finset (Finset (Site L))} {κ : Type*} [Fintype κ] {Φ : κ → Op (Site L) q}
  {Λ : κ → Finset (Site L)}

/-! ### The registers of the replacements -/

/-- The sites of the torus, inside of a larger family of registers. -/
abbrev torus (D : Finset (Site L)) : Site L ↪ Site L ⊕ (D × Bool) := Function.Embedding.inl

/-- **The place of the registers of the replacements.** The sites of the arcs stay where they are, and their
copies are stored in the rooms by the map `φ`. The registers of the inner sector are moved to additional
registers, so that the rooms are free. -/
def regEmb (hD : ∀ p ∈ D, R.Occ σ p) {φ : Site L → Site L} (hφ : ∀ a, ∀ p ∈ R.band σ a, φ p ∈ R.room a)
    (hinj : Set.InjOn φ {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30}) :
    (R.ringSectors σ D).replRegs ↪ Site L ⊕ (D × Bool) where
  toFun p := if R.lev σ p.1.1 ≤ R.innerLev σ p.1.1 then .inl (if p.1.2 then φ p.1.1 else p.1.1) else .inr p.1
  inj' := by
    have copyLev : ∀ {x : D} (h : (x, true) ∈ (R.ringSectors σ D).replRegs), R.lev σ x ≤ R.innerLev σ x →
        R.Occ σ x ∧ |R.lev σ x| ≤ 30 := fun {x} h h1 => by
      have h2 : -6 ≤ R.slev σ x ∧ R.slev σ x ≤ 6 := by
        rcases mem_union.mp h with h3 | h3
        · exact absurd (mem_orig.mp h3).2 (by simp)
        · exact (mem_filter_univ x).mp (mem_copy.mp h3).1
      rw [slev_of_le h1] at h2
      exact ⟨hD x x.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    -- a copy in a room is not a site of an arc
    have cross : ∀ {x y : D}, (x, true) ∈ (R.ringSectors σ D).replRegs → R.lev σ x ≤ R.innerLev σ x →
        R.lev σ y ≤ R.innerLev σ y → φ x ≠ y := fun {x y} h h1 h2 h3 => by
      obtain ⟨h4, h5⟩ := copyLev h h1
      have h6 := hφ (R.sec x) x (mem_band.mpr ⟨h4, h5, rfl⟩)
      have h7 := (RingData.inner_of_deep (v_ge_of_room (σ := σ) h6)).2.1
      rw [h3, ssec_eq_inr_iff] at h7
      linarith
    rintro ⟨⟨x, c⟩, hx⟩ ⟨⟨y, d⟩, hy⟩ h
    dsimp only at h
    by_cases h1 : R.lev σ x ≤ R.innerLev σ x <;> by_cases h2 : R.lev σ y ≤ R.innerLev σ y
    · rw [if_pos h1, if_pos h2] at h
      have h3 := Sum.inl_injective h
      cases c <;> cases d
      · have h4 : x = y := Subtype.ext h3
        subst h4
        rfl
      · exact absurd h3.symm (cross hy h2 h1)
      · exact absurd h3 (cross hx h1 h2)
      · have h4 : x = y := Subtype.ext (hinj (copyLev hx h1) (copyLev hy h2) h3)
        subst h4
        rfl
    · rw [if_pos h1, if_neg h2] at h
      cases h
    · rw [if_neg h1, if_pos h2] at h
      cases h
    · rw [if_neg h1, if_neg h2] at h
      exact Subtype.ext (Sum.inr_injective h)

section Fields
variable {hD : ∀ p ∈ D, R.Occ σ p} {φ : Site L → Site L} {hφ : ∀ a, ∀ p ∈ R.band σ a, φ p ∈ R.room a}
  {hinj : Set.InjOn φ {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30}}

theorem mem_fieldRegs {i : R.Arc ⊕ Unit} {x : D} {c : Bool}
    (h : (x, c) ∈ (R.ringSectors σ D).fieldRegs i) : R.ssec σ x = i ∧ |R.slev σ x| ≤ 10 ∧
      (c = true → |R.slev σ x| ≤ 6) := by
  rcases mem_union.mp h with h1 | h1
  · obtain ⟨h2, h3⟩ := mem_orig.mp h1
    obtain ⟨h4, h5⟩ := Sectors.mem_block.mp h2
    simp only at h3
    exact ⟨h4, abs_le.mpr h5, fun h6 => by rw [h3] at h6; cases h6⟩
  · obtain ⟨h2, -⟩ := mem_copy.mp h1
    obtain ⟨h4, h5⟩ := Sectors.mem_block.mp h2
    have h6 : |R.slev σ x| ≤ 6 := abs_le.mpr h5
    exact ⟨h4, h6.trans (by norm_num), fun _ => h6⟩

/-- The registers of the field on an arc, on the torus. -/
def arcEmb (hD : ∀ p ∈ D, R.Occ σ p) (hφ : ∀ a, ∀ p ∈ R.band σ a, φ p ∈ R.room a)
    (hinj : Set.InjOn φ {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30}) (a : R.Arc) :
    (R.ringSectors σ D).fieldRegs (.inl a) ↪ Site L where
  toFun p := if p.1.2 then φ p.1.1 else p.1.1
  inj' x y h := by
    have h1 : ∀ p : (R.ringSectors σ D).fieldRegs (.inl a),
        (R.ringSectors σ D).fieldEmb (regEmb hD hφ hinj) (.inl a) p =
          Sum.inl (if p.1.2 then φ p.1.1 else (p.1.1 : Site L)) := fun p =>
      if_pos (ssec_eq_inl_iff.mp (mem_fieldRegs p.2).1).1
    refine ((R.ringSectors σ D).fieldEmb (regEmb hD hφ hinj) (.inl a)).injective ?_
    rw [h1, h1]
    exact congrArg Sum.inl h

theorem arcEmb_trans (a : R.Arc) : (arcEmb hD hφ hinj a).trans (torus D) =
    (R.ringSectors σ D).fieldEmb (regEmb hD hφ hinj) (.inl a) := by
  ext1 p
  exact (if_pos (ssec_eq_inl_iff.mp (mem_fieldRegs p.2).1).1).symm

/-- The registers of the field on an arc are sites of the band and of the room, so they belong to the support
`R.fld σ a` of the field. -/
theorem arcEmb_mem (a : R.Arc) (p : (R.ringSectors σ D).fieldRegs (.inl a)) :
    arcEmb hD hφ hinj a p ∈ R.fld σ a := by
  obtain ⟨⟨x, c⟩, hx⟩ := p
  obtain ⟨h1, h2, h3⟩ := mem_fieldRegs hx
  obtain ⟨h4, h5⟩ := ssec_eq_inl_iff.mp h1
  rw [slev_of_le h4] at h2 h3
  have h6 := hD x x.2
  cases c
  · exact band_union_room_subset_fld σ a (mem_union_left _ (mem_band.mpr ⟨h6, h2.trans (by norm_num), h5⟩))
  · exact band_union_room_subset_fld σ a (mem_union_right _
      (hφ a x (mem_band.mpr ⟨h6, (h3 rfl).trans (by norm_num), h5⟩)))

end Fields

/-! ### The comparison for the separate fields -/

/-- The sites of the arcs up to level one. -/
def outerSites (R : RingData L) (σ : R.Choice) (D : Finset (Site L)) : Finset (Site L) :=
  {p ∈ D | R.lev σ p ≤ R.innerLev σ p ∧ R.slev σ p ≤ 1}

/-- The sites of the inner sector up to level one. -/
def innerSites (R : RingData L) (σ : R.Choice) (D : Finset (Site L)) : Finset (Site L) :=
  {p ∈ D | R.innerLev σ p < R.lev σ p ∧ R.slev σ p ≤ 1}

theorem supportedOn_outer (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) :
    SupportedOn (outerSites R σ D) (∑ Z ∈ F with R.IsOuter σ Z, H.term Z) :=
  SupportedOn.sum fun Z hZ => (H.support Z).mono fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨h.inside Z h1 hp, h.outer_sites hw h1 h2 hp⟩

theorem supportedOn_inner (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) :
    SupportedOn (innerSites R σ D) (∑ Z ∈ innerTerms R σ F, H.term Z + ∑ c, Φ c) := by
  refine (SupportedOn.sum fun Z hZ => (H.support Z).mono fun p hp => ?_).add
    (SupportedOn.sum fun c _ => (h.supp c).mono fun p hp => ?_)
  · exact mem_filter.mpr ⟨h.inside Z (mem_filter.mp hZ).1 hp, h.inner_sites hw hZ hp⟩
  · obtain ⟨h1, h2, h3⟩ := RingData.inner_of_deep (h.deep c p hp)
    exact mem_filter.mpr ⟨h.deep_inside c hp, ssec_eq_inr_iff.mp h2, by linarith⟩

variable [NeZero q]

local notation "gR" => RingData.ringSectors R σ D

omit [NeZero q] in
/-- The fields of all sectors, on the torus and on the additional registers. -/
theorem sum_fields (hD : ∀ p ∈ D, R.Occ σ p) {φ : Site L → Site L}
    (hφ : ∀ a, ∀ p ∈ R.band σ a, φ p ∈ R.room a)
    (hinj : Set.InjOn φ {p | R.Occ σ p ∧ |R.lev σ p| ≤ 30}) (P : ∀ i, Op ((gR).fieldRegs i) q) :
    ∑ i, push ((gR).fieldEmb (regEmb hD hφ hinj) i) (P i) =
      push (torus D) (∑ a, push (arcEmb hD hφ hinj a) (P (.inl a))) +
        push ((gR).fieldEmb (regEmb hD hφ hinj) (.inr ())) (P (.inr ())) := by
  have h1 : ∀ a, push ((gR).fieldEmb (regEmb hD hφ hinj) (.inl a)) (P (.inl a)) =
      push (torus D) (push (arcEmb hD hφ hinj a) (P (.inl a))) := fun a => by
    rw [push_push, arcEmb_trans]
  refine (Fintype.sum_sum_type fun i => push ((gR).fieldEmb (regEmb hD hφ hinj) i) (P i)).trans ?_
  rw [map_sum, sum_congr rfl fun a _ => h1 a]
  exact congrArg _ (Fintype.sum_unique _)

/-- The comparison for the replacements, for operators `Out` in the arcs and `Inn` in the inner sector. -/
theorem fields_aux (hD : ∀ p ∈ D, R.Occ σ p) {Out Inn Bp Bm : Op (Site L) q} (herO : Out.IsHermitian)
    (herI : Inn.IsHermitian) (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian)
    (sO : SupportedOn (outerSites R σ D) Out) (sI : SupportedOn (innerSites R σ D) Inn)
    (sBp : SupportedOn (outerSites R σ D) Bp) (sBm : SupportedOn (outerSites R σ D) Bm) {η₀ H₀ : ℝ}
    (hop : ∀ P : R.Arc → Op (Site L) q,
      (∀ a, (P a).IsHermitian ∧ SupportedOn (R.fld σ a) (P a) ∧ ‖P a‖ ≤ H₀) →
      Reg.pressure (Out - ∑ a, P a + Bm) - η₀ ≤ Reg.pressure (Out - ∑ a, P a + Bp))
    (P : ∀ i, Op ((gR).fieldRegs i) q) (hP : ∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) :
    Reg.pressure ((gR).replaced (S := fun _ : D => Fin q)
        (restrict (gR).A (restrict D Out + restrict D Inn + restrict D Bm : Op D q)) P) - η₀ ≤
      Reg.pressure ((gR).replaced (S := fun _ : D => Fin q)
        (restrict (gR).A (restrict D Out + restrict D Inn + restrict D Bp : Op D q)) P) := by
  classical
  obtain ⟨φ, hφ, hinj⟩ := exists_copies (R := R) σ
  have herA : ∀ {T : Op (Site L) q}, T.IsHermitian →
      (restrict (gR).A (restrict D Out + restrict D Inn + restrict D T : Op D q)).IsHermitian := fun hT =>
    restrict_isHermitian _ (((restrict_isHermitian D herO).add (restrict_isHermitian D herI)).add
      (restrict_isHermitian D hT))
  refine ((gR).pressure_replaced_le_iff (regEmb hD hφ hinj) (herA hBp) (herA hBm) fun i => (hP i).1).mpr ?_
  -- the place of the sites
  have hsub : ∀ {Z : Finset (Site L)}, (∀ p ∈ Z, R.slev σ p ≤ 1) → Z.subtype (· ∈ D) ⊆ (gR).A :=
    fun hZ x hx => Sectors.mem_A.mpr (hZ x (mem_subtype.mp hx))
  have hO1 : ∀ p ∈ outerSites R σ D, R.slev σ p ≤ 1 := fun p hp => (mem_filter.mp hp).2.2
  have eO : ∀ {T : Op (Site L) q}, SupportedOn (outerSites R σ D) T →
      push ((gR).siteEmb (regEmb hD hφ hinj)) (restrict (gR).A (restrict D (Out + T) : Op D q)) =
        push (torus D) (Out + T) := by
    intro T hT
    have s1 : SupportedOn (outerSites R σ D) (Out + T) := sO.add hT
    have e1 := push_restrict (A := (gR).A) (CorridorPressure.supportedOn_restrict D s1) (hsub hO1)
      ((gR).siteEmb (regEmb hD hφ hinj)) ((incl D).trans (torus D)) fun x hx =>
        if_pos (c := R.lev σ x ≤ R.innerLev σ x) (mem_filter.mp (mem_subtype.mp hx)).2.1
    rw [e1, ← push_push, push_subtype_restrict (s1.mono (filter_subset _ _))]
  -- the fields
  obtain ⟨P', hP'def⟩ : ∃ P' : R.Arc → Op (Site L) q, ∀ a, P' a = push (arcEmb hD hφ hinj a) (P (.inl a)) :=
    ⟨_, fun a => rfl⟩
  have hP' : ∀ a, (P' a).IsHermitian ∧ SupportedOn (R.fld σ a) (P' a) ∧ ‖P' a‖ ≤ H₀ := fun a => by
    rw [hP'def]
    refine ⟨push_isHermitian _ (hP (.inl a)).1, (supportedOn_push _ (SupportedOn.univ _)).mono fun x hx => ?_,
      (norm_push _ _).le.trans (hP (.inl a)).2⟩
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact arcEmb_mem a y
  have eP : ∑ i, push ((gR).fieldEmb (regEmb hD hφ hinj) i) (P i) = push (torus D) (∑ a, P' a) +
      push ((gR).fieldEmb (regEmb hD hφ hinj) (.inr ())) (P (.inr ())) := by
    rw [sum_fields hD hφ hinj P, sum_congr rfl fun a _ => (hP'def a).symm]
  -- the common part on the other registers
  obtain ⟨Com, hCom⟩ : ∃ Com, Com = push ((gR).siteEmb (regEmb hD hφ hinj))
      (restrict (gR).A (restrict D Inn : Op D q)) -
        push ((gR).fieldEmb (regEmb hD hφ hinj) (.inr ())) (P (.inr ())) := ⟨_, rfl⟩
  have hCom1 : Com.IsHermitian := by
    rw [hCom]
    exact (push_isHermitian _ (restrict_isHermitian _ (restrict_isHermitian D herI))).sub
      (push_isHermitian _ (hP (.inr ())).1)
  have hCom2 : SupportedOn (univ.map (torus D))ᶜ Com := by
    rw [hCom]
    refine ((supportedOn_push _ (CorridorPressure.supportedOn_restrict (gR).A
      (CorridorPressure.supportedOn_restrict D sI))).mono fun x hx => ?_).sub
        ((supportedOn_push _ (SupportedOn.univ (P (.inr ())))).mono fun x hx => ?_)
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      have h1 : R.innerLev σ y.1 < R.lev σ y.1 := (mem_filter.mp (mem_subtype.mp (mem_subtype.mp hy))).2.1
      have h2 : (gR).siteEmb (regEmb hD hφ hinj) y = Sum.inr (y.1, false) := if_neg (not_le.mpr h1)
      rw [h2]
      simp
    · obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      have h1 : R.innerLev σ y.1.1 < R.lev σ y.1.1 := ssec_eq_inr_iff.mp (mem_fieldRegs y.2).1
      have h2 : (gR).fieldEmb (regEmb hD hφ hinj) (.inr ()) y = Sum.inr y.1 := if_neg (not_le.mpr h1)
      rw [h2]
      simp
  have key : ∀ {T : Op (Site L) q}, SupportedOn (outerSites R σ D) T →
      push ((gR).siteEmb (regEmb hD hφ hinj))
          (restrict (gR).A (restrict D Out + restrict D Inn + restrict D T : Op D q)) -
        ∑ i, push ((gR).fieldEmb (regEmb hD hφ hinj) i) (P i) =
      push (torus D) (Out - ∑ a, P' a + T) + Com := by
    intro T hT
    have e1 : (restrict D Out + restrict D Inn + restrict D T : Op D q) =
        restrict D (Out + T) + restrict D Inn := by rw [map_add]; abel
    rw [e1, map_add, map_add, eO hT, eP, hCom, map_add, map_add, map_sub]
    abel
  have her : ∀ {T : Op (Site L) q}, T.IsHermitian → (Out - ∑ a, P' a + T).IsHermitian := fun hT =>
    (herO.sub (EvoAux.isHermitian_sum fun a _ => (hP' a).1)).add hT
  rw [key sBm, key sBp]
  refine (pressure_add_le_iff (push_isHermitian _ (her hBm)) (push_isHermitian _ (her hBp)) hCom1
    (supportedOn_push _ (SupportedOn.univ _)) (supportedOn_push _ (SupportedOn.univ _)) hCom2).mpr ?_
  exact (pressure_push_le_iff (torus D) (her hBm) (her hBp)).mpr (hop P' hP')

/-- **The comparison for the replacements follows from the one for the opened Hamiltonians.** The terms and
the field in the inner sector are common to both sides, and they act on other registers. -/
theorem fields_of_opened (h : RingTerms H R σ D F Φ Λ) (hw : (200 * ρ₀ : ℕ) < R.w) {Bp Bm : Op (Site L) q}
    (hBp : Bp.IsHermitian) (hBm : Bm.IsHermitian) {J : Finset (Site L)} (hJD : J ⊆ D)
    (hJ : ∀ p ∈ J, R.r + 1000 * R.hmax ≤ R.rho p) (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm)
    {η₀ H₀ : ℝ} (hop : ∀ P : R.Arc → Op (Site L) q,
      (∀ a, (P a).IsHermitian ∧ SupportedOn (R.fld σ a) (P a) ∧ ‖P a‖ ≤ H₀) →
      Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bm) - η₀ ≤
        Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bp))
    (P : ∀ i, Op ((gR).fieldRegs i) q) (hP : ∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) :
    Reg.pressure ((gR).replaced (S := fun _ : D => Fin q) (restrict (gR).A
        (∑ e ∈ F.disjSum univ with ∃ x ∈ sp D Λ e, (gR).lev x < -1, tm H D Φ e + restrict D Bm)) P) - η₀ ≤
      Reg.pressure ((gR).replaced (S := fun _ : D => Fin q) (restrict (gR).A
        (∑ e ∈ F.disjSum univ with ∃ x ∈ sp D Λ e, (gR).lev x < -1, tm H D Φ e + restrict D Bp)) P) := by
  have hJO : J ⊆ outerSites R σ D := fun p hp => by
    obtain ⟨-, h1, h2⟩ := arc_of_far (σ := σ) (hJ p hp)
    exact mem_filter.mpr ⟨hJD hp, (ssec_eq_inl_iff.mp h1).1, by linarith⟩
  rw [h.sum_lower]
  exact fields_aux h.occ (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z)
    ((EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add (EvoAux.isHermitian_sum fun c _ => h.herm c))
    hBp hBm (h.supportedOn_outer hw) (h.supportedOn_inner hw) (sBp.mono hJO) (sBm.mono hJO) hop P hP

end RingTerms

open Reg

/-! ### Reference states -/

/-- **Reference states for the ordinary Hamiltonians of `H`**, Section 12.5, Eqs. (285) and (286). Let `F`
be a family of terms inside `C`, which has at most `n` sites, and let `M` contain the `m`-neighborhood of
`J` in `C`. Then there is a reference state on `C` with a channel from `M` to `C` that preserves `J`, up to
the error `ε`. The logarithm of its marginal on `M` has size at most `cs (#C + 1)`, and it depends on the
sites in `D₀` only by `cs (#D₀ + 1)`. -/
def HasReference {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) (m : ℕ) (n ε cs : ℝ) : Prop :=
  ∀ (F : Finset (Finset (Site L))) {C M J D₀ : Finset (Site L)} (hMC : M ⊆ C) (hJM : J ⊆ M),
    (∀ Z ∈ F, Z.Nonempty ∧ Z ⊆ C) → (∀ x ∈ J, ∀ y ∈ C \ M, m < Site.dist x y) → D₀ ⊆ M → (#C : ℝ) ≤ n →
    ∃ (κ : Type) (_ : Fintype κ) (ℓ : Op C q) (ℓM : Op M q) (T : κ → Matrix (Word C q) (Word M q) ℂ),
      StripReference (R := fun _ : Site L => Fin q) hMC hJM D₀ (restrict C (∑ Z ∈ F, H.term Z)) ℓ ℓM T
        ε (cs * (#C + 1)) (cs * (#D₀ + 1))

/-- Reference states with weaker bounds. -/
theorem HasReference.mono {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {m : ℕ}
    {n n' ε ε' cs cs' : ℝ} (h : HasReference H m n ε cs) (hn : n' ≤ n) (hε : ε ≤ ε') (hcs : cs ≤ cs') :
    HasReference H m n' ε' cs' := fun F _ _ _ _ hMC hJM h1 h2 h3 h4 => by
  obtain ⟨κ, hκ, ℓ, ℓM, T, h5⟩ := h F hMC hJM h1 h2 h3 (h4.trans hn)
  exact ⟨κ, hκ, ℓ, ℓM, T, SeparationReference.stripReference_mono h5 hε
    (mul_le_mul_of_nonneg_right hcs (by positivity)) (mul_le_mul_of_nonneg_right hcs (by positivity))⟩

namespace RingData

/-- A bound for the number of sites within `401 hmax` of the centers of the openings. -/
def nearCount {L : ℕ} (R : RingData L) : ℕ := 4 * R.K * (802 * R.hmax + 1) ^ 2

end RingData

namespace RingTerms
open RingData RingMarkov

variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {R : RingData L} {σ : R.Choice}
  {D : Finset (Site L)} {F : Finset (Finset (Site L))} {κ : Type*} [Fintype κ] {Φ : κ → Op (Site L) q}
  {Λ : κ → Finset (Site L)}

local notation "gR" => RingData.ringSectors R σ D

/-! ### Numbers of sites and norms -/

theorem card_near_le (S : Finset D) (hS : ∀ x ∈ S, R.z σ x ≤ 401 * R.hmax) : #S ≤ R.nearCount := by
  have h1 : #(S.map (incl D)) ≤ #{p : Site L | R.z σ p ≤ 401 * R.hmax} := card_le_card fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    exact (mem_filter_univ _).mpr (hS x hx)
  rw [card_map] at h1
  refine h1.trans ((R.card_z_le σ _).trans_eq ?_)
  rw [nearCount]
  ring

theorem card_C_le : #(gR).C ≤ 9 * R.r ^ 2 := by
  have h1 : #((gR).C.map (incl D)) ≤ #{p : Site L | -40 < R.lev σ p} := card_le_card fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    have h2 : -1 ≤ R.slev σ x := Sectors.mem_C.mp hx
    have h3 := slev_le_lev (R := R) (σ := σ) (p := x)
    exact (mem_filter_univ _).mpr (by change -40 < R.lev σ x; linarith)
  rw [card_map] at h1
  exact h1.trans (R.card_lev_gt_le σ)

/-- The total norm of all terms. -/
theorem sum_norm_le (h : RingTerms H R σ D F Φ Λ) :
    ∑ e ∈ F.disjSum univ, ‖tm H D Φ e‖ ≤ b * #D + ∑ c, ‖Φ c‖ := by
  rw [sum_disjSum]
  refine add_le_add ?_ (sum_le_sum fun c _ => norm_restrict_le D (Φ c))
  calc ∑ Z ∈ F, ‖tm H D Φ (.inl Z)‖ ≤ ∑ Z ∈ F, ∑ p ∈ D with p ∈ Z, ‖H.term Z‖ := by
        refine sum_le_sum fun Z hZ => (norm_restrict_le D (H.term Z)).trans ?_
        obtain ⟨p, hp⟩ := h.nonempty Z hZ
        exact single_le_sum (f := fun _ => ‖H.term Z‖) (fun _ _ => norm_nonneg _)
          (mem_filter.mpr ⟨h.inside Z hZ hp, hp⟩)
    _ = ∑ p ∈ D, ∑ Z ∈ F with p ∈ Z, ‖H.term Z‖ := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ p ∈ D, b := sum_le_sum fun p _ => (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (subset_univ F)) fun _ _ _ => norm_nonneg _).trans (H.strength p)
    _ = b * #D := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ### The comparison for a fixed choice of the openings -/

variable [NeZero q]

/-- **The comparison of pressures for a fixed choice of the openings**, with explicit errors. The
Hamiltonian consists of the ordinary terms `F` that do not touch the openings, of the additions `Φ` of the
failed squares, and of an operator `B⁺` or `B⁻` far outside of the ring. If the pressures of the opened
Hamiltonians are ordered up to `η₀` for all separate fields of norm at most `H₀`, then so are those of the
full Hamiltonians. The near sites are counted by `R.nearCount`, and `m ≤ hmax / 2` is the margin of the
reference state. -/
theorem pressure_le (h : RingTerms H R σ D F Φ Λ) {Bp Bm : Op (Site L) q} (hBp : Bp.IsHermitian)
    (hBm : Bm.IsHermitian) {J : Finset (Site L)} (hJD : J ⊆ D) (hJ : ∀ p ∈ J, R.r + 1000 * R.hmax ≤ R.rho p)
    (sBp : SupportedOn J Bp) (sBm : SupportedOn J Bm) {n₁ n₂ m : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hw : 1200 * n₂ * ρ₀ < R.w) (hh : 6 * n₁ * ρ₀ < R.hmax) (hm : 2 * m ≤ R.hmax) {nC εr cs : ℝ}
    (href : HasReference H m nC εr cs) (hnC : 9 * (R.r : ℝ) ^ 2 ≤ nC) (hcs : 0 ≤ cs) {Λs Λ₀ Λ₁ B₀ : ℝ}
    (h1 : 1 ≤ Λ₀) (h2 : Λ₀ ≤ Λs) (h5 : 4 * (R.K : ℝ) + 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λs)
    (hnear : R.nearCount * Real.log q ≤ Λ₀) (hnear' : cs * (R.nearCount + 1) ≤ Λ₀)
    (hdim : #D * Real.log q ≤ Λs) (hC : cs * (9 * (R.r : ℝ) ^ 2 + 1) ≤ Λs)
    (hnorm : b * #D + ∑ c, ‖Φ c‖ + B₀ ≤ Λs) (nBp : ‖Bp‖ ≤ B₀) (nBm : ‖Bm‖ ≤ B₀) {η₀ H₀ : ℝ} (hH₀ : 0 < H₀)
    (hop : ∀ P : R.Arc → Op (Site L) q,
      (∀ a, (P a).IsHermitian ∧ SupportedOn (R.fld σ a) (P a) ∧ ‖P a‖ ≤ H₀) →
      Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bm) - η₀ ≤
        Reg.pressure (∑ Z ∈ F with R.IsOuter σ Z, H.term Z - ∑ a, P a + Bp)) {ε₀ ε₀' : ℝ}
    (hε₀ : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b R.nearCount #D (1 / (3 * n₂)) (R.w / 200) R.hmax ≤ ε₀)
    (hε₀' : markovError q ((2 * ρ₀ + 1) ^ 2) ρ₀ b 0 #D (min (1 / (3 * n₁)) (1 / (3 * n₂))) R.hmax R.hmax ≤
      ε₀') :
    Reg.pressure (∑ Z ∈ F, H.term Z + ∑ c, Φ c + Bm) - η₀ - ε₀ -
      8000 * (2 * Λs * √εr + Λ₁ * ((Λs / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λs) * ε₀ ^ (1 / 112000 : ℝ) +
        Λs ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤
      Reg.pressure (∑ Z ∈ F, H.term Z + ∑ c, Φ c + Bp) := by
  classical
  have hmp := R.hmax_pos
  have hb := Restoration.strength_nonneg H
  have hw' : 200 * ρ₀ < R.w := by
    refine lt_of_le_of_lt ?_ hw
    calc 200 * ρ₀ ≤ 1200 * n₂ * ρ₀ := Nat.mul_le_mul_right _ (by omega)
      _ = _ := rfl
  have HT := h.heightTerms hw'
  -- the regions
  set M : Finset D := {y ∈ (gR).C | ∃ x ∈ (gR).A ∩ (gR).C, Site.dist x.1 y.1 ≤ m} with hMdef
  set Q : Finset D := {y ∈ M | R.slev σ y ≤ 2} with hQdef
  set D₀ : Finset D := {y ∈ M | R.z σ y ≤ 401 * R.hmax} with hD₀def
  have hMC : M ⊆ (gR).C := filter_subset _ _
  have hQM : Q ⊆ M := filter_subset _ _
  have hD₀M : D₀ ⊆ M := filter_subset _ _
  have hJQ : (gR).A ∩ (gR).C ⊆ Q := fun x hx => by
    have h3 : R.slev σ x ≤ 1 := Sectors.mem_A.mp (mem_inter.mp hx).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).2, x, hx, ?_⟩, by linarith⟩
    rw [Site.dist_self]
    exact Nat.zero_le _
  have hm' : 2 * (m : ℝ) ≤ R.hmax := by exact_mod_cast hm
  have hDQ : M \ D₀ ⊆ Q := fun y hy => by
    obtain ⟨hyM, hyD⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨hyM, ?_⟩
    obtain ⟨-, x, hx, hd⟩ := mem_filter.mp hyM
    have hzy : 401 * R.hmax < R.z σ y := not_le.mp fun h3 => hyD (mem_filter.mpr ⟨hyM, h3⟩)
    have h3 : R.slev σ x ≤ 1 := Sectors.mem_A.mp (mem_inter.mp hx).1
    have h4 : -1 ≤ R.slev σ x := Sectors.mem_C.mp (mem_inter.mp hx).2
    have hd' : (Site.dist x.1 y.1 : ℝ) ≤ m := by exact_mod_cast hd
    have h6 := abs_le.mp (abs_v_sub_le_dist σ x.1 y.1)
    have hzx : 400 * R.hmax ≤ R.w + R.z σ x := by
      have h7 := R.z_le_add σ y.1 x.1
      have h8 := supDist_le_dist y.1 x.1
      rw [Site.dist_comm] at h8
      omega
    have hHx := H_eq_hmax hzx
    have hHy : R.H σ y = R.hmax := H_eq_hmax (by omega)
    rcases le_or_gt (R.lev σ x) (R.innerLev σ x) with h7 | h7
    · rw [slev_of_le h7] at h3
      have h8 : R.v σ x ≤ R.hmax := by
        rw [v_eq_lev_mul (h.occ x x.2), hHx]
        nlinarith
      have h9 : R.lev σ y ≤ 2 := by
        rw [lev_of_occ (h.occ y y.2), hHy, div_le_iff₀ hmp]
        linarith
      exact slev_le_lev.trans h9
    · rw [slev_of_lt h7] at h3
      have h8 := v_eq_inn (R := R) (σ := σ) (p := x.1)
      have h9 := v_eq_inn (R := R) (σ := σ) (p := y.1)
      have h10 : R.innerLev σ y ≤ 2 := by
        by_contra h11
        have h11 := not_le.mp h11
        nlinarith
      exact slev_le_inn.trans h10
  have hQD : Q ∩ R.nearSites σ D ⊆ D₀ := fun y hy => by
    obtain ⟨h3, h4⟩ := mem_inter.mp hy
    have h5 : R.z σ y ≤ 400 * R.hmax := (mem_filter_univ y).mp h4
    exact mem_filter.mpr ⟨hQM h3, by omega⟩
  -- the reference state
  set X : Op (Site L) q := ∑ Z ∈ ringTerms R σ F, H.term Z with hX
  have hZC : ∀ Z ∈ ringTerms R σ F, Z ⊆ (gR).C.map (incl D) := fun Z hZ p hp => by
    obtain ⟨h3, h4⟩ := mem_filter.mp hZ
    refine mem_map.mpr ⟨⟨p, h.inside Z h3 hp⟩, Sectors.mem_C.mpr ?_, rfl⟩
    by_contra h5
    exact h4 ⟨p, hp, not_le.mp h5⟩
  have hXC : SupportedOn ((gR).C.map (incl D)) X := SupportedOn.sum fun Z hZ => (H.support Z).mono (hZC Z hZ)
  have hcC : (#((gR).C.map (incl D)) : ℝ) ≤ 9 * (R.r : ℝ) ^ 2 := by
    rw [card_map]
    exact_mod_cast card_C_le (R := R) (σ := σ) (D := D)
  obtain ⟨κ₀, hκ₀, ℓ, ℓM, T, hs⟩ := exists_reference_restrict hMC (hJQ.trans hQM) hXC
    (href (ringTerms R σ F) (D₀ := D₀.map (incl D)) (map_subset_map.mpr hMC)
      (map_subset_map.mpr (hJQ.trans hQM)) (fun Z hZ => ⟨h.nonempty Z (mem_filter.mp hZ).1, hZC Z hZ⟩)
      (fun p hp p' hp' => by
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
        obtain ⟨h3, h4⟩ := mem_sdiff.mp hp'
        obtain ⟨y, hy, rfl⟩ := mem_map.mp h3
        by_contra h5
        exact h4 (mem_map_of_mem _ (mem_filter.mpr ⟨hy, x, hx, not_lt.mp h5⟩)))
      (map_subset_map.mpr hD₀M) (hcC.trans hnC))
  have hs' := SeparationReference.stripReference_mono hs le_rfl
    ((mul_le_mul_of_nonneg_left (add_le_add_left hcC 1) hcs).trans hC) (Λ₀' := Λ₀) (by
      refine (mul_le_mul_of_nonneg_left ?_ hcs).trans hnear'
      rw [card_map]
      have := card_near_le (R := R) (σ := σ) D₀ fun x hx => (mem_filter.mp hx).2
      gcongr)
  rw [hX, ← h.sum_upper] at hs'
  -- sizes
  have hlogq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hNr : (#(R.nearSites σ D) : ℝ) ≤ R.nearCount := by
    exact_mod_cast card_near_le (R.nearSites σ D) fun x hx => ((mem_filter_univ x).mp hx).trans (by omega)
  have hone : (1 : ℝ) ≤ R.nearCount := by
    have h3 : 1 ≤ R.nearCount := Nat.mul_pos (Nat.mul_pos (by norm_num) R.one_le_K) (by positivity)
    exact_mod_cast h3
  have hJ' : ∀ x ∈ J.subtype (· ∈ D), (gR).lev x < -10 := fun x hx => by
    have h3 := (arc_of_far (σ := σ) (hJ x (mem_subtype.mp hx))).2.2
    change R.slev σ x < -10
    linarith
  have hwR : 1200 * (n₂ : ℝ) * ρ₀ < R.w := by exact_mod_cast hw
  have hwh : (R.w : ℝ) ≤ R.hmax := by exact_mod_cast R.w_le
  have hhR : 6 * (n₁ : ℝ) * ρ₀ < R.hmax := by exact_mod_cast hh
  have hcardD : (Fintype.card D : ℝ) = #D := by rw [Fintype.card_coe]
  have hn₂0 : (0 : ℝ) ≤ n₂ * ρ₀ := by positivity
  have key := HT.pressure_le (Bp := (restrict D Bp : Op D q)) (Bm := (restrict D Bm : Op D q))
    (n₁ := n₁) (n₂ := n₂) (Λ := Λs) (Λ₀ := Λ₀) (Λ₁ := Λ₁) (η₀ := η₀) (H₀ := H₀) (ε₀ := ε₀) (ε₀' := ε₀')
    (restrict_isHermitian D hBp) (restrict_isHermitian D hBm)
    (CorridorPressure.supportedOn_restrict D sBp) (CorridorPressure.supportedOn_restrict D sBm) hJ' hn₁ hn₂
    (by linarith) hhR (by linarith) h1 h2
    ((mul_le_mul_of_nonneg_right hNr hlogq).trans hnear)
    ((le_mul_of_one_le_left hlogq hone).trans hnear)
    (le_trans (by linarith [(Nat.cast_nonneg R.K : (0 : ℝ) ≤ R.K)]) h5) h6
    (by
      rw [Fintype.card_sum, R.card_arc, Fintype.card_unit]
      push_cast
      exact h5)
    (by rwa [hcardD])
    ((add_le_add h.sum_norm_le ((norm_restrict_le D Bp).trans nBp)).trans hnorm)
    ((add_le_add h.sum_norm_le ((norm_restrict_le D Bm).trans nBm)).trans hnorm)
    hMC hJQ hQM hDQ hQD (fun x hx => (mem_filter.mp hx).2)
    ((markovError_mono q _ ρ₀ hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNr hcardD.le le_rfl
      le_rfl).trans hε₀)
    (by rw [hcardD]; exact hε₀') hs' hH₀
    (h.fields_of_opened hw' hBp hBm hJD hJ sBp sBm hop)
  rw [sum_all, ← map_add, ← map_add] at key
  -- back to the torus
  have sK : SupportedOn D (∑ Z ∈ F, H.term Z + ∑ c, Φ c) :=
    (SupportedOn.sum fun Z hZ => (H.support Z).mono (h.inside Z hZ)).add
      (SupportedOn.sum fun c _ => (h.supp c).mono (h.deep_inside c))
  have herK : (∑ Z ∈ F, H.term Z + ∑ c, Φ c).IsHermitian :=
    (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add (EvoAux.isHermitian_sum fun c _ => h.herm c)
  rw [sub_sub, sub_sub] at key ⊢
  exact (pressure_restrict_le_iff (herK.add hBm) (herK.add hBp) (sK.add (sBm.mono hJD))
    (sK.add (sBp.mono hJD))).mp key

end RingTerms

end GibbsDepth
