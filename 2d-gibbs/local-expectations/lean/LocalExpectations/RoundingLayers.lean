import LocalExpectations.ChangeLayers

/-!
# The amplitudes of two close interactions

The programs look up the operations of the measurement in a finite table. So the measurement is built for a
rounded interaction `H'`, while the Gibbs state belongs to the exact interaction `H`. This file compares the
two amplitudes at the cell size `s = G.s`.

**The base amplitude.** `V† S U` with `V = G.Vamp H 0`, `S = G.cellRoot H`, `U = G.Uamp H 0` is a product of
385 layers of gates of diameter `O(s)`, `baseLayers G H`: blocks of steps for the terms between the cells, and
roots of the cells. The positions and the supports of these gates do not depend on the interaction.

**The result.** `roundingLayers G H H'` is an explicit list of `385 * 16` layers, given by `changeLayers`.
* `gprod_roundingLayers`: the base amplitude of `H` is the product of these layers times the base amplitude of
  `H'`.
* `layered_roundingLayers`: the supports in one layer are disjoint, and their diameters are `O(s)`.
* `RoundingLayers.size_roundingLayers`: if the terms of `H` and `H'` differ by at most `ε` at every site
  (`Close`), the gates differ from the identity by at most `exp (C ε) - 1`, where `C` depends on `M`, `s` and
  on the bound of the interactions, but not on the volume.
* `roundingLayers_local`: a gate depends only on the terms of `H` and `H'` inside its support.

**The sizes.** The generator of a step is a time integral with a rapidly decaying kernel. So it depends on the
Hamiltonian in a Lipschitz way, `norm_stepGen_sub_le`. The number of gates in a tile and their costs are
bounded in terms of `M`, `s` and the bound of the interactions.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

namespace RoundingLayers

/-! ### The change of a generator -/

section Generator
open MeasureTheory Filter
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An absolute constant that bounds the second moments of both kernels. -/
def secondConst : ℝ := ∫ u : ℝ, Kernel.mass⁻¹ * (Real.exp (-(1 / 5) * u ^ 2) * u ^ 2)

theorem integrable_second :
    Integrable fun u : ℝ => Kernel.mass⁻¹ * (Real.exp (-(1 / 5) * u ^ 2) * u ^ 2) := by
  refine Integrable.const_mul ?_ _
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 5) (by norm_num) (s := 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [Real.rpow_two, mul_comm]

theorem secondConst_nonneg : 0 ≤ secondConst :=
  integral_nonneg fun _ => mul_nonneg (inv_nonneg.mpr Kernel.mass_pos.le)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- The primitives of two evolutions. -/
theorem norm_timeInt_sub_le {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (P : Matrix n n ℂ)
    (u : ℝ) : ‖timeInt K P u - timeInt K' P u‖ ≤ 2 * ‖K - K'‖ * ‖P‖ * u ^ 2 := by
  have i₁ : IntervalIntegrable (fun t => evo K t P) volume 0 u := (continuous_evo K P).intervalIntegrable 0 u
  have i₂ : IntervalIntegrable (fun t => evo K' t P) volume 0 u :=
    (continuous_evo K' P).intervalIntegrable 0 u
  rw [timeInt, timeInt, ← intervalIntegral.integral_sub i₁ i₂]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * |u| * ‖K - K'‖ * ‖P‖)
    fun t ht => ?_).trans_eq (by rw [sub_zero, ← sq_abs u]; ring)
  refine (norm_evo_sub_evo_le_mul (H := K') (H' := K) (P := P) hK hK' t).trans ?_
  have h : |t| ≤ |u| := by
    rcases le_total 0 u with h0 | h0
    · rw [Set.uIoc_of_le h0] at ht
      rw [abs_of_pos ht.1, abs_of_nonneg h0]; exact ht.2
    · rw [Set.uIoc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
  gcongr

/-- **The change of the Hamiltonian in a generator.** -/
theorem norm_flowGen_sub_le {ν : ℝ → ℂ} (hν : RapidKernel ν) {K K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (P : Matrix n n ℂ) :
    ‖flowGen ν K P - flowGen ν K' P‖ ≤ secondConst * (2 * ‖K - K'‖ * ‖P‖) := by
  rw [flowGen, flowGen, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ← integral_sub (integrable_flow hν.flow hK P) (integrable_flow hν.flow hK' P), secondConst,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (integrable_second.mul_const _) (Eventually.of_forall fun u => ?_)
  rw [← smul_sub, norm_smul]
  have hm : 0 ≤ Kernel.mass⁻¹ := inv_nonneg.mpr Kernel.mass_pos.le
  calc ‖ν u‖ * ‖timeInt K P u - timeInt K' P u‖
      ≤ Kernel.mass⁻¹ * Real.exp (-(1 / 5) * u ^ 2) * (2 * ‖K - K'‖ * ‖P‖ * u ^ 2) :=
        mul_le_mul ((hν.bound u).trans (mul_le_mul_of_nonneg_left (exp_cosh_le_gauss u) hm))
          (norm_timeInt_sub_le hK hK' P u) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem flowGen_sub_right {ν : ℝ → ℂ} (hν : RapidKernel ν) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (P P' : Matrix n n ℂ) : flowGen ν K (P - P') = flowGen ν K P - flowGen ν K P' := by
  rw [flowGen, flowGen, flowGen, ← smul_sub, ← integral_sub (integrable_flow hν.flow hK P)
    (integrable_flow hν.flow hK P')]
  congr 2
  funext u
  rw [← smul_sub, timeInt, timeInt, timeInt, ← intervalIntegral.integral_sub
    ((continuous_evo K P).intervalIntegrable 0 u) ((continuous_evo K P').intervalIntegrable 0 u)]
  simp only [evo_sub]

/-- **The change of the generator of a step.** -/
theorem norm_stepGen_sub_le {ν : ℝ → ℂ} (hν : RapidKernel ν) {K K' P P' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (hP : P.IsHermitian) (hP' : P'.IsHermitian) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ‖stepGen ν K P w - stepGen ν K' P' w‖ ≤
      flowConst * ‖P - P'‖ + secondConst * (2 * (‖K - K'‖ + ‖P - P'‖) * ‖P'‖) := by
  have h₁ := isHermitian_path hK hP w
  have h₂ := isHermitian_path hK' hP' w
  have e : stepGen ν K P w - stepGen ν K' P' w = flowGen ν (K + (w : ℂ) • P) (P - P') +
      (flowGen ν (K + (w : ℂ) • P) P' - flowGen ν (K' + (w : ℂ) • P') P') := by
    rw [flowGen_sub_right hν h₁, stepGen, stepGen]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_flowGen_le_const hν h₁ _)
    ((norm_flowGen_sub_le hν h₁ h₂ P').trans (mul_le_mul_of_nonneg_left ?_ secondConst_nonneg)))
  have h₃ : ‖K + (w : ℂ) • P - (K' + (w : ℂ) • P')‖ ≤ ‖K - K'‖ + ‖P - P'‖ := by
    have e₁ : K + (w : ℂ) • P - (K' + (w : ℂ) • P') = (K - K') + (w : ℂ) • (P - P') := by
      rw [smul_sub]; abel
    rw [e₁]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2
  gcongr

/-- **The change of a step.** Here `m` bounds the new generator and `δ` the change. -/
theorem norm_prop_sub_prop_le {A B : ℝ → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B) {m δ : ℝ}
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖B s‖ ≤ m) (hδ : 0 ≤ δ) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖A s - B s‖ ≤ δ) :
    ‖prop A 1 - prop B 1‖ ≤ Real.exp m * (Real.exp (Real.exp (4 * m) * δ) - 1) := by
  have h₁ := (ratio_sub_one_le (MatNorm.op n) hA hB hm hδ h).1
  have h₂ : prop A 1 - prop B 1 = prop B 1 * (propInv B 1 * prop A 1 - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, prop_mul_propInv hB, Matrix.one_mul, Matrix.mul_one]
  rw [h₂]
  exact (norm_mul_le _ _).trans (mul_le_mul (prop_le_of_mem (MatNorm.op n) hB hm ⟨zero_le_one, le_rfl⟩) h₁
    (norm_nonneg _) (Real.exp_pos _).le)

/-! ### The change of a Gibbs root -/

theorem norm_gibbsRoot_sub_le (K K' : Matrix n n ℂ) :
    ‖gibbsRoot K - gibbsRoot K'‖ ≤ ‖K - K'‖ * Real.exp (‖K‖ + ‖K'‖) := by
  have h := gibbsRoot_sub K' (K - K') 1 0
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero, sub_zero,
    add_sub_cancel] at h
  rw [h, rootSlope, norm_neg]
  have hexp : ∀ (c : ℂ) (X : Matrix n n ℂ), ‖c‖ ≤ 1 → ‖NormedSpace.exp (c • X)‖ ≤ Real.exp ‖X‖ :=
    fun c X hc => by
    refine (norm_exp_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖K - K'‖ * Real.exp (‖K‖ + ‖K'‖))
    fun s hs => ?_).trans ?_
  · rw [Set.uIoc_of_le (by norm_num)] at hs
    have h₁ : ‖(-(s : ℂ))‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1.le]; linarith [hs.2]
    have h₂ : ‖(-((1 / 2 : ℂ) - s))‖ ≤ 1 := by
      have e : (1 / 2 : ℂ) - s = ((1 / 2 - s : ℝ) : ℂ) := by push_cast; ring
      rw [norm_neg, e, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    calc _ ≤ ‖NormedSpace.exp ((-(s : ℂ)) • K)‖ * ‖K - K'‖ * ‖NormedSpace.exp ((-((1 / 2 : ℂ) - s)) • K')‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp ‖K‖ * ‖K - K'‖ * Real.exp ‖K'‖ := by
          gcongr
          · exact hexp _ _ h₁
          · exact hexp _ _ h₂
      _ = _ := by rw [Real.exp_add]; ring
  · rw [sub_zero, abs_of_nonneg (by norm_num)]
    have : 0 ≤ ‖K - K'‖ * Real.exp (‖K‖ + ‖K'‖) := by positivity
    linarith

end Generator

end RoundingLayers

/-! ### Close interactions -/

/-- **Two close interactions.** At every site the differences of the terms have total norm at most `ε`, and so
has the difference of the scalar terms. -/
structure Close {L q r₀ : ℕ} [NeZero L] {b b' : ℝ} (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b')
    (ε : ℝ) :
    Prop where
  scalar : ‖H.term ∅ - H'.term ∅‖ ≤ ε
  site : ∀ i : Site L, ∑ Z : Finset (Site L) with i ∈ Z, ‖H.term Z - H'.term Z‖ ≤ ε

namespace Close
variable {L q r₀ : ℕ} [NeZero L] {b b' ε : ℝ} {H : Interaction L q r₀ b} {H' : Interaction L q r₀ b'}

theorem nonneg (h : Close H H' ε) : 0 ≤ ε := (norm_nonneg _).trans h.scalar

/-- The difference as an interaction of small strength. -/
def diff (h : Close H H' ε) : Interaction L q r₀ ε where
  term Z := H.term Z - H'.term Z
  hermitian Z := (H.hermitian Z).sub (H'.hermitian Z)
  support Z := (H.support Z).sub (H'.support Z)
  range Z hZ := by
    by_cases h₁ : H.term Z = 0
    · refine H'.range Z fun h₂ => hZ ?_
      rw [h₁, h₂, sub_zero]
    · exact H.range Z h₁
  strength := h.site

/-- A term at one site. -/
theorem norm_term_sub_le (h : Close H H' ε) (Z : Finset (Site L)) : ‖H.term Z - H'.term Z‖ ≤ ε := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact h.scalar
  · exact (single_le_sum (f := fun Z => ‖H.term Z - H'.term Z‖) (fun _ _ => norm_nonneg _)
      (mem_filter.mpr ⟨mem_univ Z, hx⟩)).trans (h.site x)

/-- **From single terms to sites.** The number of the terms at a site depends only on the range. -/
theorem of_terms (h : ∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε) : Close H H' (2 ^ (2 * r₀ + 1) ^ 2 * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h ∅)
  refine ⟨(h ∅).trans (le_mul_of_one_le_left hε (one_le_pow₀ (by norm_num))), fun i => ?_⟩
  have h₁ : ∑ Z : Finset (Site L) with i ∈ Z, ‖H.term Z - H'.term Z‖ ≤
      ∑ Z ∈ (thicken {i} r₀).powerset, ‖H.term Z - H'.term Z‖ := by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_powerset.mpr fun x hx => ?_)
      fun _ _ _ => norm_nonneg _
    obtain ⟨hZ, hne⟩ := mem_filter.mp hZ
    have hd : DiamLE Z r₀ := by
      by_cases h₂ : H.term Z = 0
      · refine H'.range Z fun h₃ => hne ?_
        rw [h₂, h₃, sub_zero, norm_zero]
      · exact H.range Z h₂
    exact Scales.mem_ball.mpr (hd x hx i (mem_filter.mp hZ).2)
  refine h₁.trans ((sum_le_card_nsmul _ _ _ fun Z _ => h Z).trans ?_)
  rw [nsmul_eq_mul, card_powerset]
  refine mul_le_mul_of_nonneg_right ?_ hε
  have h₂ : #(thicken {i} r₀) ≤ (2 * r₀ + 1) ^ 2 := by
    refine (card_le_card fun x hx => ?_).trans (card_nbhd_singleton_le i r₀)
    rw [mem_nbhd_singleton, Site.dist_comm]
    exact Scales.mem_ball.mp hx
  push_cast
  exact pow_le_pow_right₀ (by norm_num) h₂

end Close

namespace RoundingLayers

section Steps
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀) {b ε : ℝ} {H H' : Interaction L q r₀ b}

/-- A bound for the number of sites near a cell. -/
def cellBound (M s : ℕ) : ℝ := (7 * ((M : ℝ) * s)) ^ 2

theorem cellBound_nonneg (M s : ℕ) : 0 ≤ cellBound M s := sq_nonneg _

omit [NeZero L] in
theorem side_zero_le : (G.side 0 : ℝ) + 1 ≤ (G.M : ℝ) * G.s := by exact_mod_cast G.side_zero_succ_le

theorem card_zone_le (k : ℕ × ℕ) : (#(G.zone 0 k) : ℝ) ≤ cellBound G.M G.s := by
  have h₁ : (#(G.zone 0 k) : ℝ) ≤ ((2 * (3 * G.side 0) + 1) ^ 2 : ℕ) :=
    Nat.cast_le.mpr (EvoAux.card_le_of_diamLE (G.zone_diamLE 0 k))
  refine h₁.trans ?_
  push_cast
  have h₂ := side_zero_le G
  have h₃ : (0 : ℝ) ≤ G.side 0 := Nat.cast_nonneg _
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

omit [NeZero L] in
theorem card_cell_le : (((G.side 0 + 1) ^ 2 : ℕ) : ℝ) ≤ cellBound G.M G.s := by
  push_cast
  have h₂ := side_zero_le G
  have h₃ : (0 : ℝ) ≤ G.side 0 := Nat.cast_nonneg _
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The change of the Hamiltonian of a step. -/
theorem norm_ham_sub_le (h : Close H H' ε) (Z : Finset (Site L)) :
    ‖G.ham H 0 Z - G.ham H' 0 Z‖ ≤ (cellBound G.M G.s + 1) * ε := by
  classical
  have hε := h.nonneg
  have e : G.ham H 0 Z - G.ham H' 0 Z = ∑ Y ∈ G.present Z with Y ⊆ G.region 0 Z, h.diff.term Y := by
    rw [Scales.ham, Scales.ham, ← sum_sub_distrib]; rfl
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have h₁ : ∑ Y ∈ G.present Z with Y ⊆ G.region 0 Z, ‖h.diff.term Y‖ ≤ ‖h.diff.term ∅‖ +
      ∑ Y ∈ ({Y | Y.Nonempty} : Finset (Finset (Site L))) with Scales.anchor Y ∈ G.region 0 Z,
        ‖h.diff.term Y‖ := by
    rw [← sum_insert
      (s := {Y ∈ ({Y | Y.Nonempty} : Finset (Finset (Site L))) | Scales.anchor Y ∈ G.region 0 Z})
      (a := ∅) (f := fun Y => ‖h.diff.term Y‖) (by simp)]
    refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => norm_nonneg _
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩,
        (mem_filter.mp hY).2 (Scales.anchor_mem hne)⟩)
  have h₂ := Scales.sum_anchor_le h.diff (A := {Y | Y.Nonempty}) (fun Y hY => (mem_filter.mp hY).2)
    (G.region 0 Z)
  have h₃ : (#(G.region 0 Z) : ℝ) ≤ cellBound G.M G.s :=
    (Nat.cast_le.mpr (card_le_card (G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)))).trans
      (card_zone_le G _)
  have h₄ : ‖h.diff.term ∅‖ ≤ ε := h.scalar
  calc _ ≤ ε + #(G.region 0 Z) * ε := h₁.trans (add_le_add h₄ h₂)
    _ ≤ ε + cellBound G.M G.s * ε := by gcongr
    _ = _ := by ring

/-- The first constant for the change of a step. -/
def genConst (M s : ℕ) : ℝ := flowConst + secondConst * (2 * (cellBound M s + 2))

theorem genConst_nonneg (M s : ℕ) : 0 ≤ genConst M s := by
  have := flowConst_nonneg
  have := secondConst_nonneg
  have := cellBound_nonneg M s
  unfold genConst; positivity

/-- The constant for the change of a step. -/
def stepConst (M s : ℕ) (b : ℝ) : ℝ :=
  Real.exp (flowConst * b) * (Real.exp (4 * (flowConst * b)) * genConst M s *
  Real.exp (Real.exp (4 * (flowConst * b)) * (genConst M s * (1 + b))))

theorem stepConst_nonneg (M s : ℕ) (b : ℝ) : 0 ≤ stepConst M s b := by
  have := genConst_nonneg M s
  unfold stepConst; positivity

theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h₁ : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

theorem norm_term_le_strength (H : Interaction L q r₀ b) {Z : Finset (Site L)} (hZ : Z.Nonempty) :
    ‖H.term Z‖ ≤ b := by
  obtain ⟨x, hx⟩ := hZ
  exact (single_le_sum (f := fun Z => ‖H.term Z‖) (fun _ _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ Z, hx⟩)).trans (H.strength x)

theorem gen_numbers {f S B ε d k p : ℝ} (hf : 0 ≤ f) (hS : 0 ≤ S) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (h₁ : k ≤ (B + 1) * ε) (h₂ : d ≤ ε) :
    f * d + S * (2 * (k + d) * p) ≤ (f + S * (2 * (B + 2))) * (d + ε * p) := by
  have h₃ : S * (2 * (k + d) * p) ≤ S * (2 * ((B + 2) * ε) * p) := by gcongr; linarith
  have h₄ : 0 ≤ f * (ε * p) := by positivity
  have h₅ : 0 ≤ S * (2 * (B + 2)) * d := by positivity
  calc _ ≤ f * d + S * (2 * ((B + 2) * ε) * p) := by linarith
    _ ≤ _ := by linear_combination h₄ + h₅

theorem step_numbers {m g x b : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hx₁ : x ≤ 1 + b) :
    Real.exp m * (Real.exp (Real.exp (4 * m) * (g * x)) - 1) ≤
      Real.exp m * (Real.exp (4 * m) * g * Real.exp (Real.exp (4 * m) * (g * (1 + b)))) * x := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (exp_sub_one_le _).trans ?_
  calc Real.exp (4 * m) * (g * x) * Real.exp (Real.exp (4 * m) * (g * x))
      ≤ Real.exp (4 * m) * (g * x) * Real.exp (Real.exp (4 * m) * (g * (1 + b))) := by gcongr
    _ = _ := by ring

/-- **The change of a step**, for both kernels. -/
theorem norm_step_sub_le (h : Close H H' ε) (hε : ε ≤ 1) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    {Z : Finset (Site L)}
    (hZ : 0 < G.lev Z) : ‖(G.stepGate H hν 0 Z).op - (G.stepGate H' hν 0 Z).op‖ ≤
      stepConst G.M G.s b * (‖h.diff.term Z‖ + ε * ‖H'.term Z‖) := by
  have hb := strength_nonneg H
  have hε0 := h.nonneg
  have hne := G.nonempty_of_lev_pos hZ
  have hP := norm_term_le_strength H' hne
  have hd : ‖H.term Z - H'.term Z‖ ≤ ε := h.norm_term_sub_le Z
  have f0 := flowConst_nonneg
  have s0 := secondConst_nonneg
  have c0 := cellBound_nonneg G.M G.s
  have g0 := genConst_nonneg G.M G.s
  set x := ‖h.diff.term Z‖ + ε * ‖H'.term Z‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 + b := by
    refine add_le_add (hd.trans hε) ?_
    calc ε * ‖H'.term Z‖ ≤ 1 * b := mul_le_mul hε hP (norm_nonneg _) zero_le_one
      _ = b := one_mul b
  have h₁ : ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖G.gen H ν 0 Z w - G.gen H' ν 0 Z w‖ ≤ genConst G.M G.s * x :=
    fun w hw =>
    (norm_stepGen_sub_le hν (G.ham_isHermitian H 0 Z) (G.ham_isHermitian H' 0 Z) (H.hermitian Z)
      (H'.hermitian Z) hw).trans
        (gen_numbers f0 s0 c0 hε0 (norm_nonneg _) (norm_nonneg _) (norm_ham_sub_le G h Z) hd)
  have h₂ : ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖G.gen H' ν 0 Z w‖ ≤ flowConst * b := fun w _ =>
    (norm_flowGen_le_const hν (G.pathHam_isHermitian H' 0 Z w) (H'.term Z)).trans
      (mul_le_mul_of_nonneg_left hP f0)
  exact (norm_prop_sub_prop_le (G.continuous_gen H hν 0 Z) (G.continuous_gen H' hν 0 Z) h₂
    (mul_nonneg g0 hx0) h₁).trans (step_numbers g0 hx0 hx1)

end Steps

end RoundingLayers

section Base
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀) {b : ℝ}

/-- **The layers of the base amplitude** `V† S U`, where `V = G.Vamp H 0`, `S = G.cellRoot H`,
`U = G.Uamp H 0`. -/
def baseLayers (H : Interaction L q r₀ b) : List (List (Gate (Site L) q)) :=
  G.initLayers H ++ G.firstLayers H rapid_A

end Base

namespace RoundingLayers

/-! ### The change of a product -/

theorem norm_gprod_map_sub_le {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {l : List ι}
    {F F' : ι → Gate V q}
    {c d : ι → ℝ} (h : ∀ i ∈ l, ‖(F i).op‖ ≤ Real.exp (c i)) (h' : ∀ i ∈ l, ‖(F' i).op‖ ≤ Real.exp (c i))
    (hc : ∀ i ∈ l, 0 ≤ c i) (hd : ∀ i ∈ l, ‖(F i).op - (F' i).op‖ ≤ d i) :
    ‖gprod (l.map F) - gprod (l.map F')‖ ≤ Real.exp (l.map c).sum * (l.map d).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => h j (List.mem_cons_of_mem i hj)) (fun j hj => h' j (List.mem_cons_of_mem i hj))
      (fun j hj => hc j (List.mem_cons_of_mem i hj)) fun j hj => hd j (List.mem_cons_of_mem i hj)
    have h₁ := Restoration.gprod_map_le (MatNorm.op _) (l := l) (G := F) (c := c)
      fun j hj => h j (List.mem_cons_of_mem i hj)
    have h₂ := h' i List.mem_cons_self
    have h₃ := hd i List.mem_cons_self
    have h₄ := hc i List.mem_cons_self
    have h₁' : ‖gprod (l.map F)‖ ≤ Real.exp (l.map c).sum := h₁
    have e : gprod ((i :: l).map F) - gprod ((i :: l).map F') =
        ((F i).op - (F' i).op) * gprod (l.map F) + (F' i).op * (gprod (l.map F) - gprod (l.map F')) := by
      rw [List.map_cons, List.map_cons, gprod_cons, gprod_cons, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Real.exp_add]
    set S := Real.exp (l.map c).sum
    have hS : 0 < S := Real.exp_pos _
    have hd0 : 0 ≤ d i := (norm_nonneg _).trans h₃
    calc _ ≤ ‖(F i).op - (F' i).op‖ * ‖gprod (l.map F)‖ +
          ‖(F' i).op‖ * ‖gprod (l.map F) - gprod (l.map F')‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ d i * S + Real.exp (c i) * (S * (l.map d).sum) :=
          add_le_add (mul_le_mul h₃ h₁' (norm_nonneg _) hd0)
            (mul_le_mul h₂ ih (norm_nonneg _) (Real.exp_pos _).le)
      _ ≤ Real.exp (c i) * (d i * S) + Real.exp (c i) * (S * (l.map d).sum) :=
          add_le_add (le_mul_of_one_le_left (mul_nonneg hd0 hS.le) (Real.one_le_exp h₄)) le_rfl
      _ = _ := by ring

theorem near_of_norm {L q : ℕ} [NeZero L] {g g' : Gate (Site L) q} {d c : ℝ} (h : g.supp = g'.supp)
    (hd : ‖g.op - g'.op‖ ≤ d) (hg : g.CostLE c) (hg' : g'.CostLE c) : Near (d * (2 * Real.exp c)) g g' := by
  refine ⟨h, (Gate.size_mul_symm_le g' g).trans ?_⟩
  have := hg.2
  have := hg'.2
  exact mul_le_mul hd (by linarith) (by positivity) ((norm_nonneg _).trans hd)

theorem near_mono {L q : ℕ} [NeZero L] {g g' : Gate (Site L) q} {d d' : ℝ} (h : Near d g g') (hd : d ≤ d') :
    Near d' g g' := ⟨h.supp_eq, h.size_le.trans hd⟩

section Blocks
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀) {b ε : ℝ} {H H' : Interaction L q r₀ b}

/-- The gate of a block of steps at level `0`. -/
def firstGate (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)) :
    Gate (Site L) q :=
  blockGate G.order (G.stepGate H hν 0) (G.block 0) (fun b => G.zone 0 b.2)
    (fun _ _ => G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)) k

theorem firstGate_supp (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)) :
    (firstGate G H hν k).supp = G.zone 0 k.2 := rfl

theorem firstLayers_eq (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) : G.firstLayers H hν =
    (List.range 192).map fun a =>
      (blocksAt G.order (G.block 0) (G.height 0 1) a).map (firstGate G H hν) := rfl

/-- The constant for the change of a block. -/
def blockConst (M s : ℕ) (b : ℝ) : ℝ := Real.exp (2 * (flowConst * (cellBound M s * b))) *
  (stepConst M s b * (cellBound M s * (1 + b))) * (2 * Real.exp (flowConst * (cellBound M s * b)))

theorem blockConst_nonneg {M s : ℕ} {b : ℝ} (hb : 0 ≤ b) : 0 ≤ blockConst M s b := by
  have := stepConst_nonneg M s b
  have := cellBound_nonneg M s
  unfold blockConst; positivity

theorem firstGate_costLE (H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)) :
    (firstGate G H hν k).CostLE (flowConst * (cellBound G.M G.s * b)) := by
  set l := G.order.filter fun Z => decide (G.block 0 Z = k)
  have h₁ : ∀ Z ∈ l, (G.stepGate H hν 0 Z).CostLE (flowConst * ‖H.term Z‖) :=
    fun Z _ => G.stepGate_costLE H hν 0 Z
  have h₂ : (l.map fun Z => flowConst * ‖H.term Z‖).sum ≤ flowConst * (cellBound G.M G.s * b) := by
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left ((G.sum_block_le H (List.Sublist.refl _) k).trans
      (mul_le_mul_of_nonneg_right (card_cell_le G) (strength_nonneg H))) flowConst_nonneg
  exact ⟨(norm_gprod_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂),
    (norm_ginv_map_le_exp h₁).trans (Real.exp_le_exp.mpr h₂)⟩

/-- **The change of a block of steps.** -/
theorem norm_firstGate_sub_le (h : Close H H' ε) (hε : ε ≤ 1) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (k : ℕ × (ℕ × ℕ)) : ‖(firstGate G H hν k).op - (firstGate G H' hν k).op‖ ≤
      Real.exp (2 * (flowConst * (cellBound G.M G.s * b))) *
        (stepConst G.M G.s b * (cellBound G.M G.s * (1 + b))) * ε := by
  have hb := strength_nonneg H
  have f0 := flowConst_nonneg
  have c0 := cellBound_nonneg G.M G.s
  have s0 := stepConst_nonneg G.M G.s b
  have hε0 := h.nonneg
  set l := G.order.filter fun Z => decide (G.block 0 Z = k) with hl
  have hsum : ∀ {b₀ : ℝ} (K : Interaction L q r₀ b₀),
      (l.map fun Z => ‖K.term Z‖).sum ≤ cellBound G.M G.s * b₀ :=
    fun K => (G.sum_block_le K (List.Sublist.refl _) k).trans
      (mul_le_mul_of_nonneg_right (card_cell_le G) (strength_nonneg K))
  have h₁ := norm_gprod_map_sub_le (l := l) (F := G.stepGate H hν 0) (F' := G.stepGate H' hν 0)
    (c := fun Z => flowConst * (‖H.term Z‖ + ‖H'.term Z‖))
    (d := fun Z => stepConst G.M G.s b * (‖h.diff.term Z‖ + ε * ‖H'.term Z‖))
    (fun Z _ => (G.stepGate_costLE H hν 0 Z).1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) f0)))
    (fun Z _ => (G.stepGate_costLE H' hν 0 Z).1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) f0)))
    (fun Z _ => by positivity)
    (fun Z hZ => norm_step_sub_le G h hε hν (G.mem_order.mp (List.mem_filter.mp hZ).1).1)
  refine h₁.trans ?_
  rw [List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left]
  have h₂ := hsum H
  have h₃ := hsum H'
  have h₄ := hsum h.diff
  rw [mul_assoc]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (mul_nonneg s0 (add_nonneg (List.sum_nonneg fun x hx => ?_)
    (mul_nonneg hε0 (List.sum_nonneg fun x hx => ?_)))) (Real.exp_pos _).le
  · calc _ ≤ flowConst * (cellBound G.M G.s * b + cellBound G.M G.s * b) :=
          mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) f0
      _ = _ := by ring
  · calc _ ≤ stepConst G.M G.s b * (cellBound G.M G.s * ε + ε * (cellBound G.M G.s * b)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₄ (mul_le_mul_of_nonneg_left h₃ hε0)) s0
      _ = _ := by ring
  · obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
  · obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _

theorem near_firstGate (h : Close H H' ε) (hε : ε ≤ 1) {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)) :
    Near (blockConst G.M G.s b * ε) (firstGate G H hν k) (firstGate G H' hν k) := by
  have h₂ := near_of_norm ((firstGate_supp G H hν k).trans (firstGate_supp G H' hν k).symm)
    (norm_firstGate_sub_le G h hε hν k) (firstGate_costLE G H hν k) (firstGate_costLE G H' hν k)
  have e : blockConst G.M G.s b * ε = Real.exp (2 * (flowConst * (cellBound G.M G.s * b))) *
      (stepConst G.M G.s b * (cellBound G.M G.s * (1 + b))) * ε *
        (2 * Real.exp (flowConst * (cellBound G.M G.s * b))) := by rw [blockConst]; ring
  rwa [e]

theorem near_adj_firstGate (h : Close H H' ε) (hε : ε ≤ 1) {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (k : ℕ × (ℕ × ℕ)) :
    Near (blockConst G.M G.s b * ε) (firstGate G H hν k).adj (firstGate G H' hν k).adj := by
  have h₀ : ‖(firstGate G H hν k).adj.op - (firstGate G H' hν k).adj.op‖ =
      ‖(firstGate G H hν k).op - (firstGate G H' hν k).op‖ := by
    change ‖(firstGate G H hν k).opᴴ - (firstGate G H' hν k).opᴴ‖ = _
    rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
  have h₂ := near_of_norm (g := (firstGate G H hν k).adj) (g' := (firstGate G H' hν k).adj)
    ((firstGate_supp G H hν k).trans (firstGate_supp G H' hν k).symm)
    (h₀.le.trans (norm_firstGate_sub_le G h hε hν k)) (firstGate_costLE G H hν k).adj
    (firstGate_costLE G H' hν k).adj
  have e : blockConst G.M G.s b * ε = Real.exp (2 * (flowConst * (cellBound G.M G.s * b))) *
      (stepConst G.M G.s b * (cellBound G.M G.s * (1 + b))) * ε *
        (2 * Real.exp (flowConst * (cellBound G.M G.s * b))) := by rw [blockConst]; ring
  rwa [e]

/-! ### The cells -/

/-- The root of a cell. -/
def cellGate (H : Interaction L q r₀ b) (k : ℕ × ℕ) : Gate (Site L) q :=
  rootGate (tile L (G.num 0) k) (G.cellSum H k) (G.supportedOn_cellSum H k)

theorem cellGate_supp (H : Interaction L q r₀ b) (k : ℕ × ℕ) :
    (cellGate G H k).supp = tile L (G.num 0) k := rfl

/-- The gate of the scalar term. -/
def scalarGate (H : Interaction L q r₀ b) : Gate (Site L) q := rootGate ∅ (H.term ∅) (H.support ∅)

theorem scalarGate_supp (H : Interaction L q r₀ b) : (scalarGate H).supp = ∅ := rfl

theorem cellLayer_eq (H : Interaction L q r₀ b) :
    G.cellLayer H = scalarGate H :: (tileIndices (G.num 0)).toList.map (cellGate G H) := rfl

theorem norm_cellSum_le' (H : Interaction L q r₀ b) (k : ℕ × ℕ) :
    ‖G.cellSum H k‖ ≤ cellBound G.M G.s * b := by
  refine (G.norm_cellSum_le H k).trans (mul_le_mul_of_nonneg_right ?_ (strength_nonneg H))
  have := card_cell_le G
  push_cast at this ⊢
  exact this

theorem cellGate_costLE (H : Interaction L q r₀ b) (k : ℕ × ℕ) :
    (cellGate G H k).CostLE (cellBound G.M G.s * b) := (rootGate_costLE _ _ _).mono (norm_cellSum_le' G H k)

/-- The constant for the change of a cell. -/
def cellConst (M s : ℕ) (b : ℝ) : ℝ :=
  cellBound M s * Real.exp (2 * (cellBound M s * b)) * (2 * Real.exp (cellBound M s * b))

theorem cellConst_nonneg (M s : ℕ) (b : ℝ) : 0 ≤ cellConst M s b := by
  have := cellBound_nonneg M s
  unfold cellConst; positivity

theorem near_cellGate (h : Close H H' ε) (k : ℕ × ℕ) :
    Near (cellConst G.M G.s b * ε) (cellGate G H k) (cellGate G H' k) := by
  have hε := h.nonneg
  have c0 := cellBound_nonneg G.M G.s
  have h₁ : ‖(cellGate G H k).op - (cellGate G H' k).op‖ ≤
      cellBound G.M G.s * ε * Real.exp (2 * (cellBound G.M G.s * b)) := by
    refine (norm_gibbsRoot_sub_le (G.cellSum H k) (G.cellSum H' k)).trans ?_
    have e : G.cellSum H k - G.cellSum H' k = G.cellSum h.diff k := by
      rw [Scales.cellSum, Scales.cellSum, ← sum_sub_distrib]; rfl
    rw [e]
    have h₂ := norm_cellSum_le' G H k
    have h₃ := norm_cellSum_le' G H' k
    exact mul_le_mul (norm_cellSum_le' G h.diff k) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (by positivity)
  have h₂ := near_of_norm ((cellGate_supp G H k).trans (cellGate_supp G H' k).symm) h₁ (cellGate_costLE G H k)
    (cellGate_costLE G H' k)
  have e : cellConst G.M G.s b * ε = cellBound G.M G.s * ε * Real.exp (2 * (cellBound G.M G.s * b)) *
      (2 * Real.exp (cellBound G.M G.s * b)) := by rw [cellConst]; ring
  rwa [e]

theorem near_scalarGate (h : Close H H' ε) (hε : ε ≤ 1) :
    Near (2 * Real.exp 1 * ε) (scalarGate H) (scalarGate H') := by
  refine ⟨(scalarGate_supp H).trans (scalarGate_supp H').symm, ?_⟩
  -- the two terms commute
  have key : ∀ {K K' : Op (Site L) q}, SupportedOn ∅ K → SupportedOn ∅ K' → ‖K - K'‖ ≤ ε →
      ‖gibbsRoot K * NormedSpace.exp ((1 / 2 : ℂ) • K') - 1‖ ≤ Real.exp 1 * ε := by
    intro K K' hK hK' hd
    have hc : Commute ((-(1 / 2) : ℂ) • K) ((1 / 2 : ℂ) • K') :=
      ((hK.commute hK' (disjoint_empty_left _)).smul_left _).smul_right _
    have e : gibbsRoot K * NormedSpace.exp ((1 / 2 : ℂ) • K') = gibbsRoot (K - K') := by
      rw [gibbsRoot, gibbsRoot, ← Matrix.exp_add_of_commute _ _ hc, smul_sub, neg_smul, neg_smul,
        sub_neg_eq_add]
    have e₁ : (1 : Op (Site L) q) = gibbsRoot 0 := by rw [gibbsRoot, smul_zero, NormedSpace.exp_zero]
    rw [e, e₁]
    refine (norm_gibbsRoot_sub_le (K - K') 0).trans ?_
    rw [sub_zero, norm_zero, add_zero, mul_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr (hd.trans hε)) hd (norm_nonneg _) (Real.exp_pos _).le
  have h₁ := key (H.support ∅) (H'.support ∅) h.scalar
  have h₂ := key (H'.support ∅) (H.support ∅) (by rw [norm_sub_rev]; exact h.scalar)
  calc ((scalarGate H).mul (scalarGate H').symm).size ≤ Real.exp 1 * ε + Real.exp 1 * ε := add_le_add h₁ h₂
    _ = _ := by ring

end Blocks

end RoundingLayers

namespace RoundingLayers

section Base
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀) {b b' ε : ℝ}

theorem gprod_baseLayers (H : Interaction L q r₀ b) :
    gprod (baseLayers G H).flatten = (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 := by
  rw [baseLayers, List.flatten_append, gprod_append, G.gprod_initLayers, G.gprod_firstLayers_A]

theorem length_baseLayers (H : Interaction L q r₀ b) : (baseLayers G H).length = 385 := by
  rw [baseLayers, List.length_append, Scales.initLayers, List.length_append, adjLayers, List.length_reverse,
    List.length_map, firstLayers_eq, firstLayers_eq, List.length_map, List.length_map, List.length_range]
  rfl

theorem layered_baseLayers (H : Interaction L q r₀ b) : Layered 385 (3 * G.side 0) (baseLayers G H) :=
  (G.layered_initLayers H).append (G.layered_firstLayers H rapid_A)

/-- The gates of the first layers correspond to each other if the blocks do. -/
theorem forall₂_firstLayers {R : Gate (Site L) q → Gate (Site L) q → Prop} (H : Interaction L q r₀ b)
    (H' : Interaction L q r₀ b') {ν : ℝ → ℂ} (hν : RapidKernel ν)
    (h : ∀ k, (∃ Z ∈ G.order, G.block 0 Z = k) → R (firstGate G H hν k) (firstGate G H' hν k)) :
    List.Forall₂ (List.Forall₂ R) (G.firstLayers H hν) (G.firstLayers H' hν) := by
  rw [firstLayers_eq, firstLayers_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro a _
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun k hk => h k (mem_blocksAt.mp hk).1

theorem forall₂_adjLayers {R : Gate (Site L) q → Gate (Site L) q → Prop}
    {ls ls' : List (List (Gate (Site L) q))}
    (h : List.Forall₂ (List.Forall₂ fun g g' => R g.adj g'.adj) ls ls') :
    List.Forall₂ (List.Forall₂ R) (adjLayers ls) (adjLayers ls') := by
  rw [adjLayers, adjLayers]
  refine List.rel_reverse ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp fun l l' hl => List.rel_reverse ?_
  rwa [List.forall₂_map_left_iff, List.forall₂_map_right_iff]

/-- The gates of the base amplitudes of two interactions correspond to each other. -/
theorem forall₂_baseLayers {R : Gate (Site L) q → Gate (Site L) q → Prop} (H : Interaction L q r₀ b)
    (H' : Interaction L q r₀ b')
    (h₁ : ∀ k, (∃ Z ∈ G.order, G.block 0 Z = k) →
      R (firstGate G H rapid_F k).adj (firstGate G H' rapid_F k).adj)
    (h₂ : R (scalarGate H) (scalarGate H')) (h₃ : ∀ k, R (cellGate G H k) (cellGate G H' k))
    (h₄ : ∀ k, (∃ Z ∈ G.order, G.block 0 Z = k) → R (firstGate G H rapid_A k) (firstGate G H' rapid_A k)) :
    List.Forall₂ (List.Forall₂ R) (baseLayers G H) (baseLayers G H') := by
  rw [baseLayers, baseLayers, Scales.initLayers, Scales.initLayers, cellLayer_eq, cellLayer_eq]
  refine List.rel_append (List.rel_append (forall₂_adjLayers (R := R)
    (forall₂_firstLayers (R := fun g g' => R g.adj g'.adj) G H H' rapid_F h₁)) (.cons (.cons h₂ ?_) .nil))
    (forall₂_firstLayers G H H' rapid_A h₄)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun k _ => h₃ k

/-- The constant for the change of one gate of the base amplitude. -/
def baseConst (M s : ℕ) (b : ℝ) : ℝ := blockConst M s b + cellConst M s b + 2 * Real.exp 1

/-- **The changes of the gates of the base amplitude.** -/
theorem near_baseLayers {H H' : Interaction L q r₀ b} (h : Close H H' ε) (hε : ε ≤ 1) :
    List.Forall₂ (List.Forall₂ (Near (baseConst G.M G.s b * ε))) (baseLayers G H) (baseLayers G H') := by
  have hb := strength_nonneg H
  have h₁ := blockConst_nonneg (M := G.M) (s := G.s) hb
  have h₂ := cellConst_nonneg G.M G.s b
  have h₃ : 0 < 2 * Real.exp 1 := by positivity
  have hε0 := h.nonneg
  have e₁ : blockConst G.M G.s b * ε ≤ baseConst G.M G.s b * ε :=
    mul_le_mul_of_nonneg_right (by unfold baseConst; linarith) hε0
  have e₂ : cellConst G.M G.s b * ε ≤ baseConst G.M G.s b * ε :=
    mul_le_mul_of_nonneg_right (by unfold baseConst; linarith) hε0
  have e₃ : 2 * Real.exp 1 * ε ≤ baseConst G.M G.s b * ε :=
    mul_le_mul_of_nonneg_right (by unfold baseConst; linarith) hε0
  exact forall₂_baseLayers G H H' (fun k _ => near_mono (near_adj_firstGate G h hε rapid_F k) e₁)
    (near_mono (near_scalarGate h hε) e₃) (fun k => near_mono (near_cellGate G h k) e₂)
    fun k _ => near_mono (near_firstGate G h hε rapid_A k) e₁

/-- Every gate of the base amplitude is a block, a cell or the scalar gate. -/
theorem mem_baseLayers {H : Interaction L q r₀ b} {m : List (Gate (Site L) q)} (hm : m ∈ baseLayers G H) :
    (∀ g ∈ m, ∃ k, (∃ Z ∈ G.order, G.block 0 Z = k) ∧
      (g = (firstGate G H rapid_F k).adj ∨ g = firstGate G H rapid_A k)) ∨
    m = scalarGate H :: (tileIndices (G.num 0)).toList.map (cellGate G H) := by
  have key : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν) {m : List (Gate (Site L) q)}, m ∈ G.firstLayers H hν →
      ∀ g ∈ m, ∃ k, (∃ Z ∈ G.order, G.block 0 Z = k) ∧ g = firstGate G H hν k := by
    intro ν hν m hm g hg
    rw [firstLayers_eq] at hm
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    exact ⟨k, (mem_blocksAt.mp hk).1, rfl⟩
  rw [baseLayers, Scales.initLayers, List.mem_append, List.mem_append, List.mem_singleton, cellLayer_eq] at hm
  rcases hm with (hm | hm) | hm
  · left
    intro g hg
    rw [adjLayers, List.mem_reverse] at hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    obtain ⟨k, hk, rfl⟩ := key rapid_F hl g' hg'
    exact ⟨k, hk, Or.inl rfl⟩
  · exact Or.inr hm
  · left
    intro g hg
    obtain ⟨k, hk, rfl⟩ := key rapid_A hm g hg
    exact ⟨k, hk, Or.inr rfl⟩

/-- The cost of the gates with a support. -/
theorem cost_baseLayers (H : Interaction L q r₀ b) : ∀ g ∈ (baseLayers G H).flatten, g.supp.Nonempty →
    g.CostLE ((flowConst + 1) * (cellBound G.M G.s * b)) := by
  have hb := strength_nonneg H
  have h₀ : 0 ≤ cellBound G.M G.s * b := mul_nonneg (cellBound_nonneg _ _) hb
  have h₁ : 0 ≤ flowConst * (cellBound G.M G.s * b) := mul_nonneg flowConst_nonneg h₀
  intro g hg hne
  obtain ⟨m, hm, hg⟩ := List.mem_flatten.mp hg
  rcases mem_baseLayers G hm with h | rfl
  · obtain ⟨k, -, rfl | rfl⟩ := h g hg
    · exact (firstGate_costLE G H rapid_F k).adj.mono (by linarith)
    · exact (firstGate_costLE G H rapid_A k).mono (by linarith)
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [scalarGate_supp] at hne
      exact absurd hne not_nonempty_empty
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      exact (cellGate_costLE G H k).mono (by linarith)

/-- At most one gate of a layer has an empty support. -/
theorem empty_baseLayers (H : Interaction L q r₀ b) : ∀ m ∈ baseLayers G H,
    (m.filter fun g => decide (g.supp = ∅)).length ≤ 1 := by
  intro m hm
  rcases mem_baseLayers G hm with h | rfl
  · rw [List.filter_eq_nil_iff.mpr fun g hg => ?_]
    · exact Nat.zero_le _
    · obtain ⟨k, ⟨Z, hZ, rfl⟩, h⟩ := h g hg
      have hne : (G.zone 0 (G.block 0 Z).2).Nonempty := ⟨_, G.mem_zone_self 0 (Scales.anchor Z)⟩
      have e : g.supp = G.zone 0 (G.block 0 Z).2 := by rcases h with rfl | rfl <;> rfl
      rw [e, decide_eq_true_eq]
      exact hne.ne_empty
  · rw [List.filter_cons_of_pos (by rw [scalarGate_supp]; simp), List.filter_eq_nil_iff.mpr fun g hg => ?_]
    · exact le_rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      rw [cellGate_supp, decide_eq_true_eq]
      exact (tile_nonempty (G.num_pos 0) (G.num_le 0) (mem_toList.mp hk)).ne_empty

end Base

end RoundingLayers

section Rounding
variable {L r₀ q : ℕ} [NeZero L] (G : Scales L r₀) {b b' : ℝ}

/-- **The rounding layers**: the base amplitude of `H` is their product times the base amplitude of `H'`. -/
def roundingLayers [NeZero q] (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List (List (Gate (Site L) q)) := changeLayers (G.num 1) [] (baseLayers G H) (baseLayers G H')

namespace RoundingLayers

/-- Any two interactions: the gates have the same supports. -/
theorem supp_baseLayers (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List.Forall₂ (List.Forall₂ fun g g' => g.supp = g'.supp) (baseLayers G H) (baseLayers G H') :=
  forall₂_baseLayers G H H'
    (fun k _ => (firstGate_supp G H rapid_F k).trans (firstGate_supp G H' rapid_F k).symm)
    ((scalarGate_supp H).trans (scalarGate_supp H').symm)
    (fun k => (cellGate_supp G H k).trans (cellGate_supp G H' k).symm)
    fun k _ => (firstGate_supp G H rapid_A k).trans (firstGate_supp G H' rapid_A k).symm

/-- **Locality of the base amplitude.** Two gates are equal if the terms inside their support are equal. -/
theorem agree_baseLayers (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List.Forall₂ (List.Forall₂ (Agree fun S => ∀ Z ⊆ S, H.term Z = H'.term Z)) (baseLayers G H)
      (baseLayers G H') := by
  have key : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν) (k : ℕ × (ℕ × ℕ)),
      Agree (fun S => ∀ Z ⊆ S, H.term Z = H'.term Z) (firstGate G H hν k) (firstGate G H' hν k) := by
    intro ν hν k
    refine ⟨(firstGate_supp G H hν k).trans (firstGate_supp G H' hν k).symm, fun h => ?_⟩
    rw [firstGate_supp] at h
    refine gate_ext ((firstGate_supp G H hν k).trans (firstGate_supp G H' hν k).symm) ?_
    change gprod _ = gprod _
    refine congrArg gprod (List.map_congr_left fun Z hZ => ?_)
    obtain ⟨hZ, hk⟩ := List.mem_filter.mp hZ
    have hk := of_decide_eq_true hk
    obtain ⟨hl, hr⟩ := G.mem_order.mp hZ
    have hreg : G.region 0 Z ⊆ G.zone 0 k.2 := by
      rw [← hk]
      exact G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)
    have e₁ : G.ham H 0 Z = G.ham H' 0 Z :=
      sum_congr rfl fun Y hY => h Y ((mem_filter.mp hY).2.trans hreg)
    have e₂ : H.term Z = H'.term Z := h Z ((G.subset_region 0 hr).trans hreg)
    refine gate_ext rfl ?_
    change prop (G.gen H ν 0 Z) 1 = prop (G.gen H' ν 0 Z) 1
    rw [Scales.gen, Scales.gen, e₁, e₂]
  refine forall₂_baseLayers G H H' (fun k _ => agree_adj (key rapid_F k)) ?_ (fun k => ?_)
    fun k _ => key rapid_A k
  · refine ⟨(scalarGate_supp H).trans (scalarGate_supp H').symm, fun h => ?_⟩
    rw [scalarGate_supp] at h
    refine gate_ext ((scalarGate_supp H).trans (scalarGate_supp H').symm) ?_
    change gibbsRoot (H.term ∅) = gibbsRoot (H'.term ∅)
    rw [h ∅ (Subset.refl _)]
  · refine ⟨(cellGate_supp G H k).trans (cellGate_supp G H' k).symm, fun h => ?_⟩
    rw [cellGate_supp] at h
    refine gate_ext ((cellGate_supp G H k).trans (cellGate_supp G H' k).symm) ?_
    change gibbsRoot (G.cellSum H k) = gibbsRoot (G.cellSum H' k)
    congr 1
    refine sum_congr rfl fun Z hZ => h Z fun x hx => ?_
    obtain ⟨h₁, -, h₂⟩ := mem_filter.mp hZ
    rw [mem_tile]
    exact (G.idx_eq_anchor (G.mem_internal.mp h₁).le hx).trans h₂

end RoundingLayers

end Rounding

section Rounding
variable {L r₀ q : ℕ} [NeZero L] [NeZero q] (G : Scales L r₀) {b b' : ℝ}

/-- **The rounding layers, exactly.** The base amplitude of `H` is the product of the rounding layers times
the base amplitude of `H'`. There is no condition on the two interactions. -/
theorem gprod_roundingLayers (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    gprod (roundingLayers G H H').flatten * ((G.Vamp H' 0)ᴴ * G.cellRoot H' * G.Uamp H' 0) =
      (G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0 := by
  have h := RoundingLayers.gprod_changeLayers (G.num_pos 1) (RoundingLayers.supp_baseLayers G H H')
    (fun m hm => ((RoundingLayers.layered_baseLayers G H').2 m hm).1) []
  rw [gprod_nil, Matrix.one_mul, Matrix.one_mul, RoundingLayers.gprod_baseLayers,
    RoundingLayers.gprod_baseLayers] at h
  exact h.symm

theorem length_roundingLayers (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    (roundingLayers G H H').length = 385 * 16 := by
  rw [roundingLayers, RoundingLayers.length_changeLayers _ (RoundingLayers.supp_baseLayers G H H'),
    RoundingLayers.length_baseLayers]

/-- A bound for the diameters of the rounding gates in units of the cell size. -/
def roundingDiam (M : ℕ) : ℕ := 2 * M ^ 2 + 4626 * M

namespace RoundingLayers

omit [NeZero L] [NeZero q] in
theorem side_one_le : G.side 1 ≤ G.M ^ 2 * G.s := by
  rcases Nat.eq_zero_or_pos G.p with hp | hp
  · have h : G.side 1 = L := by rw [Scales.side, G.num_of_le (by omega), Nat.div_one]
    have h₁ := G.lt_L
    rw [hp, zero_add, pow_one] at h₁
    rw [h]
    refine h₁.le.trans (Nat.mul_le_mul_right _ ?_)
    rw [sq]; exact Nat.le_mul_of_pos_left _ G.M_pos
  · have h := G.side_lt (j := 1) hp
    rw [G.len_succ, G.len_zero, ← mul_assoc, ← sq] at h
    exact h.le

omit [NeZero L] [NeZero q] in
theorem tile_condition : G.num 1 = 1 ∨ 2 * ((2 * 385 + 1) * (3 * G.side 0)) ≤ L / G.num 1 := by
  rcases Nat.eq_zero_or_pos G.p with hp | hp
  · exact Or.inl (G.num_of_le (by omega))
  · right
    refine le_trans ?_ (G.mul_side_le (j := 0) hp)
    calc 2 * ((2 * 385 + 1) * (3 * G.side 0)) = 4626 * G.side 0 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM)

omit [NeZero L] [NeZero q] in
theorem diam_le : 2 * (L / G.num 1) + 2 * ((2 * 385 + 1) * (3 * G.side 0)) ≤ roundingDiam G.M * G.s := by
  have h₁ : L / G.num 1 ≤ G.M ^ 2 * G.s := side_one_le G
  have h₂ : G.side 0 ≤ G.M * G.s := (Nat.le_succ _).trans G.side_zero_succ_le
  calc _ = 2 * (L / G.num 1) + 4626 * G.side 0 := by ring
    _ ≤ 2 * (G.M ^ 2 * G.s) + 4626 * (G.M * G.s) := by gcongr
    _ = _ := by rw [roundingDiam]; ring

end RoundingLayers

/-- **The layers of the rounding gates**: at most `385 * 16`, with disjoint supports of diameter `O(s)`. -/
theorem layered_roundingLayers (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    Layered (385 * 16) (roundingDiam G.M * G.s) (roundingLayers G H H') := by
  refine ⟨(length_roundingLayers G H H').le, fun m hm => ?_⟩
  have h := RoundingLayers.layer_changeLayers (Ps := []) (G.num_pos 1) (RoundingLayers.tile_condition G)
    (RoundingLayers.supp_baseLayers G H H') (by
      rw [List.nil_append]; exact RoundingLayers.layered_baseLayers G H') m hm
  exact ⟨h.1, fun g hg => (h.2 g hg).mono (RoundingLayers.diam_le G)⟩

/-- **Locality.** Every rounding gate depends only on the terms of `H` and of `H'` inside its support. -/
theorem roundingLayers_local {b₁ b₁' : ℝ} (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b')
    (H₁ : Interaction L q r₀ b₁) (H₁' : Interaction L q r₀ b₁') :
    List.Forall₂ (List.Forall₂ (Agree fun S => ∀ Z ⊆ S, H.term Z = H₁.term Z ∧ H'.term Z = H₁'.term Z))
      (roundingLayers G H H') (roundingLayers G H₁ H₁') := by
  refine RoundingLayers.agree_changeLayers (fun S T hST h Z hZ => h Z (hZ.trans hST)) (G.num 1) ?_ ?_ .nil
  · exact (RoundingLayers.agree_baseLayers G H H₁).imp fun _ _ h => h.imp fun _ _ h =>
      ⟨h.1, fun hA => h.2 fun Z hZ => (hA Z hZ).1⟩
  · exact (RoundingLayers.agree_baseLayers G H' H₁').imp fun _ _ h => h.imp fun _ _ h =>
      ⟨h.1, fun hA => h.2 fun Z hZ => (hA Z hZ).2⟩

namespace RoundingLayers

/-- The same interaction with a weaker bound. -/
def weaken (H : Interaction L q r₀ b) {β : ℝ} (h : b ≤ β) : Interaction L q r₀ β :=
  ⟨H.term, H.hermitian, H.support, H.range, fun i => (H.strength i).trans h⟩

/-- The constant for the sizes of the rounding gates. -/
def roundingConst (M s : ℕ) (β : ℝ) : ℝ := ((2 * (roundingDiam M * s) + 1) ^ 2 + 1 : ℕ) *
  (baseConst M s β * Real.exp (2 * moveCost 385 (3 * (M * s)) ((flowConst + 1) * (cellBound M s * β))))

theorem baseConst_nonneg {M s : ℕ} {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ baseConst M s β := by
  have h₁ := blockConst_nonneg (M := M) (s := s) hβ
  have h₂ := cellConst_nonneg M s β
  unfold baseConst; positivity

theorem roundingConst_nonneg {M s : ℕ} {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ roundingConst M s β := by
  have := baseConst_nonneg (M := M) (s := s) hβ
  unfold roundingConst; positivity

theorem moveCost_mono {k D D' : ℕ} {K : ℝ} (hK : 0 ≤ K) (hD : D ≤ D') : moveCost k D K ≤ moveCost k D' K := by
  unfold moveCost
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hK
  gcongr

theorem size_roundingLayers_aux {β ε : ℝ} {H H' : Interaction L q r₀ β} (h : Close H H' ε) (hε : ε ≤ 1) :
    ∀ g ∈ (roundingLayers G H H').flatten, g.size ≤ Real.exp (roundingConst G.M G.s β * ε) - 1 := by
  have hβ := strength_nonneg H
  have hε0 := h.nonneg
  have hK : 0 ≤ (flowConst + 1) * (cellBound G.M G.s * β) :=
    mul_nonneg (by linarith [flowConst_nonneg]) (mul_nonneg (cellBound_nonneg _ _) hβ)
  have hB := baseConst_nonneg (M := G.M) (s := G.s) hβ
  intro g hg
  refine (size_changeLayers (Ps := []) hK (mul_nonneg hB hε0) (G.num_pos 1) (tile_condition G)
    (near_baseLayers G h hε) (by rw [List.nil_append]; exact layered_baseLayers G H')
    (by rw [List.nil_append]; exact cost_baseLayers G H') (empty_baseLayers G H') g hg).trans ?_
  refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  have h₁ : ((2 * (2 * (L / G.num 1) + 2 * ((2 * 385 + 1) * (3 * G.side 0))) + 1) ^ 2 + 1 : ℕ) ≤
      (2 * (roundingDiam G.M * G.s) + 1) ^ 2 + 1 := by
    have := diam_le G
    gcongr
  have h₂ : moveCost 385 (3 * G.side 0) ((flowConst + 1) * (cellBound G.M G.s * β)) ≤
      moveCost 385 (3 * (G.M * G.s)) ((flowConst + 1) * (cellBound G.M G.s * β)) :=
    moveCost_mono hK (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans G.side_zero_succ_le))
  calc _ ≤ (((2 * (roundingDiam G.M * G.s) + 1) ^ 2 + 1 : ℕ) : ℝ) * (baseConst G.M G.s β * ε *
        Real.exp (2 * moveCost 385 (3 * (G.M * G.s)) ((flowConst + 1) * (cellBound G.M G.s * β)))) := by
        refine mul_le_mul (Nat.cast_le.mpr h₁) ?_ (by positivity) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [roundingConst]; ring

/-- **The sizes of the rounding gates.** The constant depends only on `M`, `s` and on the bound `β` of both
interactions. -/
theorem size_roundingLayers {β ε : ℝ} {H : Interaction L q r₀ b} {H' : Interaction L q r₀ b'} (hb : b ≤ β)
    (hb' : b' ≤ β) (h : Close H H' ε) (hε : ε ≤ 1) :
    ∀ g ∈ (roundingLayers G H H').flatten, g.size ≤ Real.exp (roundingConst G.M G.s β * ε) - 1 :=
  size_roundingLayers_aux G (H := weaken H hb) (H' := weaken H' hb') ⟨h.scalar, h.site⟩ hε

end RoundingLayers

end Rounding

end LocalExpectations
