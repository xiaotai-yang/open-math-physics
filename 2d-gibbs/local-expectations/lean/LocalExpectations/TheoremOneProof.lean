import LocalExpectations.MainLoop
import LocalExpectations.ConvertInput
import LocalExpectations.RunningTime
import GibbsDepth.GibbsEntropy

/-!
# Theorem 1 from Propositions 1 and 2

`localEstimationAt_of_propositionTwo` proves the statement `LocalEstimationAt R k b ξ` of Theorem 1 at a
fixed temperature (TheoremOne.lean) from `PropositionTwo R k (b + 1)`, that is, from programs for the
preprocessing, for a step of the chain, and for a query (Implementation.lean).

The program of Theorem 1 is the conversion of the rounded input to an exact one (ConvertInput.lean),
followed by the main loop (MainLoop.lean) for the rounded problem. The bound is `b + 1`, because the rounded
local terms can be a little larger than the exact ones. The numbers are chosen in RunningTime.lean.

The proof is `exists_hasEstimator`. It is for one temperature, and it gives the constants of Theorem 1 as
formulas in the constants of Proposition 2. The statements with these constants are `HasPrograms` and
`HasEstimator`. ProgramsExplicit.lean uses this for the explicit dependence on the temperature.

The error has the following parts. Lemma 1 for the rounded dynamics gives `5 ε / 32` for the bias, instead
of `ε / 8`. The means of the results are within `3 ε / 64` of the means of the scaled observable. The rest
is the error of the estimator for the chain. The preprocessing fails with probability at most `1 / 64`, and
the estimator with probability at most `5 / 64`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-! ### The constant of Proposition 1 can be enlarged -/

section Mono
variable {L R k w d : ℕ} [NeZero L] {b Λ Λ' : ℝ} {H : Interaction L 2 R b}

theorem one_le_sq_side (L : ℕ) [NeZero L] : (1 : ℝ) ≤ (L : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast NeZero.one_le)

theorem Implementation.Correct.mono {𝓘 : Implementation L R k w} {p : ℕ} {η : ℝ} (h : 𝓘.Correct p b Λ η)
    (hΛ : Λ ≤ Λ') : 𝓘.Correct p b Λ' η := fun H x A h0 hx hA hA2 m hm => by
  refine (h H x A h0 hx hA hA2 m hm).trans (prob_mono fun s _ hs => ?_)
  obtain ⟨ℳ, hℳ, valid, hr, hs⟩ := hs
  exact ⟨ℳ, hℳ.mono hΛ, valid, ⟨hr.step_mem, hr.step_law, hr.query_mem, hr.query_mean⟩, hs⟩

end Mono

/-! ### The two statements at one temperature, with their constants -/

/-- **The programs of Propositions 1 and 2 exist** for the bound `b`, with the constant `Λ` of Proposition 1
and at most `C (2^p 2 n / η)^ξ` bit operations, `n = L²`, apart from the factor `n` for the preprocessing. -/
def HasPrograms (R k : ℕ) (b Λ ξ C : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
    ∃ 𝓘 : Implementation L R k (width b p), 𝓘.Correct p b Λ η ∧
      (𝓘.prepare.cost : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.step.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.query.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.result.length : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (2 : ℝ) ^ 𝓘.result.length ≤ C * 2 ^ 𝓘.digits

/-- **The programs of Theorem 1 exist** for the bound `b`, with the constant `C₁` for the number of digits
of the input, and with the constant `C₂` for the number of bit operations. -/
def HasEstimator (R k : ℕ) (b ξ C₁ C₂ : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (T : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∃ p : ℕ, (p : ℝ) ≤ C₁ * Real.log (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ∧
      ∀ lay : Layout L R k (width b p), ∃ (P : Program) (out : List ℕ) (r : ℕ),
        (P.cost : ℝ) ≤ C₂ * (((L : ℝ) ^ 2) ^ 3 * (1 + T) / ε ^ 2) * (2 * (L : ℝ) ^ 2 * (1 + T) / ε) ^ ξ ∧
        ∀ (H : Interaction L 2 R b) (x : Fin k → Site L) (A : Op (Fin k) 2),
          Function.Injective x → A.IsHermitian → ‖A‖ ≤ 1 →
          relaxTime H.energy (energy_isHermitian H) (observable x A) (ε / 8) ≤ T →
          ∀ m : Mem, Holds lay p (1 / 2 ^ p) H x A m →
            2 / 3 ≤ prob (P.law m) {m' | |m'.fixed r out - thermalMean H.energy (observable x A)| ≤ ε}

section Basic
variable {R k : ℕ} {b ξ : ℝ}

theorem propositionTwo_iff :
    PropositionTwo R k b ↔ ∃ Λ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, HasPrograms R k b Λ ξ C := Iff.rfl

theorem localEstimationAt_iff : LocalEstimationAt R k b ξ ↔ ∃ C : ℝ, HasEstimator R k b ξ C C := Iff.rfl

theorem HasPrograms.mono {Λ Λ' C C' : ℝ} (h : HasPrograms R k b Λ ξ C) (hΛ : Λ ≤ Λ') (hC : C ≤ C') :
    HasPrograms R k b Λ' ξ C' := fun L _ p η hη hη4 => by
  obtain ⟨𝓘, h1, h2, h3, h4, h5, h6⟩ := h L p η hη hη4
  have hX : (0 : ℝ) ≤ (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by positivity
  exact ⟨𝓘, h1.mono hΛ, h2.trans (by gcongr), h3.trans (by gcongr), h4.trans (by gcongr),
    h5.trans (by gcongr), h6.trans (by gcongr)⟩

theorem HasEstimator.mono {C₁ C₁' C₂ C₂' : ℝ} (h : HasEstimator R k b ξ C₁ C₂) (h1 : C₁ ≤ C₁')
    (h2 : C₂ ≤ C₂') : HasEstimator R k b ξ C₁' C₂' := fun L _ T ε hε hε4 => by
  obtain ⟨p, hp, hP⟩ := h L T ε hε hε4
  have hlog := Numbers.log_size_ge (one_le_sq_side L) (Nat.cast_nonneg T) hε hε4
  rw [Numbers.size] at hlog
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right h1 (by linarith)), fun lay => ?_⟩
  obtain ⟨P, out, r, hcost, hres⟩ := hP lay
  exact ⟨P, out, r, hcost.trans (by gcongr), hres⟩

end Basic

/-! ### Theorem 1 from the programs, at one temperature -/

theorem symTerm_empty {L R k : ℕ} [NeZero L] (ρ : Entry L R k → ℝ) :
    symTerm k ρ (∅ : Finset (Site L)) = 0 := by
  rw [symTerm, dif_neg fun h : (∅ : Finset (Site L)).Nonempty ∧ DiamLE (∅ : Finset (Site L)) R =>
    Finset.not_nonempty_empty h.1]

/-- The rounded observable differs from the scaled one by at most `2^{k + 1 - p}`. -/
theorem norm_sub_scaled_le {V : Type*} [Fintype V] [DecidableEq V] {p k : ℕ} {O' : Op V 2}
    (h : ‖scaled p k O'‖ ≤ 1) : ‖O' - scaled p k O'‖ ≤ 2 ^ (k + 1) / 2 ^ p := by
  have h4 : (0 : ℝ) < 1 + 2 ^ (k + 1) / 2 ^ p := by positivity
  have h5 : O' = ((1 + 2 ^ (k + 1) / 2 ^ p : ℝ) : ℂ) • scaled p k O' := by
    rw [scaled, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h4.ne', Complex.ofReal_one, one_smul]
  have h6 : O' - scaled p k O' = ((2 ^ (k + 1) / 2 ^ p : ℝ) : ℂ) • scaled p k O' := by
    nth_rewrite 1 [h5]
    rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, add_sub_cancel_left]
  rw [h6, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h

/-- The constant for the cost of the conversion of the input. -/
def convertConst (R k : ℕ) : ℝ := 14 * (2 * (8 ^ ballCard R + 4 ^ k) + 2 * k) + 2

/-- **Theorem 1 at one temperature, with explicit constants.** The constant for the number of digits does not
depend on `b`, and the constant for the number of bit operations is `Numbers.costConst`. The programs of
Propositions 1 and 2 are used for the bound `b + 1`, because the rounded local terms can be larger than the
exact ones. -/
theorem exists_hasEstimator (R k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ C₂ : ℝ, ∀ {b Λ C₁ : ℝ}, 0 ≤ b → 1 ≤ Λ →
    1 ≤ C₁ → HasPrograms R k (b + 1) Λ (ξ / 14) C₁ →
      HasEstimator R k b ξ (Numbers.digitsConst k C₂)
        (Numbers.costConst k ξ C₂ (convertConst R k) (⌈b⌉₊ + 4) C₁ Λ) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_input_precision R
  refine ⟨C₂, fun {b Λ C₁} hb hΛ1 hC₁1 hC₀ L _ T ε hε hε4 => ?_⟩
  have hn := one_le_sq_side L
  have hcE : 0 ≤ convertConst R k := by rw [convertConst]; positivity
  obtain ⟨p, h, hp1, hp2, hp3, hM, hη, hcost⟩ := Numbers.exists_numbers_explicit k (C₂ := C₂)
    (cb := ⌈b⌉₊ + 4) hξ hC₁1 hΛ1 hcE (by positivity) hn (Nat.cast_nonneg T) hε hε4
  refine ⟨p, hp1, fun lay => ?_⟩
  -- the programs of Proposition 2
  have hη0 : (0 : ℝ) < 1 / (64 * 2 ^ h) := by positivity
  obtain ⟨𝓘, hcorr, hprep, hstep, hquery, hlen, hres⟩ := hC₀ L (p + 1) _ hη0 (by linarith)
  have hw : width (b + 1) (p + 1) = width b p + 2 := by rw [width, width, Nat.ceil_add_one hb]; omega
  obtain ⟨N, -, hfit⟩ := MainLoop.exists_fits 𝓘 0
  obtain ⟨P, hPc, hPl⟩ := exists_convert lay 𝓘.input hw (by rw [width]; omega) p
  refine ⟨P ++ MainLoop.exactProgram 𝓘 N h, MainLoop.sumReg N (MainLoop.sumDigits 𝓘 h), 𝓘.digits + h + 1,
    ?_, ?_⟩
  · -- the cost
    have h1 : (P.cost : ℝ) ≤ convertConst R k * (L : ℝ) ^ 2 * (p + (⌈b⌉₊ + 4)) := by
      have h2 := hPc.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 14 (convertDigits_le L R k (width b p))) 2)
      have h3 : (P.cost : ℝ) ≤ 14 * ((2 * (8 ^ ballCard R + 4 ^ k) + 2 * k) * (L : ℝ) ^ 2 *
          (p + ⌈b⌉₊ + 2 + 2)) + 2 := by
        exact_mod_cast h2
      have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 2 * (p + (⌈b⌉₊ + 4)) := by
        have h5 : (1 : ℝ) ≤ p + (⌈b⌉₊ + 4) := by
          have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          have : (0 : ℝ) ≤ ⌈b⌉₊ := Nat.cast_nonneg _
          linarith
        exact one_le_mul_of_one_le_of_one_le hn h5
      calc (P.cost : ℝ) ≤ _ := h3
        _ ≤ 14 * ((2 * (8 ^ ballCard R + 4 ^ k) + 2 * k) * (L : ℝ) ^ 2 * (p + ⌈b⌉₊ + 2 + 2)) +
            2 * ((L : ℝ) ^ 2 * (p + (⌈b⌉₊ + 4))) := by linarith
        _ = _ := by rw [convertConst]; ring
    have h2 := hcost P.cost 𝓘.prepare.cost 𝓘.query.cost 𝓘.step.cost 𝓘.result.length (MainLoop.sumDigits 𝓘 h)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 hprep hquery hstep hlen (Nat.cast_nonneg _) (by
        have h3 : MainLoop.sumDigits 𝓘 h ≤ 𝓘.result.length + h + 2 := by rw [MainLoop.sumDigits]; omega
        exact_mod_cast h3)
    rw [Program.cost_append, MainLoop.cost_exactProgram]
    push_cast
    exact h2
  · intro H x A hx hA hA1 hT m hm
    obtain ⟨m', hlaw, hentry, hcoord⟩ := hPl m
    rw [Program.law_append, hlaw, PMF.pure_bind]
    -- the rounded data
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Entry L R k → ℝ, ρ = fun e => m.fixed p (List.ofFn (lay.entry e)) := ⟨_, rfl⟩
    rw [← hρ] at hentry
    have hval (e : Entry L R k) : e.value (ConstantTerm.drop H) A = e.value H A := by
      rcases e with ⟨⟨Z, u, v⟩ | ⟨u, v⟩, im⟩
      · rw [Entry.value, Entry.value, ConstantTerm.drop_term Z.2.1]
      · rfl
    obtain ⟨hr1, hr2⟩ := isRounding_sym (ρ := ρ) (ConstantTerm.drop_term_empty H) hA fun e => by
      rw [hval, hρ]
      exact hm.entry e
    have hZk : #(univ.image x) ≤ k := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    have hO1 : ‖observable x A‖ ≤ 1 := (norm_observable hx A).trans_le hA1
    have hsA := observable_supportedOn x A
    have hsA' := observable_supportedOn x (symObs ρ)
    have hr3 : IsRounding p (observable x A) (observable x (symObs ρ)) := isRounding_observable hr2
    obtain ⟨H', hH', hs1, hs2⟩ := hC₂ L b (ConstantTerm.drop H) (symTerm k ρ) p k (univ.image x)
      (observable x A) (observable x (symObs ρ)) T ε (symTerm_isHermitian ρ) (symTerm_supportedOn ρ)
      (fun Y h => symTerm_range h) hr1 hsA hsA' hZk hO1 hr3 (Nat.cast_nonneg T) hε (by linarith) hp2
    -- the thermal mean and the dynamics do not see the constant term
    obtain ⟨c, hc⟩ := ConstantTerm.exists_energy_eq H
    have hT' : relaxTime (ConstantTerm.drop H).energy (energy_isHermitian _) (observable x A) (ε / 8) ≤
        ENNReal.ofReal T := by
      rw [ENNReal.ofReal_natCast, ← ConstantTerm.relaxTime_eq (hK := energy_isHermitian H) hc]
      exact hT
    have hμ := norm_heis_sub_le_of_relaxTime_le (Nat.cast_nonneg T) hT'
    rw [← ConstantTerm.thermalMean_eq hc] at hμ
    have hdiff := (Rounding.norm_rounding_le hsA hsA' hZk hr3).trans hp3
    have hmain := MainLoop.exactProgram_prob_ge (h := h) (p := p + 1) (Λ := Λ) hfit hcorr (H := H') (x := x)
      (O := symObs ρ) (s := m') (μ := thermalMean H.energy (observable x A)) (a := 5 * ε / 32)
      (A := Λ * ((L : ℝ) ^ 2) ^ 2 * (1 + T) * Real.log (2 * (L : ℝ) ^ 2)) (B := C₁)
      (p₀ := Real.exp (-(Λ * (L : ℝ) ^ 2))) (ε := ε)
      (by rw [hH', symTerm_empty]) hx (symObs_isHermitian ρ) (by
        rw [← norm_observable hx]
        calc ‖observable x (symObs ρ)‖ = ‖observable x A + (observable x (symObs ρ) - observable x A)‖ := by
              rw [add_sub_cancel]
          _ ≤ 1 + ε / 32 := (norm_add_le _ _).trans (add_le_add hO1 hdiff)
          _ ≤ 2 := by linarith)
      ⟨fun e => by rw [hentry e, value_symTerm hH', sub_self, abs_zero], fun i => (hcoord _).trans (hm.fst i),
        fun i => (hcoord _).trans (hm.snd i)⟩ hε (by
          have h1 : 0 < Real.log (2 * (L : ℝ) ^ 2) := Real.log_pos (by linarith)
          have h2 : (0 : ℝ) < (L : ℝ) ^ 2 := by linarith
          have h3 : (0 : ℝ) < 1 + T := by positivity
          positivity) le_rfl (fun ℳ hℳ => ?_) (Real.exp_pos _) le_rfl hres (by
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Nat.cast_pow, Nat.cast_ofNat]
        exact hM) (by rw [Nat.cast_pow, Nat.cast_ofNat])
    · exact le_trans (by norm_num) hmain
    · -- Lemma 1 for the rounded data
      refine ⟨fun z => (trace (ℳ.branch (gibbsEnergy H'.energy (energy_isHermitian H')) z *
        scaled p k (observable x (symObs ρ)))).re, fun z => ?_, fun f hf => ?_⟩
      · rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
        have h1 := (Complex.abs_re_le_norm _).trans (GibbsEntropy.norm_trace_mul_le (ℳ.branch_posSemidef _ z)
          (ℳ.trace_branch _ (hℳ.law_pos z)) (observable x (symObs ρ) - scaled p k (observable x (symObs ρ))))
        have h2 := (norm_sub_scaled_le hs1).trans hp3
        linarith
      · exact ℳ.abs_mean_sq_mul_le_rounded (energy_isHermitian (ConstantTerm.drop H)) (energy_isHermitian H')
          (Nat.cast_nonneg T) hs1 (hs2 _ _ _) hμ (hℳ.comparison T (Nat.cast_nonneg T)) f hf

/-! ### Theorem 1 at every fixed temperature -/

/-- **Theorem 1 at a fixed temperature follows from Propositions 1 and 2** for the machine. The temperature
is a little lower there, because the rounded local terms can be larger than the exact ones. -/
theorem localEstimationAt_of_propositionTwo {R k : ℕ} {b ξ : ℝ} (hP : PropositionTwo R k (b + 1))
    (hξ : 0 < ξ) : LocalEstimationAt R k b ξ := by
  -- for a negative bound there is no interaction
  rcases lt_or_ge b 0 with hb | hb
  · refine ⟨0, fun L _ T ε hε hε4 =>
      ⟨0, by simp, fun lay => ⟨[], [], 0, by simp [Program.cost], fun H => ?_⟩⟩⟩
    have h1 := H.strength (0, 0)
    have h2 : 0 ≤ ∑ Z with (0, 0) ∈ Z, ‖H.term Z‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  obtain ⟨C₂, hest⟩ := exists_hasEstimator R k hξ
  obtain ⟨Λ, hΛ⟩ := propositionTwo_iff.mp hP
  obtain ⟨C₁, hC₁⟩ := hΛ (ξ / 14) (by positivity)
  exact localEstimationAt_iff.mpr ⟨_, (hest hb (le_max_right Λ 1) (le_max_right C₁ 1)
    (hC₁.mono (le_max_left _ _) (le_max_left _ _))).mono (le_max_left _ _) (le_max_right _ _)⟩

/-- **Theorem 1 at every fixed temperature follows from Propositions 1 and 2** for the machine. -/
theorem localEstimation_of_propositionTwo (hP : ∀ (R k : ℕ) (b : ℝ), PropositionTwo R k b) :
    LocalEstimation := fun R k b _ hξ => localEstimationAt_of_propositionTwo (hP R k (b + 1)) hξ

end LocalExpectations
