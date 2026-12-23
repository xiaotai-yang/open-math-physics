import LocalExpectations.ProgramBounds
import LocalExpectations.ExpExp

/-!
# Theorem 1 with the constant `exp (exp (C (1 + b)⁴))`, from rules for local computations

`localEstimationExplicit_of_analysis` proves `LocalEstimationExplicit R k ξ` from `LocalAnalysisExplicit R k`
(ExplicitStatements.lean). These are the statements `LocalEstimationAt` and `LocalAnalysis` with constants of
the form `expExp C b = exp (exp (C (1 + b)⁴))`, where `C` does not depend on the bound `b` for the
interaction. The programs are the same as at a fixed temperature. Only the constants have to be followed:

* `Numbers.exists_numbers_explicit`: the numbers of the main loop (RunningTime.lean) with their constants. The
  constant `Numbers.digitsConst` for the number of digits of the input does not depend on `b`. The constant
  `Numbers.costConst` for the number of bit operations consists of the constants of Proposition 2, combined
  by sums, products, powers and logarithms. So it has the form `expExp C b` if they have it.
* `exists_hasEstimator`: Theorem 1 from the programs of Propositions 1 and 2, at one temperature and with
  these constants.
* `propositionTwoExplicit_of_rules`: these programs from the rules, for all temperatures at once. A power of
  the constants that depend on `b` is counted as a part of the size of the problem. Then all other constants
  do not depend on `b`, and the calculation of ProgramBounds.lean applies as it is.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-! ### The numbers of the main loop with explicit constants -/

namespace Numbers

/-- The constant for the number of digits of the input. It does not depend on the temperature. -/
def digitsConst (k : ℕ) (C₂ : ℝ) : ℝ := 2 * (Real.log (2 ^ (k + 1) * max C₂ 64) + (2 : ℕ))

/-- The constant for the number of steps of the chain. -/
def stepsConst (C₁ Λ : ℝ) : ℝ := 20000 * (2 * Λ ^ 2 + C₁ ^ 2)

/-- The constant for the cost of a call: `C₁` times the size of the call to the power `ξ / 14`. -/
def callConst (k : ℕ) (ξ C₂ C₁ Λ : ℝ) : ℝ :=
  C₁ * (128 * (2 ^ (k + 1) * max C₂ 64) * stepsConst C₁ Λ) ^ (ξ / 14)

/-- The constant for the number of digits of the sum. -/
def sumConst (k : ℕ) (ξ C₂ C₁ Λ : ℝ) : ℝ :=
  callConst k ξ C₂ C₁ Λ + 2 * (Real.log (stepsConst C₁ Λ) + (4 : ℕ)) * (2 / ξ) + 2

/-- The constant for the number of bit operations. -/
def costConst (k : ℕ) (ξ C₂ cE cb C₁ Λ : ℝ) : ℝ :=
  cE * (digitsConst k C₂ * (2 / ξ) + cb) + callConst k ξ C₂ C₁ Λ + sumConst k ξ C₂ C₁ Λ +
    2 * (stepsConst C₁ Λ * (2 / ξ)) * (5 * sumConst k ξ C₂ C₁ Λ + 2 * callConst k ξ C₂ C₁ Λ + 2)

/-- **The numbers of the main loop, with explicit constants.** This is `exists_numbers`, where the constant
for the number `p` of digits is `digitsConst k C₂`, and the constant for the number of bit operations is
`costConst k ξ C₂ cE cb C₁ Λ`. -/
theorem exists_numbers_explicit (k : ℕ) {C₁ C₂ Λ ξ cE cb n T ε : ℝ} (hξ : 0 < ξ) (hC₁ : 1 ≤ C₁) (hΛ : 1 ≤ Λ)
    (hcE : 0 ≤ cE) (hcb : 0 ≤ cb) (hn : 1 ≤ n) (hT : 0 ≤ T) (hε : 0 < ε) (hε4 : ε < 1 / 4) : ∃ p h : ℕ,
      (p : ℝ) ≤ digitsConst k C₂ * Real.log (2 * n * (1 + T) / ε) ∧
      2 ^ k * (C₂ * n ^ 2 * (1 + T) / ε) ≤ 2 ^ p ∧ 2 ^ (k + 1) / 2 ^ p ≤ ε / 32 ∧
      10000 * (Λ * n ^ 2 * (1 + T) * Real.log (2 * n) * (1 + Λ * n) + C₁ ^ 2) / ε ^ 2 ≤ 2 ^ h ∧
      1 / (64 * 2 ^ h) ≤ ε / 64 ∧
      ∀ conv prep query step len K : ℝ, 0 ≤ query → 0 ≤ step → conv ≤ cE * n * (p + cb) →
        prep ≤ C₁ * n * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        query ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        step ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        len ≤ C₁ * (2 ^ (p + 1) * (2 * n) / (1 / (64 * 2 ^ h))) ^ (ξ / 14) →
        0 ≤ K → K ≤ len + h + 2 →
        conv + (prep + (K + (2 ^ h + 1) * (query + (5 * K + 2) + step))) ≤
          costConst k ξ C₂ cE cb C₁ Λ * (n ^ 3 * (1 + T) / ε ^ 2) * (2 * n * (1 + T) / ε) ^ ξ := by
  have hC₃ : 64 ≤ max C₂ 64 := le_max_right _ _
  have h2k : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = 2 ^ (k + 1) * max C₂ 64 := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 20000 * (2 * Λ ^ 2 + C₁ ^ 2) := ⟨_, rfl⟩
  have hC₄1 : 1 ≤ C₄ := by rw [hC₄]; nlinarith
  have hC₅1 : 1 ≤ C₅ := by rw [hC₅]; nlinarith
  obtain ⟨C₇, hC₇⟩ : ∃ C₇ : ℝ, C₇ = (128 * C₄ * C₅) ^ (ξ / 14) := ⟨_, rfl⟩
  have hC₇0 : 0 ≤ C₇ := by rw [hC₇]; positivity
  obtain ⟨C₉, hC₉⟩ : ∃ C₉ : ℝ, C₉ = 2 * (Real.log C₄ + (2 : ℕ)) := ⟨_, rfl⟩
  have hC₉0 : 0 ≤ C₉ := by have := Real.log_nonneg hC₄1; rw [hC₉]; positivity
  obtain ⟨C₁₀, hC₁₀⟩ : ∃ C₁₀ : ℝ, C₁₀ = 2 * (Real.log C₅ + (4 : ℕ)) := ⟨_, rfl⟩
  have hC₁₀0 : 0 ≤ C₁₀ := by have := Real.log_nonneg hC₅1; rw [hC₁₀]; positivity
  have hC₈0 : 0 ≤ 2 / ξ := by positivity
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₅0 : 0 ≤ C₅ := by linarith
  have hdigits : digitsConst k C₂ = C₉ := by rw [digitsConst, hC₉, hC₄]
  have hc : costConst k ξ C₂ cE cb C₁ Λ = cE * (C₉ * (2 / ξ) + cb) + C₁ * C₇ + (C₁ * C₇ + C₁₀ * (2 / ξ) + 2) +
      2 * (C₅ * (2 / ξ)) * (5 * (C₁ * C₇ + C₁₀ * (2 / ξ) + 2) + 2 * (C₁ * C₇) + 2) := by
    rw [costConst, sumConst, callConst, stepsConst, hdigits, hC₁₀, hC₇, hC₅, hC₄]
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_precision (C := max C₂ 64) (n := n) (T := T) (ε := ε) k hC₃ hn hT hε hε4
  obtain ⟨h, hh1, hh2, hh3⟩ := exists_steps (C := C₁) (Λ := Λ) (n := n) (T := T) (ε := ε) hC₁ hΛ hn hT hε hε4
  have hQ8 := size_ge hn hT hε hε4
  have hQ0 : 0 < size n T ε := by linarith
  have hlQ := log_size_ge hn hT hε hε4
  have hlQQ : Real.log (size n T ε) ≤ size n T ε := (Real.log_le_sub_one_of_pos hQ0).trans (by linarith)
  have hS := le_steps hn hT hε hε4
  have hS1 : 1 ≤ steps n T ε := hn.trans hS
  rw [← hC₄] at hp2
  rw [← hC₅] at hh2
  have hh4 : (2 : ℝ) ^ h ≤ C₅ * size n T ε ^ 4 := by
    refine hh2.trans ?_
    calc C₅ * steps n T ε * Real.log (size n T ε) ≤ C₅ * size n T ε ^ 3 * size n T ε := by
          gcongr
          exact steps_le hn hT hε hε4
      _ = C₅ * size n T ε ^ 4 := by ring
  have hplQ : (p : ℝ) ≤ C₉ * Real.log (size n T ε) := by rw [hC₉]; exact exponent_le hC₄1 hlQ hQ0 hp2
  have hhlQ : (h : ℝ) ≤ C₁₀ * Real.log (size n T ε) := by rw [hC₁₀]; exact exponent_le hC₅1 hlQ hQ0 hh4
  have hX := call_le hξ (by linarith) (by linarith) hC₅0 (two_mul_le_size hn hT hε hε4) hp2 hh4
  rw [← hC₇] at hX
  have hY1 : 1 ≤ size n T ε ^ (ξ / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hYY : size n T ε ^ (ξ / 2) * size n T ε ^ (ξ / 2) = size n T ε ^ ξ := by
    rw [← Real.rpow_add hQ0]; congr 1; ring
  have hlY : Real.log (size n T ε) ≤ 2 / ξ * size n T ε ^ (ξ / 2) := by
    calc Real.log (size n T ε) ≤ size n T ε ^ (ξ / 2) / (ξ / 2) := Real.log_le_rpow_div hQ0.le (by positivity)
      _ = 2 / ξ * size n T ε ^ (ξ / 2) := by field_simp
  refine ⟨p, h, by rw [hdigits]; exact hplQ, ?_, hp3, hh1, hh3, ?_⟩
  · refine le_trans ?_ hp1
    have h1T : 0 ≤ 1 + T := by linarith
    gcongr
    exact le_max_left _ _
  · intro conv prep query step len K hq0 hs0 hconv hprep hquery hstep hlen hK0 hK
    have h1 := cost_le (by linarith) hS hS1 hY1 hC₁0 hC₅0 hC₇0 hC₈0 hC₉0 hC₁₀0 hcE hcb hlY hX hplQ hhlQ hh2
      hq0 hs0 hconv hprep hquery hstep hlen hK0 hK
    rw [← hc, hYY, ← mul_assoc] at h1
    exact h1

/-- The constant for the number of bit operations has the form of the constant of Theorem 1, if the constants
of the programs have it. -/
theorem expExpLE_costConst {ι : Type*} {b C₁ Λ cb : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (k : ℕ) {ξ cE : ℝ} (C₂ : ℝ)
    (hξ : 0 < ξ) (hC₁0 : ∀ i, 1 ≤ C₁ i) (hΛ0 : ∀ i, 1 ≤ Λ i) (hcb0 : ∀ i, 0 ≤ cb i)
    (hC₁ : ExpExpLE b C₁) (hΛ : ExpExpLE b Λ) (hcb : ExpExpLE b cb) :
    ExpExpLE b fun i => costConst k ξ C₂ cE (cb i) (C₁ i) (Λ i) := by
  have con (c : ℝ) : ExpExpLE b fun _ => c := .const hb c
  have h0 (i : ι) : 0 ≤ C₁ i := zero_le_one.trans (hC₁0 i)
  have h1 (i : ι) : 0 ≤ Λ i := zero_le_one.trans (hΛ0 i)
  have hξ' : 0 ≤ 2 / ξ := by positivity
  have hC₄ : (1 : ℝ) ≤ 2 ^ (k + 1) * max C₂ 64 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      ((by norm_num : (1 : ℝ) ≤ 64).trans (le_max_right _ _))
  have hdigits : 0 ≤ digitsConst k C₂ := by
    have := Real.log_nonneg hC₄
    rw [digitsConst]; positivity
  -- the number of steps
  have hsteps0 (i : ι) : 1 ≤ stepsConst (C₁ i) (Λ i) := by
    have h2 := one_le_pow₀ (n := 2) (hC₁0 i)
    have h3 : 0 ≤ Λ i ^ 2 := sq_nonneg _
    rw [stepsConst]; linarith
  have hsteps : ExpExpLE b fun i => stepsConst (C₁ i) (Λ i) :=
    (con 20000).mul hb (((con 2).mul hb (hΛ.pow hb h1 2) fun i => sq_nonneg _).add hb (hC₁.pow hb h0 2))
      fun i => by positivity
  have hsteps1 (i : ι) : 0 ≤ stepsConst (C₁ i) (Λ i) := zero_le_one.trans (hsteps0 i)
  -- the cost of a call
  have hcall0 (i : ι) : 0 ≤ callConst k ξ C₂ (C₁ i) (Λ i) := by
    have := h0 i
    have := hsteps1 i
    rw [callConst]; positivity
  have hcall : ExpExpLE b fun i => callConst k ξ C₂ (C₁ i) (Λ i) := by
    have h4 : ExpExpLE b fun i => 128 * (2 ^ (k + 1) * max C₂ 64) * stepsConst (C₁ i) (Λ i) :=
      hsteps.const_mul hb _ hsteps1
    have h5 (i : ι) : 0 ≤ 128 * (2 ^ (k + 1) * max C₂ 64) * stepsConst (C₁ i) (Λ i) := by
      have := hsteps1 i
      positivity
    exact hC₁.mul hb (h4.rpow hb h5 (by positivity)) fun i => Real.rpow_nonneg (h5 i) _
  -- the number of digits of the sum
  have hsum0 (i : ι) : 0 ≤ sumConst k ξ C₂ (C₁ i) (Λ i) := by
    have := hcall0 i
    have := Real.log_nonneg (hsteps0 i)
    rw [sumConst]; positivity
  have hsum : ExpExpLE b fun i => sumConst k ξ C₂ (C₁ i) (Λ i) :=
    (hcall.add hb (((con 2).mul hb ((hsteps.log hsteps1).add hb (con (4 : ℕ))) fun i => by
      have := Real.log_nonneg (hsteps0 i)
      positivity).mul hb (con (2 / ξ)) fun _ => hξ')).add hb (con 2)
  -- all together
  refine ((((con cE).mul hb ((con (digitsConst k C₂ * (2 / ξ))).add hb hcb) fun i => ?_).add hb hcall).add hb
    hsum).add hb (((con 2).mul hb (hsteps.mul hb (con (2 / ξ)) fun _ => hξ') fun i => ?_).mul hb
      ((((con 5).mul hb hsum hsum0).add hb ((con 2).mul hb hcall hcall0)).add hb (con 2)) fun i => ?_)
  · have := hcb0 i
    positivity
  · have := hsteps1 i
    positivity
  · have := hsum0 i
    have := hcall0 i
    positivity

end Numbers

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

theorem localEstimationExplicit_iff :
    LocalEstimationExplicit R k ξ ↔ ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → HasEstimator R k b ξ C (expExp C b) := Iff.rfl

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

/-- The constant for the cost of the conversion of the input. -/
def convertConst (R k : ℕ) : ℝ := 14 * (2 * (8 ^ ballCard R + 4 ^ k) + 2 * k) + 2

/-- **Theorem 1 at one temperature, with explicit constants.** This is `localEstimationAt_of_propositionTwo`
without hidden constants: the constant for the number of digits does not depend on `b`, and the constant for
the number of bit operations is `Numbers.costConst`. The programs of Propositions 1 and 2 are used for the
bound `b + 1`, because the rounded local terms can be larger than the exact ones. -/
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

/-! ### Proposition 2 for all temperatures -/

/-- **Propositions 1 and 2 with an explicit temperature dependence**: the constants of `PropositionTwo` have
the form `exp (exp (C (1 + b)⁴))`. The constant `C₀` of Proposition 1 depends only on `R` and `k`. -/
def PropositionTwoExplicit (R k : ℕ) : Prop :=
  ∃ C₀ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → HasPrograms R k b (expExp C₀ b) ξ (expExp C b)

/-- The parameters of Proposition 2 together with the bound `b` for the interaction. -/
structure ParamsB extends Params where
  b : ℝ
  nonneg : 0 ≤ b

/-- **Propositions 1 and 2 with an explicit temperature dependence, from rules for local computations.** The
calculation with powers of the size `Q` is used for the number `F(b)^{j₀} Q`, where `F(b)` bounds all
constants of the rules and `j₀ ξ ≥ 1`. In this way every constant that depends on `b` becomes a part of the
size, and all other constants do not depend on `b`. -/
theorem propositionTwoExplicit_of_rules {R k : ℕ} (hA : LocalAnalysisExplicit R k) :
    PropositionTwoExplicit R k := by
  obtain ⟨C₀, hC₀⟩ := hA
  refine ⟨C₀, fun ζ hζ => ?_⟩
  -- a smaller exponent
  obtain ⟨ξ, hξ, hξζ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ((2 * k + 4 : ℕ) : ℝ) * ξ ≤ ζ := by
    refine ⟨ζ / (2 * k + 4 : ℕ), by positivity, le_of_eq ?_⟩
    field_simp
  obtain ⟨C, hC⟩ := hC₀ ξ hξ
  -- the rules with a better accuracy
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 256 * 8 ^ k := ⟨_, rfl⟩
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hR (t : ParamsB) := hC t.b t.nonneg t.L t.p (t.η / (256 * 8 ^ k)) (hc ▸ div_pos t.pos hc0)
    ((hc ▸ div_le_self t.pos.le hc1).trans t.le)
  choose 𝓡 hd hcost hD using hR
  -- the size, with a power of the constants that depend on the temperature
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, 1 ≤ (j₀ : ℝ) * ξ := by
    obtain ⟨j₀, h⟩ := exists_nat_ge (1 / ξ)
    exact ⟨j₀, by rwa [div_le_iff₀ hξ] at h⟩
  let F : ParamsB → ℝ := fun t => expExp (max C 1) t.b
  let Q : ParamsB → ℝ := fun t => F t ^ j₀ * t.size
  have hF (t : ParamsB) : 1 ≤ F t := one_le_expExp _ _
  have hF0 (t : ParamsB) : 0 ≤ F t := zero_le_one.trans (hF t)
  have hFj (t : ParamsB) : 1 ≤ F t ^ j₀ := one_le_pow₀ (hF t)
  have hs0 (t : ParamsB) : 0 ≤ t.size := zero_le_one.trans t.one_le_size
  have hQrpow (t : ParamsB) (s : ℝ) : Q t ^ s = (F t ^ j₀) ^ s * t.size ^ s :=
    Real.mul_rpow (by linarith [hFj t]) (hs0 t)
  have hFξ (t : ParamsB) : F t ≤ (F t ^ j₀) ^ ξ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hF0 t)]
    exact Real.self_le_rpow_of_one_le (hF t) hj₀
  -- a bound with a constant that depends on the temperature is a bound by a power of the new size
  have hbound {f : ParamsB → ℝ} (hf0 : ∀ t, 0 ≤ f t)
      (h : ∀ t, f t ≤ expExp C t.b * (2 ^ t.p * (2 * (t.L : ℝ) ^ 2) / (t.η / (256 * 8 ^ k))) ^ ξ) :
      PowBound Q ξ 1 f := by
    refine ⟨c ^ ξ, fun t => ⟨hf0 t, (h t).trans ?_⟩⟩
    have h1 : 2 ^ t.p * (2 * (t.L : ℝ) ^ 2) / (t.η / (256 * 8 ^ k)) = c * t.size := by
      rw [Params.size, hc]
      have := t.pos.ne'
      field_simp
    rw [h1, Real.mul_rpow hc0.le (hs0 t), Nat.cast_one, one_mul, hQrpow]
    calc expExp C t.b * (c ^ ξ * t.size ^ ξ) ≤ (F t ^ j₀) ^ ξ * (c ^ ξ * t.size ^ ξ) := by
          have := hs0 t
          exact mul_le_mul_of_nonneg_right ((expExp_mono (le_max_left _ _) _).trans (hFξ t)) (by positivity)
      _ = _ := by ring
  have bb : PowBound Q ξ 1 fun t => (⌈t.b⌉₊ : ℝ) := by
    refine ⟨1, fun t => ⟨Nat.cast_nonneg _, ?_⟩⟩
    have h1 : 1 ≤ t.size ^ ξ := Real.one_le_rpow t.one_le_size hξ.le
    rw [Nat.cast_one, one_mul, one_mul, hQrpow]
    calc (⌈t.b⌉₊ : ℝ) ≤ 1 + t.b := by rw [add_comm]; exact (Nat.ceil_lt_add_one t.nonneg).le
      _ ≤ (1 + t.b) ^ 4 := le_self_pow₀ (by linarith [t.nonneg]) (by norm_num)
      _ ≤ Real.exp (1 * (1 + t.b) ^ 4) := by rw [one_mul]; linarith [Real.add_one_le_exp ((1 + t.b) ^ 4)]
      _ ≤ F t := (exp_le_expExp 1 t.b).trans (expExp_mono (le_max_right _ _) _)
      _ ≤ (F t ^ j₀) ^ ξ := hFξ t
      _ ≤ (F t ^ j₀) ^ ξ * t.size ^ ξ := le_mul_of_one_le_right (Real.rpow_nonneg (by linarith [hFj t]) _) h1
  have bd : PowBound Q ξ 1 fun t => ((𝓡 t).d / (t.L : ℝ) ^ 2 : ℝ) := by
    refine hbound (fun t => by positivity) fun t => ?_
    rw [div_le_iff₀ (zero_lt_one.trans_le t.one_le_side)]
    calc _ ≤ _ := hd t
      _ = _ := by ring
  obtain ⟨K, hK⟩ := Rules.exists_implementations hξ hξζ (fun t => t.pos) (fun t => t.le) 𝓡 (Q := Q)
    (fun t => t.le_size.trans (le_mul_of_one_le_left (hs0 t) (hFj t))) bb bd
    (hbound (fun t => Nat.cast_nonneg _) hcost) (hbound (fun t => by positivity) hD)
  -- one constant of the form `expExp`
  have hb (b : {b : ℝ // 0 ≤ b}) : 0 ≤ (b : ℝ) := b.2
  have hG : ExpExpLE (fun b : {b : ℝ // 0 ≤ b} => (b : ℝ)) fun b => |K| * (expExp (max C 1) b ^ j₀) ^ ζ :=
    (((ExpExpLE.self (max C 1)).pow hb (fun b => (expExp_pos _ _).le) j₀).rpow hb
      (fun b => pow_nonneg (expExp_pos _ _).le _) hζ.le).const_mul hb _
      fun b => Real.rpow_nonneg (pow_nonneg (expExp_pos _ _).le _) _
  obtain ⟨C', hC'⟩ := hG
  refine ⟨C', fun b hb0 L _ p η hη hη4 => ?_⟩
  let t : ParamsB := ⟨⟨L, inferInstance, p, η, hη, hη4⟩, b, hb0⟩
  have hX : (0 : ℝ) ≤ t.size ^ ζ := Real.rpow_nonneg (hs0 t) _
  have h1 : |K| * (F t ^ j₀) ^ ζ ≤ expExp C' b := hC' ⟨b, hb0⟩
  have h2 : K * Q t ^ ζ ≤ expExp C' b * t.size ^ ζ := by
    rw [hQrpow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h1) hX
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith [hFj t]) _)
  have h3 : K ≤ expExp C' b :=
    (le_abs_self K).trans ((le_mul_of_one_le_right (abs_nonneg K) (Real.one_le_rpow (hFj t) hζ.le)).trans h1)
  obtain ⟨𝓘, e1, e2, e3, e4, e5, e6⟩ := hK t
  refine ⟨𝓘, e1, e2.trans ?_, e3.trans h2, e4.trans h2, e5.trans h2,
    e6.trans (mul_le_mul_of_nonneg_right h3 (by positivity))⟩
  calc K * (t.L : ℝ) ^ 2 * Q t ^ ζ = (t.L : ℝ) ^ 2 * (K * Q t ^ ζ) := by ring
    _ ≤ (t.L : ℝ) ^ 2 * (expExp C' b * t.size ^ ζ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [Params.size]; ring

/-! ### Theorem 1 with the constant of Eq. (6) -/

/-- **Theorem 1 with an explicit temperature dependence, from Propositions 1 and 2.** -/
theorem localEstimationExplicit_of_propositionTwo {R k : ℕ} (hP : PropositionTwoExplicit R k) {ξ : ℝ}
    (hξ : 0 < ξ) : LocalEstimationExplicit R k ξ := by
  obtain ⟨C₂, hest⟩ := exists_hasEstimator R k hξ
  obtain ⟨C₀, hC₀⟩ := hP
  obtain ⟨C₁, hC₁⟩ := hC₀ (ξ / 14) (by positivity)
  have hb (b : {b : ℝ // 0 ≤ b}) : 0 ≤ (b : ℝ) := b.2
  -- all constants, as functions of `b`
  have h1 := Numbers.expExpLE_costConst (b := fun b : {b : ℝ // 0 ≤ b} => (b : ℝ))
    (C₁ := fun b => expExp C₁ (b + 1)) (Λ := fun b => expExp C₀ (b + 1)) (cb := fun b => ⌈(b : ℝ)⌉₊ + 4) hb k
    (cE := convertConst R k) C₂ hξ (fun _ => one_le_expExp _ _) (fun _ => one_le_expExp _ _)
    (fun _ => by positivity) (.of_add_one hb (.self C₁)) (.of_add_one hb (.self C₀))
    (((ExpExpLE.temperature hb).ceil hb hb).add hb (.const hb 4))
  obtain ⟨C, hC, hcost⟩ := h1.exists_ge (Numbers.digitsConst k C₂)
  exact ⟨C, fun b hb0 => (hest hb0 (one_le_expExp _ _) (one_le_expExp _ _)
    (hC₁ (b + 1) (by linarith))).mono hC (hcost ⟨b, hb0⟩)⟩

/-- **Theorem 1 with an explicit temperature dependence, from rules for local computations.** For
interactions of range `R` with `β J ≤ b` and observables on `k` sites the constant of Theorem 1 is
`exp (exp (C (1 + b)⁴))`, where `C` depends only on `R`, `k` and `ξ`. -/
theorem localEstimationExplicit_of_analysis {R k : ℕ} (hA : LocalAnalysisExplicit R k) {ξ : ℝ} (hξ : 0 < ξ) :
    LocalEstimationExplicit R k ξ :=
  localEstimationExplicit_of_propositionTwo (propositionTwoExplicit_of_rules hA) hξ

/-- The theorem with explicit constants contains the theorem at every fixed temperature. -/
theorem LocalEstimationExplicit.localEstimationAt {R k : ℕ} {ξ : ℝ} (h : LocalEstimationExplicit R k ξ)
    {b : ℝ} (hb : 0 ≤ b) : LocalEstimationAt R k b ξ := by
  obtain ⟨C, hC⟩ := localEstimationExplicit_iff.mp h
  exact localEstimationAt_iff.mpr ⟨_, (hC b hb).mono (le_max_left C (expExp C b)) (le_max_right _ _)⟩

end LocalExpectations
