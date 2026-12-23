import LocalExpectations.PropositionTwoProof
import LocalExpectations.ExpExp

/-!
# Theorem 1 with the constant `exp (exp (C (1 + b)⁴))`, from rules for local computations

`localEstimationExplicit_of_analysis` proves `LocalEstimationExplicit R k ξ` from `LocalAnalysisExplicit R k`
(ExplicitStatements.lean). These are the statements `LocalEstimationAt` and `LocalAnalysis` with constants of
the form `expExp C b = exp (exp (C (1 + b)⁴))`, where `C` does not depend on the bound `b` for the
interaction. The programs are the same as at a fixed temperature. Only the constants have to be followed:

* `Numbers.expExpLE_costConst`: the constant `Numbers.costConst` for the number of bit operations
  (RunningTime.lean) consists of the constants of Proposition 2, combined by sums, products, powers and
  logarithms. So it has the form `expExp C b` if they have it. The constant `Numbers.digitsConst` for the
  number of digits of the input does not depend on `b`.
* `propositionTwoExplicit_of_rules`: the programs of Propositions 1 and 2 from the rules, for all temperatures
  at once. A power of the constants that depend on `b` is counted as a part of the size of the problem. Then
  all other constants do not depend on `b`, and the calculation of ProgramBounds.lean applies as it is.
* `localEstimationExplicit_of_propositionTwo`: Theorem 1 from these programs. This is `exists_hasEstimator`
  (TheoremOneProof.lean) for every `b`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ENNReal

namespace LocalExpectations

/-! ### The constant for the running time -/

namespace Numbers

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
  have hc1 : (1 : ℝ) ≤ 256 * 8 ^ k := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hc0 : (0 : ℝ) < 256 * 8 ^ k := by linarith
  have hR (t : ParamsB) := hC t.b t.nonneg t.L t.p (t.η / (256 * 8 ^ k)) (div_pos t.pos hc0)
    ((div_le_self t.pos.le hc1).trans t.le)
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
    refine ⟨(256 * 8 ^ k) ^ ξ, fun t => ⟨hf0 t, (h t).trans ?_⟩⟩
    rw [t.size_div hc0, Real.mul_rpow hc0.le (hs0 t), Nat.cast_one, one_mul, hQrpow, mul_left_comm]
    have := hs0 t
    gcongr
    exact (expExp_mono (le_max_left _ _) _).trans (hFξ t)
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

theorem localEstimationExplicit_iff {R k : ℕ} {ξ : ℝ} :
    LocalEstimationExplicit R k ξ ↔ ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → HasEstimator R k b ξ C (expExp C b) := Iff.rfl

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
