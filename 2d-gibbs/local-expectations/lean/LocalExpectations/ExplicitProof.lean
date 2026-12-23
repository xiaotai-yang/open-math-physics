import LocalExpectations.AssemblyNumbersSized
import LocalExpectations.BranchLocalMeansSized
import LocalExpectations.ExpExp
import LocalExpectations.ExplicitStatements
import LocalExpectations.InstrumentComparisonSized
import LocalExpectations.LocalAnalysisProof
import LocalExpectations.LongConst
import LocalExpectations.MeasurementSetupSized
import LocalExpectations.PitchBounds
import LocalExpectations.ProgramsExplicit
import LocalExpectations.SmallRulesSized

/-!
# Theorem 1 with the explicit temperature dependence of Eq. (6)

The constant of Theorem 1 is `exp (exp (C (1 + β J)⁴))` for observables on `k` sites, where `C` depends only
on the range `R`, on `k` and on the exponent `ξ`.

The pitch `m` of the mesh satisfies `log m ≤ C (1 + β J)⁴` (MeasurementSetupSized.lean). All lengths, the
number of digits per step and the logarithms of all other constants are at most powers of `m`, with exponents
that do not depend on the temperature (`exists_numbersLE`). So the constants are at most `exp (m^e)`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement InputShape

/-! ### All numbers are powers of the pitch -/

/-- **All numbers of a local computation are at most a power of the pitch**, with an exponent that does not
depend on the temperature. -/
theorem exists_numbersLE (R k e e₃ γ₁ γ₂ Q₁ Q₂ K : ℕ) {C c c₂ : ℝ} (hC : 1 ≤ C) {CL : ℝ}
    (hCL : ∀ (b : ℝ) (s : ℕ), 0 ≤ b → CL * (1 + b) ≤ Real.log s → longConst R 10000 b 1 ≤ s) (hCL' : CL ≤ C)
    {g Q : ℕ} : ∃ E : ℕ, ∀ (b : ℝ) (𝒩 : MeasurementNumbers), 0 ≤ b → 𝒩.c₁ = γ₁ → 𝒩.c₂ = γ₂ → 𝒩.Sized e →
      𝒩.Small (inputBound R b) Q g C c → ∀ p₀ : ℕ, (p₀ : ℝ) ≤ ballCard R + 3 + 2 * (𝒩.m : ℝ) ^ e₃ →
        NumbersLE 𝒩
          (max k (3 * (2 * readRadius 𝒩.ρ 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) + 1) ^ 2))
          (readRadius 𝒩.ρ 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m)) p₀ (5 * 𝒩.k + 3) Q₂ K
          (inputBound R b) b c₂
          (longConst R 10000 (inputBound R b) 1)
          (𝒩.κ ^ nearCount 𝒩.D₁ 𝒩.D₂ (stepColors 𝒩.D₁ 𝒩.D₂) (4 * 𝒩.m) 𝒩.k) (Q₁ * 𝒩.ρ ^ 9 : ℕ)
          ((𝒩.m : ℝ) ^ E) ∧
        (𝒩.L₀ + b + 2 : ℝ) ≤ (𝒩.m : ℝ) ^ E ∧ (5 * 𝒩.k + 3 : ℝ) ≤ (𝒩.m : ℝ) ^ E := by
  classical
  let ι := {q : ℝ × MeasurementNumbers // 0 ≤ q.1 ∧ q.2.c₁ = γ₁ ∧ q.2.c₂ = γ₂ ∧ q.2.Sized e ∧
    q.2.Small (inputBound R q.1) Q g C c}
  let m : ι → ℕ := fun i => i.1.2.m
  have hm : ∀ i, 2 ≤ m i := fun i => i.2.2.2.2.1.two_le
  -- the lengths
  have hnat : ∀ {f : ι → ℕ}, (∀ i, f i ≤ i.1.2.m ^ e) → PowerLE m fun i => (f i : ℝ) := fun {f} hf =>
    ⟨e, fun i => by
      change (f i : ℝ) ≤ ((i.1.2.m : ℕ) : ℝ) ^ e
      exact_mod_cast hf i⟩
  have hs : PowerLE m fun i => (i.1.2.s : ℝ) := hnat fun i => by have := i.2.2.2.2.1.lengths_le; omega
  have hρ : PowerLE m fun i => (i.1.2.ρ : ℝ) := hnat fun i => by have := i.2.2.2.2.1.lengths_le; omega
  have hD₁ : PowerLE m fun i => (i.1.2.D₁ : ℝ) := hnat fun i => by have := i.2.2.2.2.1.lengths_le; omega
  have hD₂ : PowerLE m fun i => (i.1.2.D₂ : ℝ) := hnat fun i => by have := i.2.2.2.2.1.lengths_le; omega
  have hk : PowerLE m fun i => (i.1.2.k : ℝ) := hnat fun i => i.2.2.2.2.1.k_le
  have hL₀ : PowerLE m fun i => (i.1.2.L₀ : ℝ) := hnat fun i => i.2.2.2.2.1.L₀_le
  have hm1 : PowerLE m fun i => (i.1.2.m : ℝ) := PowerLE.self
  have c0 : ∀ x : ℝ, PowerLE m fun _ => x := PowerLE.const hm
  -- the reach and the radius of the steps
  have h1 : PowerLE m fun i => (stepReach i.1.2.D₁ i.1.2.D₂ : ℝ) :=
    ((((c0 2).mul hD₁ (by simp) (by simp)).add hm ((c0 2).mul hD₂ (by simp) (by simp))).add hm
      (c0 3)).mono fun i => by
      rw [stepReach]; push_cast; rfl
  have h2 : PowerLE m fun i => (stepColors i.1.2.D₁ i.1.2.D₂ : ℝ) := by
    refine (((c0 5).mul ((((c0 4).mul h1 (by simp) (by simp)).add hm (c0 1)).pow (fun i => by positivity) 2)
      (by simp)      (fun i => by positivity)).add hm (c0 1)).mono fun i => ?_
    rw [stepColors]; push_cast; linarith [sq_nonneg (4 * (stepReach i.1.2.D₁ i.1.2.D₂ : ℝ) + 1)]
  have h3 : PowerLE m fun i => (stepRadius i.1.2.D₁ i.1.2.D₂ (4 * i.1.2.m) : ℝ) := by
    refine ((((c0 2).mul h1 (by simp) (by simp)).add hm (c0 3)).mul ((c0 4).mul hm1 (by simp) (by simp))
      (fun i => by positivity) (fun i => by positivity)).mono fun i => ?_
    rw [stepRadius]; push_cast; exact le_rfl
  have h4 : PowerLE m fun i =>
      (readRadius i.1.2.ρ i.1.2.D₁ i.1.2.D₂ (stepColors i.1.2.D₁ i.1.2.D₂) (4 * i.1.2.m) : ℝ) := by
    refine ((hρ.add hm ((h1.add hm (c0 3)).mul ((c0 4).mul hm1 (by simp) (by simp)) (fun i => by positivity)
      (fun i => by positivity))).add hm ((((c0 4).mul h2 (by simp) (by simp)).add hm (c0 1)).mul h3
      (fun i => by positivity) (fun i => by positivity))).mono fun i => ?_
    rw [readRadius]; push_cast; exact le_rfl
  have h5 : PowerLE m fun i =>
      (nearCount i.1.2.D₁ i.1.2.D₂ (stepColors i.1.2.D₁ i.1.2.D₂) (4 * i.1.2.m) i.1.2.k : ℝ) := by
    refine (((c0 4).mul h2 (by simp) (by simp)).mul ((((c0 5).mul hk (by simp) (by simp)).add hm (c0 3)).mul
      ((((c0 2).mul (((c0 4).mul h2 (by simp) (by simp)).mul h3 (fun i => by positivity)
        (fun i => by positivity))
        (by simp) (fun i => by positivity)).add hm (c0 1)).pow (fun i => by positivity) 2)
      (fun i => by positivity) (fun i => by positivity)) (fun i => by positivity)
      (fun i => by positivity)).mono fun i => ?_
    rw [nearCount]; push_cast; exact le_rfl
  have h6 : PowerLE m fun i => (max k (3 * (2 * readRadius i.1.2.ρ i.1.2.D₁ i.1.2.D₂
      (stepColors i.1.2.D₁ i.1.2.D₂) (4 * i.1.2.m) + 1) ^ 2) : ℕ) := by
    refine ((c0 k).max hm ((c0 3).mul ((((c0 2).mul h4 (by simp) (by simp)).add hm (c0 1)).pow
      (fun i => by positivity) 2) (by simp) (fun i => by positivity))).mono fun i => ?_
    push_cast; exact le_rfl
  have h7 : PowerLE m fun i => (5 * i.1.2.k + 3 : ℝ) := ((c0 5).mul hk (by simp) (by simp)).add hm (c0 3)
  have h8 : PowerLE m fun i => (Q₁ * i.1.2.ρ ^ 9 : ℝ) :=
    (c0 Q₁).mul (hρ.pow (by simp) 9) (by simp) (fun i => by positivity)
  have h9 : PowerLE m fun i => Real.log (1 / i.1.2.κ ^
      nearCount i.1.2.D₁ i.1.2.D₂ (stepColors i.1.2.D₁ i.1.2.D₂) (4 * i.1.2.m) i.1.2.k) := by
    refine (h5.mul (PowerLE.power e) (by simp) (fun i => by positivity)).mono fun i => ?_
    have hκ0 := i.2.2.2.2.2.κ_pos
    have hκ1 : -(i.1.2.m : ℝ) ^ e ≤ Real.log i.1.2.κ := by
      rw [Real.le_log_iff_exp_le hκ0]; exact i.2.2.2.2.1.κ_ge
    rw [one_div, Real.log_inv, Real.log_pow, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  -- the strength of the interaction
  have hb' : ∀ i : ι, inputBound R i.1.1 ≤ (i.1.2.s : ℝ) ∧ i.1.1 ≤ (i.1.2.s : ℝ) := fun i => by
    have a1 := i.2.2.2.2.2.s_large
    have a2 : (0 : ℝ) ≤ inputBound R i.1.1 := i.2.1.trans (le_inputBound R _)
    have a3 : Real.log i.1.2.s ≤ i.1.2.s := Real.log_le_self (Nat.cast_nonneg _)
    have a4 : 1 + inputBound R i.1.1 ≤ C * (1 + inputBound R i.1.1) := le_mul_of_one_le_left (by linarith) hC
    have a5 := le_inputBound R i.1.1
    exact ⟨by linarith, by linarith⟩
  have h10 : PowerLE m fun i => (ballCard R + 3 + 2 * (i.1.2.m : ℝ) ^ e₃ : ℝ) :=
    (c0 (ballCard R + 3)).add hm ((c0 2).mul (PowerLE.power e₃) (by simp) (fun i => by positivity))
  have h11 : PowerLE m fun i => (i.1.2.L₀ + i.1.2.s + 2 : ℝ) := (hL₀.add hm hs).add hm (c0 2)
  -- one exponent for all
  obtain ⟨a₁, ha₁⟩ := hs
  obtain ⟨a₂, ha₂⟩ := hρ
  obtain ⟨a₃, ha₃⟩ := c0 (γ₁ + γ₂)
  obtain ⟨a₄, ha₄⟩ := h6
  obtain ⟨a₅, ha₅⟩ := h4
  obtain ⟨a₆, ha₆⟩ := h10
  obtain ⟨a₇, ha₇⟩ := h7
  obtain ⟨a₈, ha₈⟩ := c0 Q₂
  obtain ⟨a₉, ha₉⟩ := c0 K
  obtain ⟨a₁₀, ha₁₀⟩ := c0 (1 / c₂)
  obtain ⟨a₁₁, ha₁₁⟩ := h9
  obtain ⟨a₁₂, ha₁₂⟩ := h8
  obtain ⟨a₁₃, ha₁₃⟩ := h11
  refine ⟨a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + 1, ?_⟩
  intro b 𝒩 hb e₁ e₂ hsz hsm p₀ hp₀
  set E := a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂ + a₁₃ + 1 with hE
  let i : ι := ⟨(b, 𝒩), hb, e₁, e₂, hsz, hsm⟩
  have hm2 : (2 : ℝ) ≤ 𝒩.m := by exact_mod_cast hsz.two_le
  have up : ∀ {x : ℝ} {a : ℕ}, x ≤ (𝒩.m : ℝ) ^ a → a ≤ E → x ≤ (𝒩.m : ℝ) ^ E := fun h h' =>
    h.trans (pow_le_pow_right₀ (by linarith) h')
  have hbs := hb' i
  have hs' : (𝒩.s : ℝ) ≤ (𝒩.m : ℝ) ^ E := up (ha₁ i) (by omega)
  refine ⟨⟨?_, hbs.1.trans hs', ?_, hs', up (ha₂ i) (by omega), ?_, up (ha₄ i) (by omega),
    up (ha₅ i) (by omega), hp₀.trans (up (ha₆ i) (by omega)), ?_, up (ha₈ i) (by omega),
    up (ha₉ i) (by omega), up (ha₁₀ i) (by omega), ?_,
    up (ha₁₁ i) (by omega), ?_⟩, ?_, up (ha₇ i) (by omega)⟩
  · calc (2 : ℝ) ≤ (𝒩.m : ℝ) ^ 1 := by rw [pow_one]; exact hm2
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  · rw [abs_of_nonneg hb]; exact hbs.2.trans hs'
  · rw [e₁, e₂]; exact up (ha₃ i) (by omega)
  · push_cast; exact up (ha₇ i) (by omega)
  · refine le_trans (hCL _ _ (hb.trans (le_inputBound R b)) (le_trans ?_ hsm.s_large)) hs'
    exact mul_le_mul_of_nonneg_right hCL' (by linarith [hb.trans (le_inputBound R b)])
  · push_cast; exact up (ha₁₂ i) (by omega)
  · refine le_trans ?_ (up (ha₁₃ i) (by omega))
    have := hbs.2
    change b ≤ (𝒩.s : ℝ) at this
    change (𝒩.L₀ + b + 2 : ℝ) ≤ 𝒩.L₀ + 𝒩.s + 2
    linarith

/-! ### The assembly -/

/-- **What the analysis delivers, with explicit constants.** -/
theorem localAnalysisExplicit (R k : ℕ) : LocalAnalysisExplicit R k := by
  choose Q₁ C₁ c₁ hQ₁ hc₁ hgood using exists_good_sized R
  obtain ⟨Q₂, K, C₂, c₂, hQ₂, hmeans⟩ := exists_branch_localMeans_sized R
  obtain ⟨CL, hCL1, hCL⟩ := longConst_le_of_log_le R 10000 zero_le_one
  obtain ⟨γ₁, γ₂, e, C', hS⟩ := exists_sized_measurementSetup R 11
    (fun a a' => Q₁ a a' + Q₂ a a' ^ 2 * 22 ^ 11)
    (fun a a' => max CL (max (C₁ a a') (C₂ a a'))) (fun a a' => min (c₁ a a') (c₂ a a'))
    (fun a a' => lt_min (hc₁ a a') (hQ₂ a a').2)
  obtain ⟨e₁, hgood⟩ := hgood γ₁ γ₂ e
  obtain ⟨e₂, hmeans⟩ := hmeans γ₁ γ₂ e
  set CI : ℝ := 1 + inputBound R 1 with hCI
  have hCI0 : 0 ≤ CI := by linarith [le_inputBound R 1]
  have hinput : ∀ b : ℝ, 0 ≤ b → 1 + inputBound R b ≤ CI * (1 + b) := fun b hb => one_add_inputBound_le hb R
  obtain ⟨E, hE⟩ := exists_numbersLE R k e (max e₁ e₂) γ₁ γ₂ (Q₁ γ₁ γ₂) (Q₂ γ₁ γ₂) (K γ₁ γ₂) (c₂ := c₂ γ₁ γ₂)
    (g := 11) (Q := Q₁ γ₁ γ₂ + Q₂ γ₁ γ₂ ^ 2 * 22 ^ 11) (c := min (c₁ γ₁ γ₂) (c₂ γ₁ γ₂))
    (hCL1.trans (le_max_left _ (max (C₁ γ₁ γ₂) (C₂ γ₁ γ₂)))) hCL (le_max_left _ _)
  -- powers of the pitch are exponentials of `(1 + b)^4`
  set D₀ : ℝ := |C'| * CI ^ 4 with hD₀
  have hD₀0 : 0 ≤ D₀ := by positivity
  have hexp : ∀ {b : ℝ} {𝒩 : MeasurementNumbers}, 0 ≤ b → 2 ≤ 𝒩.m →
      Real.log 𝒩.m ≤ C' * (1 + inputBound R b) ^ 4 →
        ∀ n : ℕ, (𝒩.m : ℝ) ^ n ≤ Real.exp (n * D₀ * (1 + b) ^ 4) :=
    fun {b 𝒩} hb hm hlog n => by
      have hb' : 0 ≤ inputBound R b := hb.trans (le_inputBound R b)
      refine pow_le_exp_of_log (by omega) (hlog.trans ?_) n
      calc C' * (1 + inputBound R b) ^ 4 ≤ |C'| * (CI * (1 + b)) ^ 4 := by
            refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
            exact pow_le_pow_left₀ (by linarith) (hinput b hb) 4
        _ = D₀ * (1 + b) ^ 4 := by rw [hD₀]; ring
  have hone : ∀ {b : ℝ}, 0 ≤ b → (1 : ℝ) ≤ (1 + b) ^ 4 := fun hb => one_le_pow₀ (by linarith)
  refine ⟨max 1 (e₁ * D₀), fun ξ hξ => ?_⟩
  obtain ⟨eₙ, hnum⟩ := exists_programNumbers_sized R k hξ
  obtain ⟨eₛ, hsmall⟩ := exists_small_rules_sized R k hξ
  refine ⟨(E * (eₙ + eₛ + 1) : ℕ) * D₀, fun b hb L _ p η hη hη' => ?_⟩
  have hb' : 0 ≤ inputBound R b := hb.trans (le_inputBound R b)
  obtain ⟨𝒩, hγ₁, hγ₂, hlog, hsz, hsm, hS⟩ := hS (inputBound R b) hb'
  have hm2 : (2 : ℝ) ≤ 𝒩.m := by exact_mod_cast hsz.two_le
  have hpow := fun n : ℕ => hexp hb hsz.two_le hlog n
  -- the constant of the measurement
  set Λ := expExp (max 1 (e₁ * D₀)) b with hΛ
  have hΛ4 : 4 ≤ Λ := by
    have a1 : (1 : ℝ) ≤ max 1 (e₁ * D₀) * (1 + b) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (hone hb)
    have a2 : (2 : ℝ) ≤ Real.exp (max 1 (e₁ * D₀) * (1 + b) ^ 4) := by
      have := Real.add_one_le_exp (max 1 (e₁ * D₀) * (1 + b) ^ 4); linarith
    have a3 : (2 : ℝ) ^ 2 ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have a4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [a4]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ Real.exp 2 := a3
      _ ≤ Λ := Real.exp_le_exp.mpr a2
  -- the other constant
  set X := expExp ((E * (eₙ + eₛ + 1) : ℕ) * D₀) b with hX
  have hXpow : ∀ {n : ℕ}, n ≤ eₙ + eₛ + 1 → Real.exp (((𝒩.m : ℝ) ^ E) ^ n) ≤ X := fun {n} hn => by
    refine Real.exp_le_exp.mpr ?_
    rw [← pow_mul]
    refine (hpow (E * n)).trans (Real.exp_le_exp.mpr ?_)
    have : ((E * n : ℕ) : ℝ) ≤ (E * (eₙ + eₛ + 1) : ℕ) := by exact_mod_cast Nat.mul_le_mul_left E hn
    gcongr
  have hQ : 1 ≤ (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
    refine Real.one_le_rpow ?_ hξ.le
    have := (AssemblyNumbers.inputNumber_bounds (p := p) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) hη hη').1
    rw [AssemblyNumbers.inputNumber] at this
    linarith
  have hQ0 : 0 ≤ (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by linarith
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  rcases le_or_gt L 𝒩.L₀ with hL | hL
  · -- small tori
    obtain ⟨-, hL₀, -⟩ := hE b 𝒩 hb hγ₁ hγ₂ hsz hsm 0 (by push_cast; positivity)
    obtain ⟨𝓡, h1, h2, h3⟩ := hsmall hb hΛ4 𝒩.L₀ L hL p η hη hη'
    have hY : Real.exp ((𝒩.L₀ + b + 2 : ℝ) ^ eₛ) ≤ X :=
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hL₀ eₛ)).trans (hXpow (by omega))
    exact ⟨𝓡, h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY hL2) hQ0),
      h2.trans (mul_le_mul_of_nonneg_right hY hQ0), h3.trans (mul_le_mul_of_nonneg_right hY hQ0)⟩
  -- large tori
  obtain ⟨S⟩ := hS L hL.le
  have h𝒩₁ : 𝒩.Small (inputBound R b) (Q₁ γ₁ γ₂) 9 (C₁ γ₁ γ₂) (c₁ γ₁ γ₂) :=
    hsm.mono hb' (Nat.le_add_right _ _) (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
      (min_le_left _ _)
  have h𝒩₂ : 𝒩.Small (inputBound R b) (Q₂ 𝒩.c₁ 𝒩.c₂ ^ 2 * 22 ^ 11) 11 (C₂ 𝒩.c₁ 𝒩.c₂) (c₂ 𝒩.c₁ 𝒩.c₂) := by
    rw [hγ₁, hγ₂]
    exact hsm.mono hb' (Nat.le_add_left _ _) le_rfl ((le_max_right _ _).trans (le_max_right _ _))
      (min_le_right _ _)
  obtain ⟨ε₁, Λ₁, hε₁, hΛ₁, hΛ₁', hg⟩ := hgood 𝒩 (inputBound R b) hb' hγ₁ hγ₂ h𝒩₁ hsz
  obtain ⟨ε₂, hε₂, hm'⟩ := hmeans hγ₁ hγ₂ hsz h𝒩₂
  -- the precision of the rounded Hamiltonian
  have hε : Real.exp (-(𝒩.m : ℝ) ^ max e₁ e₂) ≤ min ε₁ ε₂ := by
    refine le_min (le_trans ?_ hε₁) (le_trans ?_ hε₂) <;>
      refine Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ (by linarith) ?_))
    exacts [le_max_left _ _, le_max_right _ _]
  have hε0 : 0 < min ε₁ ε₂ := (Real.exp_pos _).trans_le hε
  obtain ⟨p₀, hp₀, hp₀', hp₀''⟩ := exists_rounding_digits R hε0
  have hp₀b : (p₀ : ℝ) ≤ ballCard R + 3 + 2 * (𝒩.m : ℝ) ^ max e₁ e₂ := by
    refine hp₀''.trans (add_le_add_right (max_le (by positivity) ?_) _)
    have a1 : Real.log (1 / min ε₁ ε₂) ≤ (𝒩.m : ℝ) ^ max e₁ e₂ := by
      rw [one_div, Real.log_inv, neg_le, Real.le_log_iff_exp_le hε0]; exact hε
    have a2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have a3 : (0 : ℝ) ≤ (𝒩.m : ℝ) ^ max e₁ e₂ := by positivity
    nlinarith
  obtain ⟨hN, -, hk⟩ := hE b 𝒩 hb hγ₁ hγ₂ hsz hsm p₀ hp₀b
  have hΛ₀ : (0 : ℝ) < (Q₁ γ₁ γ₂ * 𝒩.ρ ^ 9 : ℕ) := by
    exact_mod_cast Nat.mul_pos (hQ₁ _ _) (Nat.pow_pos h𝒩₁.one_le_ρ)
  obtain ⟨𝔫, 𝔭, hx₀, h𝔫, h𝔭, hcost, hD⟩ := hnum hb' h𝒩₁.one_le_ρ (hQ₂ γ₁ γ₂).1 (hQ₂ γ₁ γ₂).2
    (by linarith [(longConst_bounds R 10000 hb' zero_le_one).1]) (pow_pos h𝒩₁.κ_pos _)
    (pow_le_one₀ h𝒩₁.κ_pos.le h𝒩₁.κ_le) hΛ₀ hN S.G S.scale_M S.scale_s p η hη hη'
  obtain ⟨𝓡, h1, h2, h3⟩ := exists_rules S (zeroInteraction L 2 R hb') h𝒩₁.κ_pos h𝒩₁.κ_le hΛ₀
    (fun H H' hH => (hg S _ H H' hH).2) hp₀ (hp₀'.trans (min_le_left _ _)) (hη'.trans (by norm_num))
    h𝔫.one_lt_Λ h𝔫.μ_pos h𝔫.μ_le_one h𝔫.one_le_A' h𝔭 hx₀.ge fun 𝒮 e he a₁ a₂ X₀ hs X hX =>
      hm' (longGateWords R 10000 zero_le_one) 𝒮 S _ e he (by rw [a₁]; exact hp₀'.trans (min_le_right _ _))
        (by rw [a₂, hγ₁, hγ₂]; exact h𝔫) X₀ hs X hX
  have hΛΛ : Λ₁ ≤ Λ := hΛ₁'.trans (Real.exp_le_exp.mpr ((hpow e₁).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))))
  have hY : Real.exp (((𝒩.m : ℝ) ^ E) ^ eₙ) ≤ X := hXpow (by omega)
  have hkX : (5 * 𝒩.k + 3 : ℝ) ≤ X := by
    refine hk.trans (le_trans ?_ (hXpow (n := 1) (by omega)))
    rw [pow_one]
    linarith [Real.add_one_le_exp ((𝒩.m : ℝ) ^ E)]
  refine ⟨𝓡.mono hΛΛ, ?_, ?_, ?_⟩
  · calc ((𝓡.mono hΛΛ).d : ℝ) ≤ (5 * 𝒩.k + 3) * (L : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ X * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hkX hL2
      _ ≤ X * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ :=
        le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hL2) hQ
  · change (𝓡.cost : ℝ) ≤ _
    rw [h2]
    exact hcost.trans (mul_le_mul_of_nonneg_right hY hQ0)
  · change (𝓡.D + 1 : ℝ) ≤ _
    rw [h3]
    exact hD.trans (mul_le_mul_of_nonneg_right hY hQ0)

/-- **Proposition 2 with explicit constants**, for observables on `k` sites. -/
theorem propositionTwoExplicit (R k : ℕ) : PropositionTwoExplicit R k :=
  propositionTwoExplicit_of_rules (localAnalysisExplicit R k)

/-- **Theorem 1 with the explicit temperature dependence of Eq. (6)**, for observables on `k` sites. -/
theorem localEstimationExplicit (R k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : LocalEstimationExplicit R k ξ :=
  localEstimationExplicit_of_analysis (localAnalysisExplicit R k) hξ

/-! ### Proposition 1 -/

/-- On a small torus the measurement with one label and no effect is enough. -/
theorem hasComparison_of_side_le {L R : ℕ} [NeZero L] {b Λ : ℝ} (H : Interaction L 2 R b)
    (hΛ : 2 * (L : ℝ) + 4 ≤ Λ) : HasComparison H Λ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  refine hasComparison_of_good (goodMeasurement_trivial H (by linarith)) ?_ fun z => ?_
  · push_cast
    nlinarith
  · rw [branch_trivial]
    exact decays_gibbs_small _ hΛ

/-- **Proposition 1 with the explicit constant** `e^{L_β} = exp (exp (C (1 + β J)⁴))` of Eq. (12), where `C`
depends only on the range. -/
theorem comparisonTheorem (R : ℕ) : ComparisonTheorem R := by
  choose Q C₁ c hQ hc hgood using exists_good_sized R
  obtain ⟨γ₁, γ₂, e, C', hS⟩ := exists_sized_measurementSetup R 9 Q C₁ c hc
  obtain ⟨e₁, hgood⟩ := hgood γ₁ γ₂ e
  -- one power of the pitch for all three constants
  obtain ⟨E, hE⟩ : ∃ E : ℕ, ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ e₁ + (Q γ₁ γ₂ * ((m : ℝ) ^ e) ^ 9 +
      (2 * (m : ℝ) ^ e + 4)) ≤ (m : ℝ) ^ E := by
    let f : {m : ℕ // 2 ≤ m} → ℕ := fun i => i.1
    have hf : ∀ i, 2 ≤ f i := fun i => i.2
    obtain ⟨E, hE⟩ := (PowerLE.power (m := f) e₁).add hf (((PowerLE.const hf (Q γ₁ γ₂ : ℝ)).mul
      ((PowerLE.power e).pow (fun i => by positivity) 9) (fun _ => Nat.cast_nonneg _)
      (fun i => by positivity)).add hf (((PowerLE.const hf 2).mul (PowerLE.power e) (fun _ => zero_le_two)
      (fun i => by positivity)).add hf (PowerLE.const hf 4)))
    exact ⟨E, fun m hm => hE ⟨m, hm⟩⟩
  refine ⟨max 1 (E * |C'|), by positivity, fun b L _ H => ?_⟩
  -- there is no interaction with a negative bound
  have hb : 0 ≤ b := Restoration.strength_nonneg H
  obtain ⟨𝒩, hγ₁, hγ₂, hlog, hsz, hsm, hS⟩ := hS b hb
  have hm2 : (2 : ℝ) ≤ 𝒩.m := by exact_mod_cast hsz.two_le
  set Λ := Real.exp (Real.exp (max 1 (E * |C'|) * (1 + b) ^ 4)) with hΛ
  have hX : Real.exp ((𝒩.m : ℝ) ^ E) ≤ Λ := by
    refine Real.exp_le_exp.mpr ((pow_le_exp_of_log (by have := hsz.two_le; omega) (hlog.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))) E).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum := hE 𝒩.m hsz.two_le
  have h0 : (0 : ℝ) ≤ (𝒩.m : ℝ) ^ e₁ := by positivity
  have h1 : (0 : ℝ) ≤ Q γ₁ γ₂ * ((𝒩.m : ℝ) ^ e) ^ 9 := by positivity
  have h2 : (0 : ℝ) ≤ (𝒩.m : ℝ) ^ e := by positivity
  have h3 := Real.add_one_le_exp ((𝒩.m : ℝ) ^ E)
  rcases le_or_gt L 𝒩.L₀ with hL | hL
  · refine hasComparison_of_side_le H (le_trans ?_ hX)
    have h4 : (L : ℝ) ≤ (𝒩.m : ℝ) ^ e := by exact_mod_cast hL.trans hsz.L₀_le
    linarith
  · obtain ⟨S⟩ := hS L hL.le
    obtain ⟨ε₀, Λ₁, hε₀, hΛ₁, hΛ₁', hg⟩ := hgood 𝒩 b hb hγ₁ hγ₂ hsm hsz
    obtain ⟨hd, hg, hdec⟩ := hg S H H H fun Z => by
      rw [sub_self, norm_zero]; exact (Real.exp_pos _).le.trans hε₀
    have h5 : Λ₁ ≤ Λ := hΛ₁'.trans ((Real.exp_le_exp.mpr (by linarith)).trans hX)
    have h6 : ((Q γ₁ γ₂ * 𝒩.ρ ^ 9 : ℕ) : ℝ) ≤ Λ := by
      have h7 : (𝒩.ρ : ℝ) ≤ (𝒩.m : ℝ) ^ e := by
        have := hsz.lengths_le
        exact_mod_cast (by omega : 𝒩.ρ ≤ 𝒩.m ^ e)
      have h8 : (𝒩.ρ : ℝ) ^ 9 ≤ ((𝒩.m : ℝ) ^ e) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) h7 9
      have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (Q γ₁ γ₂))
      push_cast
      linarith
    have hQρ : (0 : ℝ) < (Q γ₁ γ₂ * 𝒩.ρ ^ 9 : ℕ) := by
      exact_mod_cast Nat.mul_pos (hQ _ _) (Nat.pow_pos hsm.one_le_ρ)
    exact hasComparison_of_good (hg.mono h5) (hd.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
      fun z => (hdec z).mono hQρ h6

end LocalExpectations
