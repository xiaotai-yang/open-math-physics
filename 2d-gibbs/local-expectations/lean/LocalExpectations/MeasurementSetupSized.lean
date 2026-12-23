import LocalExpectations.ExplicitStatements
import LocalExpectations.PassesSized
import LocalExpectations.RandomChoicesSized

/-!
# The numbers of the measurement, with their sizes

`exists_measurementSetup` in MeasurementSetup.lean fixes the numbers of the measurement for one strength `b`
of the interaction. For the explicit temperature dependence in Eq. (6) we need to know how these numbers grow
with `b`.

**Main result.** `exists_sized_measurementSetup`: for every `b ≥ 0` there are numbers with the following
properties, and every large torus has a measurement with these numbers.
* The pitch `m` of the mesh is at most `exp (C' (1 + b)⁴)`.
* All lengths and the number `k` of digits per step are at most `m^e`.
* The weight `κ` of a step is at least `exp (-m^e)`.
* The numbers of colors, the exponent `e` and the constant `C'` do not depend on `b`.

**The number of digits per step.** The `k` digits of a step are a code for its letters: for the two random
boxes, the replacement at a junction and the term at a corridor. The number of letters is exponential in a
power of `m`. MeasurementSetup.lean uses as many digits as there are letters. This is enough at a fixed
temperature, but it is too much here, because the tables of the program are indexed by the digits. In this
file `k` is the logarithm of the number of letters, `digitNumber`. So `k` is at most a power of `m`.

**The proof.** The passes come from `localPassesSized`, the laws of the boxes from
`random_choices_vertices_sized` and `random_choices_edges_sized`, and the lengths from
`exists_parameters_pow`. Let `ρ = m^{h₀}` be the size of the regions.
* `lengths_le`: the sizes of the boxes and the exponents of all bounds are at most `ρ`.
* `digitNumber_le`: there are at most `4 e^ρ` letters, so `k ≤ 2 ρ + 3`.
* `exp_le_stepWeight`: the weight of a step is at least `exp (-10 ρ)`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
open LocalMeasurement

namespace MeasurementSetupSized

/-! ### Words of digits as a code for the letters -/

/-- Words of `k` digits represent every alphabet with at most `q ^ k` letters. -/
theorem exists_letters_sized {β : Type*} [Fintype β] [Nonempty β] {q k : ℕ} (h : Fintype.card β ≤ q ^ k) :
    ∃ s : (Fin k → Fin q) → β, Function.Surjective s := by
  have h₁ : Fintype.card β ≤ Fintype.card (Fin k → Fin q) := by
    rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h₁
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- The number of binary digits for `n` letters. -/
def digitNumber (n : ℕ) : ℕ := Nat.clog 2 n + 1

theorem digitNumber_pos (n : ℕ) : 0 < digitNumber n := Nat.succ_pos _

theorem le_two_pow_digitNumber (n : ℕ) : n ≤ 2 ^ digitNumber n :=
  (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))

/-- The number of digits is linear in the logarithm of the number of letters. -/
theorem digitNumber_le {n ρ : ℕ} (h : (n : ℝ) ≤ 4 * Real.exp ρ) : digitNumber n ≤ 2 * ρ + 3 := by
  have h₁ : Real.exp ρ ≤ 4 ^ ρ := by
    rw [← mul_one (ρ : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have h₂ : n ≤ 2 ^ (2 * ρ + 2) := by
    have h₃ : (n : ℝ) ≤ 2 ^ (2 * ρ + 2) := by
      calc (n : ℝ) ≤ 4 * 4 ^ ρ := h.trans (by linarith)
        _ = 2 ^ (2 * ρ + 2) := by rw [pow_add, pow_mul]; norm_num; ring
    exact_mod_cast h₃
  exact Nat.succ_le_succ (Nat.clog_le_of_le_pow h₂)

/-! ### The sizes -/

/-- **The size `ρ` of the regions bounds all lengths** and the exponents in the bounds for the passes and for
the laws of the boxes. -/
theorem lengths_le {m d₁ l₂ d₂ ρ D₁ D₂ : ℕ} (hm : 2 ≤ m) (h : (m + d₁ + l₂ + d₂ + 2) ^ 24 ≤ ρ)
    (hD₁ : D₁ = 6 * (d₁ + (4 * 2 + 4))) (hD₂ : D₂ = 6 * (d₂ + (4 * l₂ + 6))) :
    3 ≤ ρ ∧ m ^ 4 ≤ ρ ∧ (d₁ + 2 + 10) ^ 8 ≤ ρ ∧ (d₂ + l₂ + 10) ^ 8 ≤ ρ ∧ D₁ + D₂ ≤ ρ ∧ boxSize D₁ D₂ ≤ ρ := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + d₁ + l₂ + d₂ + 2 := ⟨_, rfl⟩
  rw [← hX] at h
  have hX4 : 4 ≤ X := by omega
  have hpow : ∀ {i : ℕ}, i ≤ 24 → X ^ i ≤ ρ := fun hi => (Nat.pow_le_pow_right (by omega) hi).trans h
  have h₁ : X ≤ ρ := (pow_one X).symm.trans_le (hpow (by norm_num))
  have h₈ : ∀ {Y : ℕ}, Y ≤ 4 * X → Y ^ 8 ≤ ρ := fun {Y} hY => by
    calc Y ^ 8 ≤ (X * X) ^ 8 := Nat.pow_le_pow_left (hY.trans (Nat.mul_le_mul_right _ hX4)) 8
      _ = X ^ 16 := by ring
      _ ≤ ρ := hpow (by norm_num)
  have h₂ : D₁ + D₂ ≤ 64 * X := by omega
  refine ⟨by omega, (Nat.pow_le_pow_left (by omega) 4).trans (hpow (by norm_num : 4 ≤ 24)), h₈ (by omega),
    h₈ (by omega), ?_, ?_⟩
  · calc D₁ + D₂ ≤ 4 ^ 3 * X := h₂.trans_eq (by norm_num)
      _ ≤ X ^ 3 * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX4 3)
      _ = X ^ 4 := by ring
      _ ≤ ρ := hpow (by norm_num)
  · rw [boxSize]
    calc (2 * D₁ + 1) ^ 2 + 2 * (2 * D₂ + 1) ^ 2 ≤ (129 * X) ^ 2 + 2 * (129 * X) ^ 2 := by gcongr <;> omega
      _ = 49923 * X ^ 2 := by ring
      _ ≤ 4 ^ 8 * X ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ X ^ 8 * X ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX4 8)
      _ = X ^ 10 := by ring
      _ ≤ ρ := hpow (by norm_num)

/-- **The weight of a step is at least `exp (-10 ρ)`**, if all sizes are at most `ρ` or `e^ρ`. -/
theorem exp_le_stepWeight {k D₁ D₂ N₁ ρ : ℕ} {B : ℝ} (hρ : 3 ≤ ρ) (hk : k ≤ 2 * ρ + 3)
    (hD : boxSize D₁ D₂ ≤ ρ) (hN₀ : 0 < N₁) (hN : (N₁ : ℝ) ≤ Real.exp ρ) (hB₀ : 0 < B)
    (hB : B ≤ Real.exp ρ) :
    Real.exp (-(10 * ρ)) ≤ stepWeight 2 k (Real.exp (-ρ)) D₁ D₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3) := by
  have hN₀' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₀
  have h₁ : Real.exp (-(2 * ρ + 3)) ≤ (Fintype.card (Fin k → Fin 2) : ℝ)⁻¹ := by
    rw [Real.exp_neg, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    refine inv_anti₀ (by positivity) ?_
    calc ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
      _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hk)
  have h₂ : Real.exp (-(2 * ρ)) ≤ (1 / 3 : ℝ) ^ boxSize D₁ D₂ := by
    have h₃ : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h₄ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h₄]
      nlinarith [Real.exp_one_gt_d9]
    calc Real.exp (-(2 * ρ)) = Real.exp (-2) ^ ρ := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 3) ^ ρ := pow_le_pow_left₀ (Real.exp_pos _).le h₃ _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  have h₅ : Real.exp (-ρ) ≤ (N₁ : ℝ)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ hN₀' hN
  have h₆ : Real.exp (-ρ) ^ 3 ≤ B⁻¹ ^ 3 := by
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 3
    rw [Real.exp_neg]
    exact inv_anti₀ hB₀ hB
  have h₇ : Real.exp (-(10 * ρ)) ≤ Real.exp (-ρ) * Real.exp (-(2 * ρ + 3)) *
      (Real.exp (-(2 * ρ)) * (Real.exp (-ρ) * Real.exp (-ρ) ^ 3)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₈ : (3 : ℝ) ≤ ρ := by exact_mod_cast hρ
    push_cast
    linarith
  rw [stepWeight]
  exact h₇.trans (by gcongr)

end MeasurementSetupSized

/-! ### The random choices from boxes, with short words -/

section Choices
open MeasurementSetupSized
variable {q n : ℕ} [NeZero q] [NeZero n] {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ : ℕ}

/-- **The random choices of the measurement for given boxes, with short words.** This is `StepChoices.ofBoxes`
for words of `k` digits with `M₁ + M₂ + N₁ + N₂ ≤ q ^ k`. -/
def StepChoices.ofBoxesSized (hp₁ : ∀ c, 0 < p₁ c) (hp₁' : ∑ c, p₁ c = 1) (hp₂ : ∀ c, 0 < p₂ c)
    (hp₂' : ∑ c, p₂ c = 1) {k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hk₀ : 0 < k)
    (hk : M₁ + M₂ + N₁ + N₂ ≤ q ^ k) {lam₁ lam₂ : ℝ} (C₁ : BoxChoices (id : Vtx n → Vtx n) p₁ lam₁ D₁)
    (C₂ : BoxChoices (Prod.fst : Edg n → Vtx n) p₂ lam₂ D₂) (hn : 2 ≤ n) (hl₁ : 0 < lam₁)
    (hl₁' : lam₁ ≤ 1 / 2) (hl₂ : 0 < lam₂) (hl₂' : lam₂ ≤ 1 / 2) {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 ≤ ζ₁)
    (hζ₁' : ζ₁ ≤ 1 / 2) (hζ₂ : 0 ≤ ζ₂) (hζ₂' : ζ₂ ≤ 1 / 2) :
    StepChoices q n p₁ p₂ D₁ D₂ k (stepColors D₁ D₂) N₁ N₂ :=
  have e₁ := @exists_letters_sized (Fin M₁) _ (nonempty_choices hp₁') q k (by rw [Fintype.card_fin]; omega)
  have e₂ := @exists_letters_sized (Fin M₂) _ (nonempty_choices hp₂') q k (by rw [Fintype.card_fin]; omega)
  have e₃ := @exists_letters_sized (Fin N₁) _ ⟨⟨0, hN₁⟩⟩ q k (by rw [Fintype.card_fin]; omega)
  have e₄ := @exists_letters_sized (Fin N₂) _ ⟨⟨0, hN₂⟩⟩ q k (by rw [Fintype.card_fin]; omega)
  { lam₁ := lam₁, lam₂ := lam₂, ζ₁ := ζ₁, ζ₂ := ζ₂, C₁ := C₁, C₂ := C₂
    s₁ := e₁.choose, s₂ := e₂.choose, sd := e₃.choose, sc := e₄.choose
    color := (exists_step_coloring n (2 * stepReach D₁ D₂)).choose
    surj_s₁ := e₁.choose_spec, surj_s₂ := e₂.choose_spec, surj_sd := e₃.choose_spec, surj_sc := e₄.choose_spec
    color_ne := (exists_step_coloring n (2 * stepReach D₁ D₂)).choose_spec
    two_le := hn
    k_pos := hk₀
    p₁_pos := hp₁, sum_p₁ := hp₁', p₂_pos := hp₂, sum_p₂ := hp₂'
    lam₁_pos := hl₁, lam₁_le := hl₁', lam₂_pos := hl₂, lam₂_le := hl₂'
    ζ₁_nonneg := hζ₁, ζ₁_le := hζ₁', ζ₂_nonneg := hζ₂, ζ₂_le := hζ₂' }

end Choices

/-! ### The numbers exist -/

open MeasurementSetupSized

/-- **Every large torus has a measurement, with numbers of explicit size.** The numbers of colors `γ₁`, `γ₂`,
the exponent `e` and the constant `C'` do not depend on the strength `b` of the interaction. They depend only
on the range `R`, on the power `g` and on the functions `Q`, `C`, `c` in the conditions. -/
theorem exists_sized_measurementSetup (R g : ℕ) (Q : ℕ → ℕ → ℕ) (C c : ℕ → ℕ → ℝ)
    (hc : ∀ c₁ c₂, 0 < c c₁ c₂) :
    ∃ (γ₁ γ₂ e : ℕ) (C' : ℝ), ∀ b : ℝ, 0 ≤ b → ∃ 𝒩 : MeasurementNumbers, 𝒩.c₁ = γ₁ ∧ 𝒩.c₂ = γ₂ ∧
      Real.log 𝒩.m ≤ C' * (1 + b) ^ 4 ∧ 𝒩.Sized e ∧ 𝒩.Small b (Q γ₁ γ₂) g (C γ₁ γ₂) (c γ₁ γ₂) ∧
      ∀ (L : ℕ) [NeZero L], 𝒩.L₀ ≤ L → Nonempty (MeasurementSetup 𝒩 R b L) := by
  obtain ⟨h₁, h₂, c₁, c₂, hpass⟩ := localPassesSized 2 R le_rfl
  obtain ⟨h₀, a₀, hpar⟩ := exists_parameters_pow (Q c₁ c₂) g h₁ h₂ 24 (hc c₁ c₂)
  -- the power `a`
  set a : ℕ := max a₀ ⌈C c₁ c₂⌉₊ with ha
  obtain ⟨C', hpass⟩ := hpass a
  refine ⟨c₁, c₂, h₀ + 4, C', fun b hb => ?_⟩
  obtain ⟨s, m, N₁, N₂, B, hm, hlog, hN₁', hN₂', hB', hms, hs, hB, hpass⟩ := hpass b hb
  have haC : C c₁ c₂ ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hb1 : 0 ≤ 1 + b := by linarith
  have hs₀ : C c₁ c₂ * (1 + b) ≤ Real.log s := (mul_le_mul_of_nonneg_right haC hb1).trans hs
  have has : (a : ℝ) ≤ Real.log s := (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)).trans hs
  obtain ⟨hρ, hη, hcs, ζ₁, ζ₂, d₁, l₂, d₂, hζ₁, hζ₁', hζ₂, hζ₂', hq₁, hq₂, hd₁, hdl, hl₂, hd₂, hla, hsize⟩ :=
    hpar a s m (le_max_left _ _) hm hms has
  set ρ : ℕ := m ^ h₀ with hρdef
  have hm0 : 0 < m := by omega
  have hρ1 : 1 ≤ ρ := by omega
  -- the laws of the boxes
  have hl₂0 : (2 : ℝ) ≤ l₂ := by exact_mod_cast hl₂
  have hlam₂0 : 0 < 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2 := by positivity
  have hlam₂1 : 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M₁, p₁, hp₁, hp₁', hV⟩ := random_choices_vertices_sized (l := 2) (d := d₁) (ζ := ζ₁)
    (lam := 1 / (4 * 10 ^ 6) / (2 : ℕ) ^ 2) le_rfl hζ₁ (by linarith) (by positivity) le_rfl
      (by exact_mod_cast hd₁)
  obtain ⟨M₂, p₂, hp₂, hp₂', hE⟩ := random_choices_edges_sized (l := l₂) (d := d₂) (ζ := ζ₂)
    (lam := 1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2) hl₂ hζ₂ (by linarith) hlam₂0 le_rfl hd₂
  set D₁ : ℕ := 6 * (d₁ + (4 * 2 + 4)) with hD₁
  set D₂ : ℕ := 6 * (d₂ + (4 * l₂ + 6)) with hD₂
  -- all exponents are at most `ρ`
  obtain ⟨hρ3, hmρ, hY₁, hY₂, hDρ, hbox⟩ := lengths_le hm hsize hD₁ hD₂
  have toρ : ∀ {t : ℕ} {x : ℝ}, t ≤ ρ → x ≤ Real.exp t → x ≤ Real.exp ρ := fun ht hx =>
    hx.trans (Real.exp_le_exp.mpr (by exact_mod_cast ht))
  have hp₁μ : ∀ c, Real.exp (-ρ) ≤ p₁ c := fun c =>
    (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hY₁))).trans (hp₁ c)
  have hp₂μ : ∀ c, Real.exp (-ρ) ≤ p₂ c := fun c =>
    (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hY₂))).trans (hp₂ c)
  have hN₁ρ : (N₁ : ℝ) ≤ Real.exp ρ := toρ hmρ (by exact_mod_cast hN₁')
  have hN₂ρ : (N₂ : ℝ) ≤ Real.exp ρ := toρ hmρ (by exact_mod_cast hN₂')
  have hBρ : B ≤ Real.exp ρ := toρ hmρ (by exact_mod_cast hB')
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  -- there are replacements, and the size `s` is at most `m`
  obtain ⟨hN₁, hN₂, hsm⟩ : 0 < N₁ ∧ 0 < N₂ ∧ s ≤ m := by
    haveI : NeZero m := ⟨hm0.ne'⟩
    obtain ⟨G, n, _, sq, F, -, -, hzw, -⟩ := hpass m le_rfl ρ hρ
    set P := F.P (zeroInteraction m 2 R hb) with hP
    have := P.nonempty_Ξ
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.pos_of_ne_zero fun h => ?_, by omega⟩
    · subst h
      exact ((F.ι (zeroInteraction m 2 R hb) 0).symm (Classical.choice (P.nonempty_Ξ 0))).elim0
    · subst h
      have a₁ := posDef_of_ge hB0
        ((P.bounds₂ ∅ fun v => Classical.choice (P.nonempty_Ξ v)).S_ge (testedAll (0, false)))
      exact ((nonempty_of_posDef a₁ (P.S_eq₂ ∅ _ (testedAll (0, false)))).some).elim0
  have ht0 : (0 : ℝ) < (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 := by positivity
  have ht1 : (N₁ : ℝ)⁻¹ * B⁻¹ ^ 3 ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN₁))
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB))
  -- the number of digits is logarithmic
  set k : ℕ := digitNumber (M₁ + M₂ + N₁ + N₂) with hk
  have hkρ : k ≤ 2 * ρ + 3 := by
    refine digitNumber_le ?_
    have a₁ := card_letters_le hp₁μ hp₁'
    have a₂ := card_letters_le hp₂μ hp₂'
    push_cast
    linarith
  -- powers of `m`
  have hme : m ^ (h₀ + 4) = m ^ 4 * ρ := by rw [pow_add, mul_comm]
  have hm16 : 16 ≤ m ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hm 4)
  have h10 : 10 * ρ ≤ m ^ (h₀ + 4) := hme ▸ Nat.mul_le_mul_right _ (by omega)
  let 𝒩 : MeasurementNumbers :=
    { c₁ := c₁, c₂ := c₂, s := s, m := m, L₀ := m, N₁ := N₁, N₂ := N₂, ρ := ρ, M₁ := M₁, M₂ := M₂,
      D₁ := D₁, D₂ := D₂, k := k, δ₁ := 1 / 10 ^ 30, Λ₁ := (m : ℝ) ^ h₁, δ₂ := 1 / (m : ℝ) ^ a,
      Λ₂ := (m : ℝ) ^ h₂, η := Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)), B := B,
      κ := stepWeight 2 k (Real.exp (-ρ)) D₁ D₂ ((N₁ : ℝ)⁻¹ * B⁻¹ ^ 3), ζ₁ := ζ₁, ζ₂ := ζ₂, p₁ := p₁
      p₂ := p₂ }
  have hμ1 : Real.exp (-(ρ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  refine ⟨𝒩, rfl, rfl, hlog, ⟨hm, ?_, ?_, ?_, ?_⟩, ⟨hs₀, hρ1, hη, hcs, hq₁, hq₂, ?_, ?_, Real.exp_pos _, hζ₁,
    hζ₂⟩, fun L _ hL => ?_⟩
  · change m ≤ m ^ (h₀ + 4)
    omega
  · change s + ρ + D₁ + D₂ ≤ m ^ (h₀ + 4)
    omega
  · change k ≤ m ^ (h₀ + 4)
    omega
  · refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (exp_le_stepWeight hρ3 hkρ hbox hN₁ hN₁ρ hB0 hBρ)
    exact_mod_cast h10
  · exact stepWeight_pos (Real.exp_pos _) ht0
  · exact stepWeight_le_one hμ1 ht0 ht1
  -- the measurement on one torus
  obtain ⟨G, n, _, sq, F, hM, hGs, hzw, hn, hA, hsq⟩ := hpass L hL ρ hρ
  obtain ⟨Bx₁, hcl₁⟩ := hV n
  obtain ⟨Bx₂, hcl₂⟩ := hE n
  let ch := StepChoices.ofBoxesSized (fun c => (Real.exp_pos _).trans_le (hp₁ c)) hp₁'
    (fun c => (Real.exp_pos _).trans_le (hp₂ c)) hp₂' hN₁ hN₂ (digitNumber_pos _) (le_two_pow_digitNumber _)
    Bx₁ Bx₂ hn (by positivity) (by norm_num) hlam₂0 hlam₂1 hζ₁.le (by linarith) hζ₂.le (by linarith)
  have hδ₁ : (1 : ℝ) / 10 ^ 30 ≤ ch.lam₁ ^ 4 := by
    change (1 : ℝ) / 10 ^ 30 ≤ (1 / (4 * 10 ^ 6) / (2 : ℕ) ^ 2) ^ 4
    norm_num
  have hrad := (instrument_radius_le hm D₁ D₂ hD₁ hD₂).trans hsize
  have htab : PassFamily.tableRadius ρ G.zw D₁ D₂ (4 * m) ≤ 11 * ρ := by
    have e₁ : G.zw ≤ ρ := by rw [Scales.zw, hM, hGs]; omega
    have e₂ : (stepReach D₁ D₂ + 4) * (4 * m) ≤ ρ := by
      refine le_trans ?_ hrad
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine Nat.mul_le_mul_right _ ?_
      rw [groupReach]; omega
    rw [PassFamily.tableRadius]; omega
  exact ⟨{ G := G, n := n, sq := sq, F := F, ch := ch, hδ₁ := hδ₁, hδ₂ := hla, hB := hB, hζ₁ := rfl
           hζ₂ := rfl, scale_M := hM, scale_s := hGs, amp := hA, dist := hsq, table_le := htab
           lower := fun H₀ H => (F.design ch hδ₁ hla hB H₀ H).lower (Real.exp_pos _) hμ1 hp₁μ hp₂μ
           small := fun H₀ H X₀ hX₀ y => (F.design ch hδ₁ hla hB H₀ H).smallGroups hsq hcl₁ (by norm_num) hcl₂
             (by omega) hrad hX₀ y }⟩

end LocalExpectations
