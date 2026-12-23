import LocalExpectations.AssemblyNumbers
import LocalExpectations.InstrumentComparison
import LocalExpectations.Rules
import LocalExpectations.SmallTori

/-!
# The rules for small tori

`LocalAnalysis` in Rules.lean asks for rules for the local computations on all tori, with numbers that are
smaller than every power of `Q = 2^p 2 L² / η`. This file proves the part `L ≤ L₀`, for any fixed `L₀`.

**The measurement.** On a small torus no measurement is needed. The label has one digit without effect
(`trivialMeasurement`), so the only branch is the Gibbs state. Its means are quotients of two functions of all
input bits (`localRules_small` in SmallTori.lean).

**The numbers.** Only the precision `p` and the accuracy `η` are not bounded, and `p` and `log (1 / η)` are at
most a constant times `log Q`. Let `t` be about the square root of `log Q`.
* The digits of weight at least `2^{-2t}`, up to a constant, are read from tables. These are at most `C t`
  bits, so the tables have the size `e^{C t}`.
* The low digits have the offset `p₂ = t`. Their influence on the energy is bounded, because `p ≤ 2 t²`. Their
  weights are at least `2^t`, so only products of at most `C t` low digits matter.
* One local computation needs at most `e^{C t (1 + log t)}` gates. This is smaller than every power of `Q`,
  which is about `e^{t²}` (`exists_power_le` in AssemblyNumbers.lean).

**Main results.**
* `exists_small_rules`: the part `L ≤ L₀` of `LocalAnalysis`.
* `exists_small_rules_of_le`: the same for every constant `Λ ≥ 4` of the comparison.
* `localAnalysis_of_large`: rules for all large tori are enough for `LocalAnalysis`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
namespace SmallRules
open AssemblyNumbers

/-! ### Numbers -/

theorem sq_le_two_mul_two_pow (t : ℕ) : t ^ 2 ≤ 2 * 2 ^ t := by
  rcases Nat.lt_or_ge t 4 with h | h
  · interval_cases t <;> norm_num
  · induction t, h using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have h1 : 2 * t + 1 ≤ t ^ 2 := by nlinarith
      calc (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) := by ring
        _ ≤ 2 * 2 ^ t + 2 * 2 ^ t := by omega
        _ = 2 * 2 ^ (t + 1) := by ring

/-! ### The shape of the input -/

section Shape
variable {L R : ℕ} [NeZero L] {b : ℝ} {p : ℕ}

/-- The input for a small torus: a label with one digit. The digits of weight at least `2^{-p₁}` are read from
tables, where `p₁` is about twice the length scale `t`. -/
def shape (L R : ℕ) [NeZero L] (b : ℝ) (p t : ℕ) : InputShape L R b p where
  d := 1
  posLabel := fun _ => 0
  p₀ := ballCard R + 2
  p₁ := 2 * t + (ballCard R + 2)
  p₂ := t
  le_p₀ := le_rfl
  p₀_le := Nat.le_add_left _ _
  p₂_le := by omega

/-- The measurement without effect. -/
def measurement (L R : ℕ) [NeZero L] (b : ℝ) (p t : ℕ) :
    HamDigits L R (width b p) → Measurement (Word (Site L) 2) (Fin (shape L R b p t).d) (Fin 2) :=
  fun _ => trivialMeasurement (Word (Site L) 2)

theorem condProb_eq (t : ℕ) (f : Fin (shape L R b p t).d) (x : (shape L R b p t).bits.Cfg) :
    (shape L R b p t).condProb (measurement L R b p t) f x = 1 / 2 := by
  have h : ∀ z, (shape L R b p t).weights (measurement L R b p t) x z = 1 / 2 := fun z => law_trivial _ z
  rw [InputShape.condProb, heatBath, h]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem branchMean_eq (t : ℕ) (x : (shape L R b p t).bits.Cfg) (O : Op (Site L) 2) :
    (shape L R b p t).branchMean (measurement L R b p t) x O =
      trace (thermal ((shape L R b p t).ham.H x).energy * O) := by
  have h : ∀ z, (measurement L R b p t ((shape L R b p t).digits x)).branch
      (gibbsEnergy ((shape L R b p t).ham.H x).energy (energy_isHermitian _)) z =
        thermal ((shape L R b p t).ham.H x).energy := fun z =>
    (branch_trivial _ z).trans (gibbs_ofHermitian_mat _ _)
  rw [InputShape.branchMean, h]

end Shape

theorem inputBound_nonneg (R : ℕ) (b : ℝ) : 0 ≤ inputBound R b := by
  unfold inputBound; positivity

theorem lowBound_nonneg (R p p₂ : ℕ) : 0 ≤ InputShape.lowBound R p p₂ := by
  unfold InputShape.lowBound; positivity

/-- The bound for the letters. -/
def letterBound (L R : ℕ) (b : ℝ) (p t : ℕ) : ℝ :=
  Real.exp (2 ^ (L ^ 2) * (inputBound R b + InputShape.lowBound R p t)) * 2 ^ (L ^ 2)

/-- The bound for the coefficients. -/
def coeffBound (L R : ℕ) (b : ℝ) : ℝ := Real.exp (2 * (2 ^ (L ^ 2) * inputBound R b)) * 2 ^ (L ^ 2)

/-- **The rules for the local computations on a small torus.** -/
theorem localRules (L R k : ℕ) [NeZero L] (b : ℝ) (p t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    LocalRules (shape L R b p t).bits (shape L R b p t).valid (shape L R b p t).d k (k * L) L 1 1
      (letterBound L R b p t) (coeffBound L R b) η ((shape L R b p t).condProb (measurement L R b p t))
      ((shape L R b p t).branchMean (measurement L R b p t)) := by
  have h := localRules_small (shape L R b p t).ham (inputBound_nonneg R b) (lowBound_nonneg R p t)
    (shape L R b p t).valid k hη
  have e1 : (shape L R b p t).condProb (measurement L R b p t) = fun _ _ => 1 / 2 :=
    funext fun f => funext fun x => condProb_eq t f x
  have e2 : (shape L R b p t).branchMean (measurement L R b p t) =
      fun x O => trace (thermal ((shape L R b p t).ham.H x).energy * O) :=
    funext fun x => funext fun O => branchMean_eq t x O
  rw [e1, e2]
  exact h

/-! ### The sizes of the circuits -/

section Sizes
variable {L₀ R p t : ℕ} {b η : ℝ}

theorem card_le_sq {L : ℕ} [NeZero L] (hL : L ≤ L₀) (Q : Finset (Site L)) : #Q ≤ L₀ ^ 2 := by
  refine (card_le_univ Q).trans ?_
  rw [Fintype.card_prod, ZMod.card, ← sq]
  exact Nat.pow_le_pow_left hL 2

/-- The influence of the low digits on the energy is bounded. -/
theorem lowBound_le (hp : p ≤ 2 * t ^ 2) : InputShape.lowBound R p t ≤ 4 * 2 ^ (3 * ballCard R + 2) := by
  have h1 : (p : ℝ) ≤ 4 * 2 ^ t := by
    have h2 := sq_le_two_mul_two_pow t
    exact_mod_cast hp.trans (by omega : 2 * t ^ 2 ≤ 4 * 2 ^ t)
  rw [InputShape.lowBound, div_le_iff₀ (by positivity)]
  calc 2 ^ (3 * ballCard R + 2) * (p : ℝ) ≤ 2 ^ (3 * ballCard R + 2) * (4 * 2 ^ t) := by gcongr
    _ = _ := by ring

/-- The constant for the letters and the coefficients. -/
def normConst (L₀ R : ℕ) (b : ℝ) : ℝ :=
  2 ^ (L₀ ^ 2) * (2 * inputBound R b + 4 * 2 ^ (3 * ballCard R + 2) + 1)

theorem normConst_nonneg : 0 ≤ normConst L₀ R b := by
  have := inputBound_nonneg R b
  unfold normConst; positivity

theorem bounds_le {L : ℕ} (hL : L ≤ L₀) (hp : p ≤ 2 * t ^ 2) :
    letterBound L R b p t ≤ Real.exp (normConst L₀ R b) ∧ coeffBound L R b ≤ Real.exp (normConst L₀ R b) := by
  have hB := inputBound_nonneg R b
  have hε := lowBound_le (R := R) hp
  have hε0 := lowBound_nonneg R p t
  have hV : (2 : ℝ) ^ (L ^ 2) ≤ 2 ^ (L₀ ^ 2) := pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_left hL 2)
  have hV0 : (0 : ℝ) ≤ 2 ^ (L₀ ^ 2) := by positivity
  have hVe : (2 : ℝ) ^ (L ^ 2) ≤ Real.exp (2 ^ (L₀ ^ 2)) := hV.trans (by
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ (L₀ ^ 2))])
  have key : ∀ x y : ℝ, x + 2 ^ (L₀ ^ 2) ≤ y → Real.exp x * 2 ^ (L ^ 2) ≤ Real.exp y := fun x y h =>
    (mul_le_mul_of_nonneg_left hVe (Real.exp_pos x).le).trans (by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h)
  have hc : (0 : ℝ) ≤ 4 * 2 ^ (3 * ballCard R + 2) := by positivity
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · have h1 : 2 ^ (L ^ 2) * (inputBound R b + InputShape.lowBound R p t) ≤
        2 ^ (L₀ ^ 2) * (inputBound R b + 4 * 2 ^ (3 * ballCard R + 2)) :=
      mul_le_mul hV (by linarith) (by positivity) hV0
    rw [normConst]
    nlinarith [mul_nonneg hV0 hB]
  · have h1 : 2 ^ (L ^ 2) * inputBound R b ≤ 2 ^ (L₀ ^ 2) * inputBound R b := mul_le_mul_of_nonneg_right hV hB
    rw [normConst]
    nlinarith [mul_nonneg hV0 hc]

/-- The numbers `l`, `D` and `q` for the length scale `t`. Here `V` bounds the number of sites, `w` the number
of entries at a site, `β` is a constant number of digits, and `e^{K₀}` bounds the letters and the
coefficients. -/
theorem exists_numbers (V w β : ℕ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (p t ϱ : ℕ) (η A P : ℝ), 1 ≤ t → 0 < η → p ≤ 2 * t ^ 2 → Real.log (1 / η) ≤ (t : ℝ) ^ 2 →
      A ≤ Real.exp K₀ → P ≤ Real.exp K₀ → t ≤ ϱ →
      ∃ l D q : ℕ, (A ≤ 2 ^ l ∧ P ≤ 2 ^ l ∧ 1 ≤ 2 ^ l ∧ 1 + 1 ≤ 2 ^ l ∧ V * (w * p) + 1 ≤ 2 ^ l ∧
        q + 7 + 4 * l + 3 ≤ ϱ * (D + 1)) ∧ 1 / 2 ^ q ≤ η ∧
          (localCost 1 1 (V * (1 + w * (2 * t + β))) (V * (w * p)) D l 2 q : ℝ) ≤
            Real.exp (C' * (t : ℝ) ^ (2 - 1) * (1 + Real.log t)) := by
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℕ, C₂ = V * (1 + w * (2 + β)) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℕ, C₃ = V * (w * 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 + K₀ + C₂ + C₃ := ⟨_, rfl⟩
  have h2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ := Nat.cast_nonneg _
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨C', hC', h⟩ := exists_localSizes (K := 2) (by norm_num) 0 2 hC1
  refine ⟨C', hC', fun p t ϱ η A P ht hη hp hlog hA hP hϱ => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht1
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hp1 : (t : ℝ) ^ (2 - 1) = t := pow_one _
  have hexp : Real.exp K₀ ≤ Real.exp (C * (t : ℝ) ^ (2 + 0)) := by
    refine Real.exp_le_exp.mpr ?_
    calc K₀ ≤ C := by rw [hC]; linarith
      _ ≤ C * (t : ℝ) ^ (2 + 0) := le_mul_of_one_le_right hC0 ht2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 * Real.log (1 / η)⌉₊ := ⟨_, rfl⟩
  have hq1 : (q : ℝ) ≤ C * (t : ℝ) ^ 2 := by
    have h4 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 2 + 1 := by
      rw [hq]
      refine (Nat.cast_le.mpr (Nat.ceil_le_ceil
        (by linarith : 2 * Real.log (1 / η) ≤ 2 * (t : ℝ) ^ 2))).trans ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h5 : 3 * (t : ℝ) ^ 2 ≤ C * (t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by linarith)
    linarith
  have ha1 : ((V * (1 + w * (2 * t + β)) : ℕ) : ℝ) ≤ C * (t : ℝ) ^ (2 - 1) := by
    have h4 : V * (1 + w * (2 * t + β)) ≤ C₂ * t := by
      have h5 : 2 * t + β ≤ (2 + β) * t := by nlinarith
      calc V * (1 + w * (2 * t + β)) ≤ V * (1 * t + w * ((2 + β) * t)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ h5))
        _ = _ := by rw [hC₂]; ring
    have h5 : ((V * (1 + w * (2 * t + β)) : ℕ) : ℝ) ≤ C₂ * t := by exact_mod_cast h4
    rw [hp1]
    exact h5.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) ht0)
  have hb1 : ((V * (w * p) : ℕ) : ℝ) ≤ C * (t : ℝ) ^ 2 := by
    have h4 : V * (w * p) ≤ C₃ * t ^ 2 := by
      calc V * (w * p) ≤ V * (w * (2 * t ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
        _ = _ := by rw [hC₃]; ring
    have h5 : ((V * (w * p) : ℕ) : ℝ) ≤ C₃ * (t : ℝ) ^ 2 := by exact_mod_cast h4
    exact h5.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by linarith))
  obtain ⟨l, D, h4, h5, h6, h7, h8, h9, h10⟩ := h (t := t) (m := 1) (N := 1) (ϱ := ϱ) (q := q) ht
    (hA.trans hexp) (hP.trans hexp) (by rw [Nat.cast_one]; exact Real.one_le_exp (by positivity))
    (by rw [Nat.cast_one, hp1]; nlinarith) ha1 hb1 hq1 (by rw [zero_add, pow_one]; exact hϱ)
  refine ⟨l, D, q, ⟨h4, h5, h6, h7, h8, h9⟩, ?_, h10⟩
  have h11 := exp_le_two_pow (l := q) (by rw [hq]; exact Nat.le_ceil (2 * Real.log (1 / η)))
  rw [Real.exp_log (by positivity)] at h11
  rwa [one_div_le (by positivity) hη]

/-- **The sizes of the circuits on small tori**, for the length scale `t`. The accuracy is `e^{-t^2}`. -/
theorem exists_sizes (L₀ R : ℕ) (b : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (L : ℕ) [NeZero L], L ≤ L₀ →
    ∀ (p t : ℕ) (η : ℝ), 1 ≤ t → 0 < η → p ≤ 2 * t ^ 2 → Real.log (1 / η) ≤ (t : ℝ) ^ 2 →
      ∃ a b' D l ϱ q : ℕ, LocalSizes (shape L R b p t).bits L (letterBound L R b p t) (coeffBound L R b) 1 1
        a b' D l ϱ (q + 7) ∧ 1 / 2 ^ q ≤ η ∧
          (localCost 1 1 a b' D l 2 q : ℝ) ≤ Real.exp (C' * (t : ℝ) ^ (2 - 1) * (1 + Real.log t)) := by
  obtain ⟨C', hC', h⟩ := exists_numbers (L₀ ^ 2) (2 ^ (3 * ballCard R + 1)) (ballCard R + 2 + ⌈b⌉₊ + 2)
    (normConst_nonneg (L₀ := L₀) (R := R) (b := b))
  refine ⟨C', hC', fun L _ hL p t η ht hη hp hlog => ?_⟩
  obtain ⟨hA, hP⟩ := bounds_le (R := R) (b := b) hL hp
  obtain ⟨l, D, q, ⟨h4, h5, h6, h7, h8, h9⟩, h10, h11⟩ := h p t (t + ballCard R + 3) η _ _ ht hη hp hlog hA hP
    (by omega)
  refine ⟨_, _, D, l, t + ballCard R + 3, q,
    ⟨fun Q _ => ?_, fun Q _ => ?_, h4, h5, h6, h7, h8, fun j => ?_, h9⟩, h10, h11⟩
  · have h12 := InputShape.card_bitsAt_le (𝒮 := shape L R b p t) (c := 1)
      (fun y => (card_le_univ _).trans (Fintype.card_fin 1).le) Q
    have e : (shape L R b p t).p₁ + ⌈b⌉₊ + 2 = 2 * t + (ballCard R + 2 + ⌈b⌉₊ + 2) := by
      change 2 * t + (ballCard R + 2) + ⌈b⌉₊ + 2 = _
      omega
    rw [e] at h12
    exact h12.trans (Nat.mul_le_mul_right _ (card_le_sq hL Q))
  · exact (InputShape.card_digitsAt_le Q).trans (Nat.mul_le_mul_right _ (card_le_sq hL Q))
  · have h12 := InputShape.two_pow_le_weight (𝒮 := shape L R b p t) j
    have e : (shape L R b p t).p₁ + 1 - (shape L R b p t).p₂ = t + ballCard R + 3 := by
      change 2 * t + (ballCard R + 2) + 1 - t = _
      omega
    rwa [e] at h12

end Sizes

end SmallRules

open SmallRules AssemblyNumbers

/-- **The rules for small tori**, for every constant `Λ ≥ 4`. The measurement has one label without effect.
All numbers are smaller than every power of `Q = 2^p 2 L² / η`, with constants that depend on `L₀`. -/
theorem exists_small_rules_of_le (R k : ℕ) (b : ℝ) (L₀ : ℕ) {Λ : ℝ} (hΛ : 4 ≤ Λ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], L ≤ L₀ → ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
      ∃ 𝓡 : Rules L R k b p Λ η,
        (𝓡.d : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
        (𝓡.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
        (𝓡.D + 1 : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
  obtain ⟨C₁, -, h₁⟩ := exists_sizes L₀ R b
  obtain ⟨C₂, hC₂, h₂⟩ := exists_power_le (K := 2) (by norm_num) C₁ (CE := 1) one_pos hξ
  refine ⟨1 + C₂ + k * L₀, fun L _ hL p η hη hη' => ?_⟩
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  obtain ⟨hQ8, -⟩ := inputNumber_bounds (p := p) hL1 hη hη'
  obtain ⟨hE0, -, hpE, hηE⟩ := log_inputNumber_bounds (p := p) hL1 hη hη'
  set Q := inputNumber L p η with hQ
  have hQ1 : 1 ≤ Q := by linarith
  -- the length scale
  set t := scaleNumber 2 (Real.log Q + 1) with ht
  have ht1 : 1 ≤ t := one_le_scaleNumber _ _
  have ht2 : Real.log Q + 1 ≤ (t : ℝ) ^ 2 := le_scaleNumber_pow two_ne_zero (by linarith)
  have ht3 : (t : ℝ) ^ 2 ≤ 2 ^ 2 * (1 * (Real.log Q + 1) + 1) := by
    rw [one_mul]; exact scaleNumber_pow_le two_ne_zero (by linarith)
  have hp : p ≤ 2 * t ^ 2 := by
    have h3 : (p : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by linarith
    exact_mod_cast h3
  obtain ⟨a, b', D, l, ϱ, q, h3, h4, h5⟩ := h₁ L hL p t η ht1 hη hp (by linarith)
  have hpow : 1 ≤ Q ^ ξ := Real.one_le_rpow hQ1 hξ.le
  have hkL : (0 : ℝ) ≤ k * L₀ := by positivity
  let 𝓡 : Rules L R k b p Λ η :=
    { toInputShape := shape L R b p t
      d_pos := one_pos
      measurement := measurement L R b p t
      good := fun x _ => goodMeasurement_trivial _ hΛ
      D := k * L
      ρ := L
      m := 1
      N := 1
      A := letterBound L R b p t
      P := coeffBound L R b
      rules := localRules L R k b p t hη.le
      tableBits := a
      lowDigits := b'
      order := D
      l := l
      ϱ := ϱ
      q := q
      sizes := h3
      accuracy := h4 }
  refine ⟨𝓡, ?_, ?_, ?_⟩
  · have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL1)
    change ((1 : ℕ) : ℝ) ≤ (1 + C₂ + k * L₀) * (L : ℝ) ^ 2 * Q ^ ξ
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hL2) hpow
  · change ((localCost 1 1 a b' D l 2 q : ℕ) : ℝ) ≤ (1 + C₂ + k * L₀) * Q ^ ξ
    exact (h5.trans (h₂ Q hQ1 t ht1 ht3)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · change ((k * L : ℕ) : ℝ) + 1 ≤ (1 + C₂ + k * L₀) * Q ^ ξ
    have h6 : ((k * L : ℕ) : ℝ) ≤ k * L₀ := by exact_mod_cast Nat.mul_le_mul_left k hL
    exact (by linarith : ((k * L : ℕ) : ℝ) + 1 ≤ 1 + C₂ + k * L₀).trans
      (le_mul_of_one_le_right (by linarith) hpow)

/-- **The part `L ≤ L₀` of `LocalAnalysis`.** -/
theorem exists_small_rules (R k : ℕ) (b : ℝ) (L₀ : ℕ) : ∃ Λ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ,
    ∀ (L : ℕ) [NeZero L], L ≤ L₀ → ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 → ∃ 𝓡 : Rules L R k b p Λ η,
      (𝓡.d : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.D + 1 : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ :=
  ⟨4, fun _ hξ => exists_small_rules_of_le R k b L₀ le_rfl hξ⟩

/-- Rules are rules for every larger constant `Λ`. The sizes do not change. -/
def Rules.mono {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ Λ' η : ℝ} (𝓡 : Rules L R k b p Λ η) (hΛ : Λ ≤ Λ') :
    Rules L R k b p Λ' η := { 𝓡 with good := fun x hx => (𝓡.good x hx).mono hΛ }

/-- **Large tori are enough for `LocalAnalysis`.** The size from which on the rules exist may depend on
`ξ`. -/
theorem localAnalysis_of_large {R k : ℕ} {b : ℝ} (h : ∃ Λ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ (L₀ : ℕ) (C : ℝ),
    ∀ (L : ℕ) [NeZero L], L₀ < L → ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 → ∃ 𝓡 : Rules L R k b p Λ η,
      (𝓡.d : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.D + 1 : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ) : LocalAnalysis R k b := by
  obtain ⟨Λ, h⟩ := h
  refine ⟨max 4 Λ, fun ξ hξ => ?_⟩
  obtain ⟨L₀, C₁, h₁⟩ := h ξ hξ
  obtain ⟨C₂, h₂⟩ := exists_small_rules_of_le R k b L₀ (le_max_left 4 Λ) hξ
  refine ⟨max C₁ C₂, fun L _ p η hη hη' => ?_⟩
  have hQ : 0 ≤ (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by positivity
  have hL2 : 0 ≤ (L : ℝ) ^ 2 := by positivity
  rcases le_or_gt L L₀ with hL | hL
  · obtain ⟨𝓡, h3, h4, h5⟩ := h₂ L hL p η hη hη'
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    exact ⟨𝓡, h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL2) hQ),
      h4.trans (mul_le_mul_of_nonneg_right hC hQ), h5.trans (mul_le_mul_of_nonneg_right hC hQ)⟩
  · obtain ⟨𝓡, h3, h4, h5⟩ := h₁ L hL p η hη hη'
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    exact ⟨𝓡.mono (le_max_right _ _),
      h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL2) hQ),
      h4.trans (mul_le_mul_of_nonneg_right hC hQ), h5.trans (mul_le_mul_of_nonneg_right hC hQ)⟩

end LocalExpectations
