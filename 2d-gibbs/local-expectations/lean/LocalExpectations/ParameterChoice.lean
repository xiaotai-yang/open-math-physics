import LocalExpectations.BranchLists
import LocalExpectations.Normalize

/-!
# The choice of the parameters, with a general power of the radius

`exists_parameters` in BranchLists.lean chooses the radius `ρ = m^{h₀}` of the measurement and the numbers
`ζ₁`, `ζ₂` such that all sizes are at most `1 / (Q ρ^9)`. This is enough for the decay of correlations. Lemma
9 needs more: the gates that cross the boundary of a ball cost `e^{κ ℓ}`, where `κ = edgeCost` contains the
factor `ρ²`, and `κ` times the decay length `Q ρ^9` must be small. So the sizes must be at most
`1 / (Q₂ ρ^11)`.

* `exists_parameters_pow`: the same choice for any power `g` instead of `9`.
* `exists_edgeCost_le`: the condition of Lemma 9 follows from sizes of at most `1 / (Q₂ ρ^11)`.
* `ParameterChoice.mul_le_one`: these sizes also satisfy the conditions with `Q ρ^9`.
-/

noncomputable section
open GibbsDepth

namespace LocalExpectations
open BranchLists

namespace ParameterChoice

/-- The power for the radius, if the number `U` grows with `g h`. -/
theorem exists_exponent_pow (Q g x e : ℕ) : ∃ h : ℕ, 5 ≤ h ∧ ∀ m : ℕ, 2 ≤ m →
    (2048 * (10 * (Q + g * h + 1)) ^ 2 * m ^ x) ^ (e + 1) ≤ m ^ h := by
  obtain ⟨h, h5, hh⟩ := exists_exponent Q (x + 2 * (g + 1)) e
  refine ⟨h, h5, fun m hm => (Nat.pow_le_pow_left ?_ _).trans (hh m hm)⟩
  have h₁ : g + 1 ≤ m ^ (g + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)
  have h₂ : Q + g * h + 1 ≤ m ^ (g + 1) * (Q + h + 1) := by
    calc Q + g * h + 1 ≤ (g + 1) * (Q + h + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h₁
  calc 2048 * (10 * (Q + g * h + 1)) ^ 2 * m ^ x
      ≤ 2048 * (10 * (m ^ (g + 1) * (Q + h + 1))) ^ 2 * m ^ x := by gcongr
    _ = 2048 * (10 * (Q + h + 1)) ^ 2 * m ^ (x + 2 * (g + 1)) := by ring

/-- Conditions with a larger number and a larger power are stronger. -/
theorem mul_le_one {Q Q₂ g g₂ ρ : ℕ} (hQ : Q ≤ Q₂) (hg : g ≤ g₂) (hρ : 1 ≤ ρ) {η : ℝ} (hη : 0 ≤ η)
    (h : (Q₂ * ρ ^ g₂ : ℕ) * η ≤ 1) : (Q * ρ ^ g : ℕ) * η ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hη) h
  exact_mod_cast Nat.mul_le_mul hQ (Nat.pow_le_pow_right hρ hg)

end ParameterChoice

open ParameterChoice

/-- **The parameters, for a general power of the radius.** This is `exists_parameters` with `Q ρ^g` instead of
`Q ρ^9`, where `ρ = m^{h₀}`. The power `h₀` depends on `g`. -/
theorem exists_parameters_pow (Q g h₁ h₂ e : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ h₀ a₀ : ℕ, ∀ a s m : ℕ, a₀ ≤ a → 2 ≤ m →
    (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) → (a : ℝ) ≤ Real.log s →
    10 * m ≤ m ^ h₀ ∧
    (Q * (m ^ h₀) ^ g : ℕ) * (6 * Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) ≤ 1 ∧
    (Q * (m ^ h₀) ^ g : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 ∧
    ∃ (ζ₁ ζ₂ : ℝ) (d₁ l₂ d₂ : ℕ), 0 < ζ₁ ∧ ζ₁ ≤ 1 / 4 ∧ 0 < ζ₂ ∧ ζ₂ ≤ 1 / 4 ∧
      (Q * (m ^ h₀) ^ g : ℕ) * (2 * ζ₁ * Real.exp ((m : ℝ) ^ h₁)) ≤ 1 ∧
      (Q * (m ^ h₀) ^ g : ℕ) * (2 * ζ₂ * Real.exp ((m : ℝ) ^ h₂)) ≤ 1 ∧
      24 * 2 * (1 + Real.log (1 / ζ₁)) ≤ d₁ ∧ d₁ ≤ l₂ ∧ 2 ≤ l₂ ∧ 28 * l₂ * (1 + Real.log (1 / ζ₂)) ≤ d₂ ∧
      1 / (m : ℝ) ^ a ≤ (1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2) ^ 4 ∧ (m + d₁ + l₂ + d₂ + 2) ^ e ≤ m ^ h₀ := by
  obtain ⟨h₀, hh₀, hpow⟩ := exists_exponent_pow Q g (h₁ + h₂ + 2) e
  obtain ⟨p, hp⟩ : ∃ p, p = g * h₀ := ⟨_, rfl⟩
  have hmp' : ∀ m : ℕ, (m ^ h₀) ^ g = m ^ p := fun m => by rw [hp, mul_comm g h₀, pow_mul]
  rw [← hp] at hpow
  refine ⟨h₀, p + 8 * h₀ + 6 * Q + 91 + ⌈1 / c⌉₊, fun a s m ha hm hs hs' => ?_⟩
  rw [hmp' m]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hma : Real.exp (-((a : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ a := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hm0, Real.rpow_natCast, one_div]
  have hma0 : (0 : ℝ) < (m : ℝ) ^ a := by positivity
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [Nat.cast_zero, Real.log_zero] at hs'
      have : a ≤ 0 := by exact_mod_cast hs'
      omega
    · exact h
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 10 * m ≤ m ^ 4 * m := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hm 4))
      _ = m ^ 5 := by ring
      _ ≤ m ^ h₀ := Nat.pow_le_pow_right (by omega) hh₀
  · have h₃ : 6 * Q * m ^ p ≤ m ^ a := pow_ge_of_le hm (by omega)
    have h₄ : Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / (m : ℝ) ^ a := by
      rw [← hma]; exact Real.exp_le_exp.mpr (by linarith)
    calc ((Q * m ^ p : ℕ) : ℝ) * (6 * Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)))
        ≤ ((Q * m ^ p : ℕ) : ℝ) * (6 * (1 / (m : ℝ) ^ a)) := by gcongr
      _ = ((6 * Q * m ^ p : ℕ) : ℝ) / (m : ℝ) ^ a := by push_cast; ring
      _ ≤ 1 := by
          rw [div_le_one hma0]
          exact_mod_cast h₃
  · have h₃ : Q * m ^ p ≤ m ^ a := pow_ge_of_le hm (by omega)
    have h₄ : (a : ℝ) * Real.log m ≤ c * (s * Real.log s) := by
      have h₅ : (s : ℝ) ^ (1 / 8 : ℝ) ≤ s := by
        calc (s : ℝ) ^ (1 / 8 : ℝ) ≤ (s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hsR (by norm_num)
          _ = s := Real.rpow_one _
      have h₆ : 1 ≤ c * a := by
        have h₇ : 1 / c ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / c⌉₊ ≤ a))
        calc 1 = c * (1 / c) := by field_simp
          _ ≤ c * a := by gcongr
      calc (a : ℝ) * Real.log m ≤ s := hs.trans h₅
        _ ≤ c * a * s := le_mul_of_one_le_left (by linarith) h₆
        _ = c * (s * a) := by ring
        _ ≤ c * (s * Real.log s) := by gcongr
    calc ((Q * m ^ p : ℕ) : ℝ) * Real.exp (-(c * (s * Real.log s)))
        ≤ ((Q * m ^ p : ℕ) : ℝ) * (1 / (m : ℝ) ^ a) := by
          rw [← hma]; gcongr
      _ = ((Q * m ^ p : ℕ) : ℝ) / (m : ℝ) ^ a := by ring
      _ ≤ 1 := by
          rw [div_le_one hma0]
          exact_mod_cast h₃
  · -- the numbers of Lemma 3
    set Z : ℝ := 4 * (Q + 1) * (m : ℝ) ^ p with hZ
    have hp1 : (1 : ℝ) ≤ (m : ℝ) ^ p := one_le_pow₀ hm1
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hZ4 : 4 ≤ Z := by rw [hZ]; nlinarith
    have hZ0 : 0 < Z := by linarith
    set U : ℕ := 10 * (Q + p + 1) with hU
    have hlogZ : Real.log Z ≤ 4 * (Q + 1) + p * m := by
      have e₁ : Real.log Z = Real.log (4 * (Q + 1)) + p * Real.log m := by
        rw [hZ, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have e₂ : Real.log (4 * ((Q : ℝ) + 1)) ≤ 4 * (Q + 1) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have e₃ : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
      rw [e₁]
      have : (p : ℝ) * Real.log m ≤ p * m := by gcongr
      linarith
    -- one number for each pass
    have key : ∀ h : ℕ, ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 4 ∧
        (Q * m ^ p : ℕ) * (2 * ζ * Real.exp ((m : ℝ) ^ h)) ≤ 1 ∧
        1 + Real.log (1 / ζ) ≤ (U * m ^ (h + 1) : ℕ) := by
      intro h
      refine ⟨Real.exp (-(m : ℝ) ^ h) / Z, by positivity, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ hZ0 (by norm_num), one_mul]
        have : Real.exp (-(m : ℝ) ^ h) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := pow_nonneg hm0.le h; linarith)
        linarith
      · have e₁ : ((Q * m ^ p : ℕ) : ℝ) * (2 * (Real.exp (-(m : ℝ) ^ h) / Z) * Real.exp ((m : ℝ) ^ h)) =
            2 * Q * (m : ℝ) ^ p / Z := by
          have : Real.exp (-(m : ℝ) ^ h) * Real.exp ((m : ℝ) ^ h) = 1 := by rw [← Real.exp_add]; simp
          calc _ = 2 * Q * (m : ℝ) ^ p / Z * (Real.exp (-(m : ℝ) ^ h) * Real.exp ((m : ℝ) ^ h)) := by
                push_cast; ring
            _ = _ := by rw [this, mul_one]
        rw [e₁, div_le_one hZ0, hZ]
        have : (0 : ℝ) ≤ (m : ℝ) ^ p := by positivity
        nlinarith
      · have e₁ : Real.log (1 / (Real.exp (-(m : ℝ) ^ h) / Z)) = (m : ℝ) ^ h + Real.log Z := by
          rw [one_div_div, Real.log_div hZ0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [e₁]
        have hp1 : (1 : ℝ) ≤ (m : ℝ) ^ (h + 1) := one_le_pow₀ hm1
        have hp2 : (m : ℝ) ^ h ≤ (m : ℝ) ^ (h + 1) := pow_le_pow_right₀ hm1 (Nat.le_succ _)
        have hp3 : (m : ℝ) ≤ (m : ℝ) ^ (h + 1) := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hm1 (by omega)
        have hh : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        have q₁ : 4 * ((Q : ℝ) + 1) ≤ 4 * (Q + 1) * (m : ℝ) ^ (h + 1) :=
          le_mul_of_one_le_right (by positivity) hp1
        have q₂ : (p : ℝ) * m ≤ p * (m : ℝ) ^ (h + 1) := by gcongr
        calc 1 + ((m : ℝ) ^ h + Real.log Z) ≤ (2 + 4 * (Q + 1) + p) * (m : ℝ) ^ (h + 1) := by linarith
          _ ≤ (10 * (Q + p + 1)) * (m : ℝ) ^ (h + 1) := by gcongr; linarith
          _ = _ := by rw [hU]; push_cast; ring
    obtain ⟨ζ₁, z₁, z₂, z₃, z₄⟩ := key h₁
    obtain ⟨ζ₂, y₁, y₂, y₃, y₄⟩ := key h₂
    have hU1 : 10 ≤ U := by omega
    have hmp : ∀ h : ℕ, 1 ≤ m ^ h := fun h => Nat.one_le_pow _ _ (by omega)
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = 48 * (U * m ^ (h₁ + 1)) := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = 28 * d₁ * (U * m ^ (h₂ + 1)) := ⟨_, rfl⟩
    have hd2 : 2 ≤ d₁ := by
      rw [hd₁]
      have := Nat.mul_le_mul hU1 (hmp (h₁ + 1))
      omega
    -- the sum of all numbers
    have hsum : m + d₁ + d₁ + d₂ + 2 ≤ 2048 * U ^ 2 * m ^ (h₁ + h₂ + 2) := by
      have w₁ : m ^ (h₁ + 1) ≤ m ^ (h₁ + h₂ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have w₂ : m ≤ m ^ (h₁ + h₂ + 2) := by
        calc m = m ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have w₃ : U ≤ U ^ 2 := by nlinarith
      have w₄ : 1 ≤ U ^ 2 := by nlinarith
      have w₅ : U * m ^ (h₁ + 1) ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := Nat.mul_le_mul w₃ w₁
      have w₆ : m ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := w₂.trans (Nat.le_mul_of_pos_left _ w₄)
      have w₇ : d₂ = 1344 * (U ^ 2 * m ^ (h₁ + h₂ + 2)) := by
        rw [hd₂, hd₁]; ring
      have w₈ : 2 ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := hm.trans w₆
      have w₉ : 2048 * U ^ 2 * m ^ (h₁ + h₂ + 2) = 2048 * (U ^ 2 * m ^ (h₁ + h₂ + 2)) := by ring
      rw [w₇, hd₁, w₉]
      omega
    have hpow' := hpow m hm
    have hle : (m + d₁ + d₁ + d₂ + 2) ^ (e + 1) ≤ m ^ h₀ := (Nat.pow_le_pow_left hsum _).trans hpow'
    have hone : 1 ≤ m + d₁ + d₁ + d₂ + 2 := by omega
    have hd₁le : d₁ ≤ m ^ h₀ := by
      refine le_trans ?_ hle
      calc d₁ ≤ m + d₁ + d₁ + d₂ + 2 := by omega
        _ = (m + d₁ + d₁ + d₂ + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hone (by omega)
    refine ⟨ζ₁, ζ₂, d₁, d₁, d₂, z₁, z₂, y₁, y₂, z₃, y₃, ?_, le_rfl, hd2, ?_, ?_, ?_⟩
    · rw [hd₁]; push_cast at z₄ ⊢; linarith
    · rw [hd₂]
      push_cast at y₄ ⊢
      have : (0 : ℝ) ≤ 28 * d₁ := by positivity
      exact mul_le_mul_of_nonneg_left y₄ this
    · have hdpos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
      have w₁ : ((6 * 10 ^ 6 * d₁ ^ 2) ^ 4 : ℕ) ≤ m ^ a := by
        calc (6 * 10 ^ 6 * d₁ ^ 2) ^ 4 = (6 * 10 ^ 6) ^ 4 * d₁ ^ 8 := by ring
          _ ≤ 2 ^ 91 * (m ^ h₀) ^ 8 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hd₁le 8)
          _ ≤ m ^ 91 * (m ^ h₀) ^ 8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 91)
          _ = m ^ (91 + h₀ * 8) := by rw [← pow_mul, ← pow_add]
          _ ≤ m ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      have e₁ : (1 / (6 * 10 ^ 6) / (d₁ : ℝ) ^ 2) ^ 4 = 1 / ((6 * 10 ^ 6 * d₁ ^ 2) ^ 4 : ℕ) := by
        rw [div_div, div_pow, one_pow]
        push_cast
        ring
      rw [e₁]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast w₁
    · exact (Nat.pow_le_pow_right hone (Nat.le_succ e)).trans hle

/-- **The condition of Lemma 9.** If the sizes `η` of the first changes and of the shortest corrections are at
most `1 / (Q₂ ρ^11)`, then the cost of the boundary, `edgeCost`, is small against the decay length `Q ρ^9`.
The number `Q₂` does not depend on the scale `s` and on the radius `ρ`. -/
theorem exists_edgeCost_le (N₀ K M k Q : ℕ) (c : ℝ) : ∃ Q₂ : ℕ, Q ≤ Q₂ ∧ ∀ {s ρ : ℕ} {η : ℝ}, 1 ≤ ρ →
    (Q₂ * ρ ^ 11 : ℕ) * η ≤ 1 → (Q₂ * ρ ^ 11 : ℕ) * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 →
    100 * Normal.edgeCost N₀ K M k s ρ c η * (Q * ρ ^ 9 : ℕ) ≤ 1 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 12800 * N₀ * (1 + k + K * M) ^ 2 * Q := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₂ = T * (k + M) + Q + 1 := ⟨_, rfl⟩
  refine ⟨Q₂, by omega, fun {s ρ η} hρ h₁ h₂ => ?_⟩
  set q : ℝ := Real.exp (-(c / 2 * (s * Real.log s))) with hq
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  rcases le_total ((k : ℝ) * η + M * q) 0 with h | h
  · -- a negative size
    have h₃ : Normal.edgeCost N₀ K M k s ρ c η ≤ 0 := by
      rw [Normal.edgeCost]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have h₄ : 100 * Normal.edgeCost N₀ K M k s ρ c η * (Q * ρ ^ 9 : ℕ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  -- the radius comes out of the square
  have h₃ : (1 + (k : ℝ) * ρ + K * M) ^ 2 ≤ (1 + k + K * M) ^ 2 * ρ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h₄ : (0 : ℝ) ≤ K * M := by positivity
    nlinarith
  have hQ₂0 : (0 : ℝ) < Q₂ := by exact_mod_cast (by omega : 0 < Q₂)
  rw [Nat.cast_mul, Nat.cast_pow] at h₁ h₂
  have h₅ : (ρ : ℝ) ^ 11 * η ≤ 1 / Q₂ := by rw [le_div_iff₀ hQ₂0]; linarith
  have h₆ : (ρ : ℝ) ^ 11 * q ≤ 1 / Q₂ := by rw [le_div_iff₀ hQ₂0]; linarith
  calc 100 * Normal.edgeCost N₀ K M k s ρ c η * (Q * ρ ^ 9 : ℕ)
      = 12800 * N₀ * Q * ρ ^ 9 * (k * η + M * q) * (1 + k * ρ + K * M) ^ 2 := by
        rw [Normal.edgeCost]; push_cast; ring
    _ ≤ 12800 * N₀ * Q * ρ ^ 9 * (k * η + M * q) * ((1 + k + K * M) ^ 2 * ρ ^ 2) := by gcongr
    _ = T * (k * (ρ ^ 11 * η) + M * (ρ ^ 11 * q)) := by rw [hT]; push_cast; ring
    _ ≤ T * (k * (1 / Q₂) + M * (1 / Q₂)) := by gcongr
    _ = (T * (k + M) : ℕ) / Q₂ := by push_cast; ring
    _ ≤ 1 := by
        rw [div_le_one hQ₂0]
        exact_mod_cast (by omega : T * (k + M) ≤ Q₂)

end LocalExpectations
