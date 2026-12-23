import LocalExpectations.AssemblyNumbersSizedAux

/-!
# The numbers for one local computation, explicitly

All numbers of a local computation exist, and its number of gates is at most `e^(Θ^e) Q^ξ` with
`Q = 2^p 2 L² / η`, if all given numbers are at most `Θ` (`NumbersLE` in ExplicitStatements.lean). The
exponent `e` depends only on the range `R`, on the locality `k` of the observables, and on `ξ`. The given
numbers are at most powers of the pitch `m` of the measurement, and `log m ≤ C (1 + b)^4`. So this gives the
temperature dependence `exp (exp (C (1 + b)^4))` of Theorem 1.

The length scale is `t = scaleNumber 127 (Cₑ (log Q + 1))`, where `Cₑ` is the 127th power of the threshold
`limit`. So `t` is never smaller than the threshold, also on small tori, and `t^127` is at most a constant
times `log Q + 1`.

* `stage_numbers`, `count_numbers`, `fits`: the conditions of the analysis, `LocalNumbers.Fits`, for all `t`
  from the threshold on.
* `localSizes`, `program_fits`: the conditions of the programs, `ProgramNumbers.Fits`, and the number of
  gates.
* `cost_le`: `e^(C t^(K-1) (1 + log t)) ≤ e^B Q^ξ` with an explicit number `B`.
* `exists_programNumbers_sized`: the result.
-/

noncomputable section
open Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations
namespace AssemblyNumbersSized
open AssemblyNumbers

/-! ### The conditions, with explicit constants -/

/-- **The conditions on the stages**, for the constant `gateConst`. The omitted stages have lengths of at
least `t^K'`. -/
theorem stage_numbers (R : ℕ) (i : Given) {K K' t : ℕ} (hK' : 1 ≤ K') (ht : 1 ≤ t)
    (h₁ : (t : ℝ) ^ (K + 3) ≤ 2 ^ t)
    (h₂ : 2 ^ (3 * ballCard R + 3) * (normConst R i * (10000 ^ 2 * sideConst i) ^ 2) ≤ t)
    (h₃ : i.Cw * (1 + Real.log ((10 ^ 8 * t ^ K' : ℕ) : ℝ)) ^ 2 ≤ t) {L p : ℕ} (G : Scales L R)
    (hM : G.M = 10000) (hs : G.s = i.𝒩.s) (hp : (p : ℝ) ≤ 2 * (t : ℝ) ^ K) :
    ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ G.p ∧ j₁ ≤ t ∧ j₂ ≤ t ^ K' ∧ G.len j₂ ≤ (i.𝒩.s + 10 ^ 8) * t ^ K' ∧
      (j₂ < G.p → t ^ K' ≤ G.len j₂) ∧ 2 * i.Rr ≤ gateConst R i * t ∧ 22 * i.𝒩.ρ ≤ gateConst R i * t ∧
      famDiam 10000 * G.len (j₁ - 1) ≤ gateConst R i * t ∧ i.Q * G.len j₁ + patternSum i ≤ gateConst R i * t ∧
      InputShape.lowBound R p t * (famConst R 10000 i.𝒩.s i.b * (10000 ^ 2 * G.len j₁) ^ 2) ≤ 1 ∧
      Real.exp (famConst R 10000 i.𝒩.s i.b * (1 + i.b) * (10000 ^ 2 * G.len j₁) ^ 3) ≤
        Real.exp (gateConst R i * (t : ℝ) ^ 3) ∧
      (j₁ < j₂ → (t : ℝ) ≤ G.side j₁ ∧ G.side j₂ ≤ 10 ^ 8 * t ^ K' ∧
        i.Cw * (1 + Real.log ((10 ^ 8 * t ^ K' : ℕ) : ℝ)) ^ 2 ≤ G.side j₁ ∧
        1201 * G.side j₁ ≤ gateConst R i * t ∧
        Real.exp (i.Cw * (G.side j₁ : ℝ) ^ 2) ≤ Real.exp (gateConst R i * (t : ℝ) ^ 2)) := by
  have hb := i.b_nonneg
  -- the constants
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = sideConst i := ⟨_, rfl⟩
  obtain ⟨F, hF'⟩ : ∃ F, F = normConst R i := ⟨_, rfl⟩
  have hF : famConst R 10000 i.𝒩.s i.b ≤ F := hF' ▸ Nat.le_ceil _
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℕ, F₁ = ⌈(normConst R i : ℝ) * (1 + i.b) * (10000 ^ 2 * sideConst i) ^ 3⌉₊ :=
    ⟨_, rfl⟩
  have hF₂ : (F : ℝ) * (1 + i.b) * (10000 ^ 2 * Cs) ^ 3 ≤ F₁ := by rw [hF₁, hF', hCs]; exact Nat.le_ceil _
  obtain ⟨W, hW'⟩ : ∃ W : ℕ, W = ⌈|i.Cw| * (sideConst i : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hW : |i.Cw| * (Cs : ℝ) ^ 2 ≤ W := by rw [hW', hCs]; exact Nat.le_ceil _
  obtain ⟨Cd, hCd⟩ : ∃ Cd, Cd = gateConst R i := ⟨_, rfl⟩
  have hCd' : Cd = famDiam 10000 * (i.𝒩.s + 1) + 22 * i.𝒩.ρ + (i.Q * Cs + patternSum i) +
      (1201 * Cs + 2 * i.Rr) + F₁ + W + 1 := by rw [hCd, gateConst, hF₁, hW', hCs]
  have b1 : famDiam 10000 * (i.𝒩.s + 1) ≤ Cd := by omega
  have b2 : 22 * i.𝒩.ρ ≤ Cd := by omega
  have b3 : i.Q * Cs + patternSum i ≤ Cd := by omega
  have b4 : 1201 * Cs ≤ Cd := by omega
  have b5 : 2 * i.Rr ≤ Cd := by omega
  have b6 : F₁ ≤ Cd := by omega
  have b7 : W ≤ Cd := by omega
  rw [← hCd]
  rw [← hF', ← hCs] at h₂
  clear hCd' hCd hF' hF₁ hW'
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx0 : (0 : ℝ) < t := by linarith
  have hT1 : 1 ≤ t ^ K' := Nat.one_le_pow _ _ ht
  obtain ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hside, hlow, hlen₁, hsides, hlen₂⟩ :=
    exists_levels G hM (C := i.𝒩.s) hs.le ht hK'
  have hside : G.side j₁ ≤ Cs * t := by rw [hCs]; exact hside
  clear hCs
  -- the lengths of the two stages
  have hls : G.len j₁ ≤ G.side j₁ := G.len_le_side (hj.trans hjp)
  have hl₁ : G.len j₁ ≤ Cs * t := hls.trans hside
  have hlen0 : G.len 0 = i.𝒩.s := by rw [Scales.len, pow_zero, one_mul, hs]
  have hl₀ : G.len (j₁ - 1) ≤ (i.𝒩.s + 1) * t := by
    rcases Nat.eq_zero_or_pos j₁ with h | h
    · rw [h, hlen0]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht)
    · exact (hlow _ (by omega)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hside₂ : 1 ≤ j₂ → G.side j₂ ≤ 10 ^ 8 * t ^ K' := fun h => by
    have h8 := hsides (j₂ - 1) (by omega)
    rwa [Nat.sub_add_cancel h] at h8
  have hl₂ : G.len j₂ ≤ (i.𝒩.s + 10 ^ 8) * t ^ K' := by
    rcases Nat.eq_zero_or_pos j₂ with h | h
    · rw [h, hlen0]
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hT1)
    · exact ((G.len_le_side hjp).trans (hside₂ h)).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hl₁' : (10000 ^ 2 * (G.len j₁ : ℝ)) ≤ 10000 ^ 2 * Cs * t := by
    have h8 : (G.len j₁ : ℝ) ≤ Cs * t := by exact_mod_cast hl₁
    calc 10000 ^ 2 * (G.len j₁ : ℝ) ≤ 10000 ^ 2 * (Cs * t) := by gcongr
      _ = _ := by ring
  have hside' : (G.side j₁ : ℝ) ≤ Cs * t := by exact_mod_cast hside
  have hCdt : Cd ≤ Cd * t := Nat.le_mul_of_pos_right _ ht
  have hmul' : ∀ {a : ℕ} (i : ℕ), a ≤ Cd → (a : ℝ) * (t : ℝ) ^ i ≤ Cd * (t : ℝ) ^ i := fun {a} i h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  refine ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hl₂, hlen₂, b5.trans hCdt, b2.trans hCdt, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · refine (Nat.mul_le_mul_left _ hl₀).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right t b1
  · calc i.Q * G.len j₁ + patternSum i ≤ i.Q * (Cs * t) + patternSum i * t :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hl₁) (Nat.le_mul_of_pos_right _ ht)
      _ = (i.Q * Cs + patternSum i) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t b3
  · have hlow0 : 0 ≤ InputShape.lowBound R p t := by unfold InputShape.lowBound; positivity
    have h8 : (2 : ℝ) ^ (3 * ballCard R + 3) * (F * (10000 ^ 2 * Cs) ^ 2) ≤ t := by exact_mod_cast h₂
    refine (mul_le_mul_of_nonneg_left ?_ hlow0).trans (low_digits_small (by positivity) hp h₁ h8)
    calc famConst R 10000 i.𝒩.s i.b * (10000 ^ 2 * (G.len j₁ : ℝ)) ^ 2 ≤ F * (10000 ^ 2 * Cs * t) ^ 2 :=
          mul_le_mul hF (pow_le_pow_left₀ (by positivity) hl₁' 2) (by positivity) (Nat.cast_nonneg F)
      _ = F * (10000 ^ 2 * Cs) ^ 2 * (t : ℝ) ^ 2 := by ring
  · refine Real.exp_le_exp.mpr ?_
    have h8 : famConst R 10000 i.𝒩.s i.b * (1 + i.b) ≤ F * (1 + i.b) :=
      mul_le_mul_of_nonneg_right hF (by linarith)
    calc _ ≤ F * (1 + i.b) * (10000 ^ 2 * Cs * t) ^ 3 :=
          mul_le_mul h8 (pow_le_pow_left₀ (by positivity) hl₁' 3) (by positivity) (by positivity)
      _ = F * (1 + i.b) * (10000 ^ 2 * Cs) ^ 3 * (t : ℝ) ^ 3 := by ring
      _ ≤ F₁ * (t : ℝ) ^ 3 := by gcongr
      _ ≤ _ := hmul' 3 b6
  · have hts : (t : ℝ) ≤ G.side j₁ := by exact_mod_cast (hlen₁ h).trans hls
    refine ⟨hts, hside₂ (by omega), h₃.trans hts, ?_, Real.exp_le_exp.mpr ?_⟩
    · calc 1201 * G.side j₁ ≤ 1201 * (Cs * t) := Nat.mul_le_mul_left _ hside
        _ = 1201 * Cs * t := by ring
        _ ≤ _ := Nat.mul_le_mul_right t b4
    · calc i.Cw * (G.side j₁ : ℝ) ^ 2 ≤ |i.Cw| * (Cs * t) ^ 2 :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hside' 2)
              (by positivity) (abs_nonneg _)
        _ = |i.Cw| * (Cs : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
        _ ≤ W * (t : ℝ) ^ 2 := by gcongr
        _ ≤ _ := hmul' 2 b7

/-- **The conditions on the near list, on the words and on the errors.** The near list has the radius
`C₁ t^(K+1)` with `C₁ = wordConst`, the words have at most `C₁ t^(K-1)` letters, and `Gp` is the number of the
last stage. The error of the other gates is `η κ / 64`. -/
theorem count_numbers (k : ℕ) (i : Given) {K t : ℕ} (hK : 2 ≤ K) (ht : 3 ≤ t) (h₁ : nearConst i ≤ t)
    (h₂ : 2 * (10 ^ 8) ^ 130 ≤ t) (h₃ : 2 * (t : ℝ) ^ (3 * (K + 1) + 1) * Real.exp (-t) ≤ 1 / 8)
    (h₄ : k + 3 * (K + 1) + 26 + weightLog i ≤ t) (h₅ : countConst i + 7 + weightLog i ≤ t)
    (h₆ : 6 * ⌈1 / i.c⌉₊ ≤ t) {L p Gp j₂ ℓ₂ : ℕ} {η : ℝ} (hGp : Gp < L) (hj : j₂ ≤ Gp)
    (hj₂ : j₂ ≤ t ^ (K + 1)) (hℓ₂ : ℓ₂ ≤ (i.𝒩.s + 10 ^ 8) * t ^ (K + 1)) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hlogQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) :
    ∃ (n m : ℕ) (μ ε : ℝ),
      layerCount i.𝒩.c₁ i.𝒩.c₂ j₂ * (tableOverlap i.𝒩.ρ * (i.x₀ * (16 * (1 + (wordConst i * t ^ (K + 1) +
        (i.K * ℓ₂ + patternSum i))) ^ 2))) ≤ n ∧
      (0 < μ ∧ μ ≤ 1 ∧ μ * ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 130 ≤ 1 ∧
        μ ≤ ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 130 * μ) ∧
      (n * (Real.exp (-t) + Real.exp (-((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ))) ≤ 1 / 8 ∧
        n * (((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 130 * μ) ≤ 1 / 2) ∧
      (4 * (1 / μ) ^ (wordConst i * t ^ (K - 1)) * ((2 ^ (2 * (4 * (2 * t ^ 13 + 1) ^ 2) *
          (4 * t ^ 13 * (wordConst i * t ^ (K - 1)) / t ^ 40)) : ℕ) : ℝ) ≤ m ∧
        m = 4 * t ^ ((133 * (K + 1) + 2) * (wordConst i * t ^ (K - 1))) *
          2 ^ (2 * (4 * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * (wordConst i * t ^ (K - 1)) / t ^ 40))) ∧
      (16 * (n * Real.exp (-((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ)) +
          (1 / Real.exp t) ^ (wordConst i * t ^ (K - 1) + 1)) ≤ ε ∧
        0 ≤ ε ∧ 8 * (Real.exp t ^ (k + 1) * ε + η * i.κT / 64) ≤ η * i.κT) ∧
      (48 * (layerCount i.𝒩.c₁ i.𝒩.c₂ j₂ * layerSize Gp L : ℕ) * (2 + 3 * i.x₀) *
            Real.exp (-(((wordConst i * t ^ (K + 1) : ℕ) : ℝ) / decayLength i)) ≤ η * i.κT / 64 ∧
        (∀ ℓ : ℕ, t ^ (K + 1) ≤ ℓ →
          64 * (256 * Gp * layerSize Gp L : ℕ) * Real.exp (-(i.c * (ℓ * Real.log ℓ))) ≤ η * i.κT / 64) ∧
        0 ≤ η * i.κT / 64 ∧ η * i.κT / 64 ≤ 1) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = wordConst i := ⟨_, rfl⟩
  have hC₁2 : 2 ≤ C₁ := by rw [hC₁, wordConst]; omega
  have hd0 : 1 ≤ decayLength i := Nat.mul_pos i.Q_pos (Nat.pow_pos (by have := i.ρ_pos; omega))
  have hd0' : (0 : ℝ) < decayLength i := by exact_mod_cast hd0
  have hC₁ξ : 6 * (decayLength i : ℝ) ≤ C₁ := by
    have : 6 * decayLength i ≤ C₁ := by rw [hC₁, wordConst]; omega
    exact_mod_cast this
  have hκ := i.κT_pos
  have ht1 : 1 ≤ t := by omega
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hx0 : (0 : ℝ) < t := by linarith
  have hL : 1 ≤ L := by omega
  have hw0 : Real.log (1 / i.κT) + 7 ≤ (weightLog i : ℝ) + 7 :=
    add_le_add (Nat.le_ceil (Real.log (1 / i.κT))) le_rfl
  -- the near gates and the weights
  have hE' : ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) = 10 ^ 8 * (t : ℝ) ^ (K + 1) := by push_cast; ring
  have hEt : (t : ℝ) ≤ ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) := by
    rw [hE']
    have h8 : (t : ℝ) ≤ (t : ℝ) ^ (K + 1) := le_self_pow₀ hx1 (by omega)
    linarith [pow_nonneg hx0.le (K + 1)]
  have hEK : 10 * (t : ℝ) ^ K ≤ ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) := by
    rw [hE']
    have h8 : (t : ℝ) ^ K ≤ (t : ℝ) ^ (K + 1) := pow_le_pow_right₀ hx1 (Nat.le_succ K)
    linarith [pow_nonneg hx0.le (K + 1)]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hE] at hE' hEt hEK ⊢
  rw [← hC₁]
  obtain ⟨n, hn⟩ : ∃ n, n = layerCount i.𝒩.c₁ i.𝒩.c₂ j₂ * (tableOverlap i.𝒩.ρ * (i.x₀ * (16 *
    (1 + (C₁ * t ^ (K + 1) + (i.K * ℓ₂ + patternSum i))) ^ 2))) := ⟨_, rfl⟩
  have hn1 : n ≤ t ^ (3 * (K + 1) + 1) := by
    rw [hn]
    refine (near_count_le ht1 hj₂ hℓ₂).trans ?_
    rw [hC₁, ← nearConst, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h₁
  have hn2 : (n : ℝ) ≤ (t : ℝ) ^ (3 * (K + 1) + 1) := by exact_mod_cast hn1
  obtain ⟨m1, m2, m3, m4, m5⟩ := count_weights ht1 rfl h₂ rfl hn2 hE' rfl
  have hδ : Real.exp (-E) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hnP : (n : ℝ) * (Real.exp (-t) + Real.exp (-E)) ≤ 1 / 8 := by
    calc (n : ℝ) * (Real.exp (-t) + Real.exp (-E))
        ≤ (t : ℝ) ^ (3 * (K + 1) + 1) * (Real.exp (-t) + Real.exp (-t)) := by gcongr
      _ = 2 * (t : ℝ) ^ (3 * (K + 1) + 1) * Real.exp (-t) := by ring
      _ ≤ 1 / 8 := h₃
  -- the errors
  have hw := word_errors (k := k) (e₀ := 3 * (K + 1) + 1) (p := p) hK hκ i.κT_le hw0 ht1 (by
    have h8 : ((k + 3 * (K + 1) + 26 + weightLog i : ℕ) : ℝ) ≤ t := by exact_mod_cast h₄
    push_cast at h8 ⊢
    linarith) hEK hC₁2 hL hη hη' hlogQ hn2
  have hcnt : (countConst i : ℝ) + ((weightLog i : ℝ) + 7) ≤ t := by
    have h8 : ((countConst i + 7 + weightLog i : ℕ) : ℝ) ≤ t := by exact_mod_cast h₅
    push_cast at h8
    linarith
  obtain ⟨a1, a2⟩ := all_count_le (c₁ := i.𝒩.c₁) (c₂ := i.𝒩.c₂) (x₀ := i.x₀) hj hGp
  rw [← countConst] at a1 a2
  have g : ∀ {N y : ℝ}, N ≤ countConst i * (L : ℝ) ^ 4 → 6 * (t : ℝ) ^ K ≤ y →
      N * Real.exp (-y) ≤ η * i.κT / 1024 :=
    fun hN hy => gate_error (p := p) (Nat.cast_nonneg _) hK hκ hw0 ht1 hcnt hL hη hη' hlogQ hN hy
  have hc6 : 6 / i.c ≤ t := by
    have h8 : ((6 * ⌈1 / i.c⌉₊ : ℕ) : ℝ) ≤ t := by exact_mod_cast h₆
    push_cast at h8
    have h9 := Nat.le_ceil (1 / i.c)
    calc 6 / i.c = 6 * (1 / i.c) := by ring
      _ ≤ _ := by linarith
  have hηκ : 0 < η * i.κT := mul_pos hη hκ
  have hηκ1 : η * i.κT ≤ 1 := mul_le_one₀ (by linarith) hκ.le i.κT_le
  refine ⟨n, _, 1 / (t : ℝ) ^ (133 * (K + 1) + 2), _, hn.ge, ⟨m1, m2, m3, m4⟩, ⟨hnP, m5⟩,
    ⟨(word_count_eq rfl).le, rfl⟩, ⟨le_rfl, by positivity, by linarith⟩, ?_, fun ℓ hℓ => ?_, by positivity,
    by linarith⟩
  · refine (g a1 ?_).trans (by linarith)
    rw [le_div_iff₀ hd0']
    push_cast
    have h8 : (t : ℝ) ^ K ≤ (t : ℝ) ^ (K + 1) := pow_le_pow_right₀ hx1 (Nat.le_succ K)
    calc 6 * (t : ℝ) ^ K * decayLength i = 6 * decayLength i * (t : ℝ) ^ K := by ring
      _ ≤ C₁ * (t : ℝ) ^ (K + 1) := by gcongr
  · exact (g a2 (omitted_exponent i.c_pos ht hc6 hℓ)).trans (by linarith)

/-! ### All conditions together -/

/-- The conditions that the threshold contains. -/
theorem of_limit_le {R k T₀ t : ℕ} {i : Given} (h : limit R k T₀ i ≤ t) :
    T₀ ≤ t ∧ 2 * normalConst R i ^ 2 ≤ t ∧ 145 * normalConst R i + 4 ≤ t ∧
      3 * (decayLength i * (7 + 24 * (2 * normalConst R i + 1) ^ 2 + normalConst R i)) ≤ t ∧
      2 ^ (3 * ballCard R + 3) * (normConst R i * (10000 ^ 2 * sideConst i) ^ 2) ≤ t ∧ ⌈|i.Cw|⌉₊ ^ 2 ≤ t ∧
      gateConst R i ≤ t ∧ nearConst i ≤ t ∧ T₀ + countConst i + weightLog i ≤ t ∧ 6 * ⌈1 / i.c⌉₊ ≤ t ∧
      ⌈i.Λ₀⌉₊ * k ^ 2 ≤ t ∧ i.p₀ ≤ t := by
  unfold limit at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **All conditions on the numbers of a local computation can be satisfied**, for all length scales `t` from
the threshold on. -/
theorem fits (R k : ℕ) {K : ℕ} (hK : 2 ≤ K) : ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (i : Given) (t : ℕ), limit R k T₀ i ≤ t →
    ∀ {L p : ℕ} {η : ℝ} (G : Scales L R), G.M = 10000 → G.s = i.𝒩.s → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K → ∃ 𝔫 : LocalNumbers, 𝔫.x₀ = i.x₀ ∧
        𝔫.Fits i.𝒩 G i.b i.Q i.K i.c p (t + 2 * t ^ 12) 1 i.Cw (i.Q * (22 * i.𝒩.ρ) ^ 9 : ℕ) ∧
        2 * i.Rr ≤ 𝔫.ρ₀ ∧ 1 ≤ 𝔫.A₀ ∧ 0 ≤ 𝔫.ε ∧ 8 * (𝔫.Λ ^ (k + 1) * 𝔫.ε + 𝔫.ε') ≤ η * i.κT ∧
        𝔫.w = t ^ 40 ∧ 𝔫.A' = Real.exp ((t : ℝ) ^ 46) ∧ 𝔫.Λ = Real.exp t ∧ 𝔫.Nw = wordConst i * t ^ (K - 1) ∧
        𝔫.m ≤ 4 * t ^ ((133 * (K + 1) + 2) * (wordConst i * t ^ (K - 1))) *
          2 ^ (wordConst i * t ^ (K - 1)) := by
  obtain ⟨t₁, -, k₁⟩ := exists_log_pow_le (K + 1)
  obtain ⟨t₂, k₂⟩ := exists_mul_pow_mul_exp_le 2 (3 * (K + 1) + 1) (ε := 1 / 8) (by norm_num)
  obtain ⟨t₃, -, k₃⟩ := exists_pow_le_two_pow 1 (K + 3)
  obtain ⟨t₄, -, k₄⟩ := exists_pow_le_two_pow (2 ^ (3 * ballCard R + 2) * 2 * (10 ^ 8) ^ 10)
    (K + 10 * (K + 1))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 * (10 ^ 8) ^ 130 := ⟨_, rfl⟩
  refine ⟨t₁ + t₂ + t₃ + t₄ + B + 3600 + (k + 3 * (K + 1) + 26), by omega,
    fun i t ht {L p η} G hM hs hη hη' hlogQ => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, -⟩ := of_limit_le ht
  clear ht
  have ht1 : 3600 ≤ t := by omega
  have ht3 : 3 ≤ t := by omega
  have ht0 : 1 ≤ t := by omega
  replace k₁ := k₁ t (by omega)
  replace k₂ := k₂ t (by omega)
  replace k₃ := k₃ t (by omega)
  replace k₄ := k₄ t (by omega)
  have hBt : 2 * (10 ^ 8) ^ 130 ≤ t := hB ▸ (by omega : B ≤ t)
  have q₁ : k + 3 * (K + 1) + 26 + weightLog i ≤ t := by omega
  have q₂ : countConst i + 7 + weightLog i ≤ t := by omega
  clear g1 g9 hB
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hx0 : (0 : ℝ) < t := by linarith
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨-, -, hp, -⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hp' : (p : ℝ) ≤ 2 * (t : ℝ) ^ K := by linarith
  -- the condition for the constant of the long gates
  have hCw : i.Cw * (1 + Real.log ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ)) ^ 2 ≤ t := by
    refine mul_log_sq_le ?_ k₁
    have h1 : ((⌈|i.Cw|⌉₊ ^ 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast g6
    push_cast at h1
    exact (pow_le_pow_left₀ (abs_nonneg _) (Nat.le_ceil _) 2).trans h1
  obtain ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hl₂, hlen₂, s1, s2, s3, s4, s5, s6, s7⟩ :=
    stage_numbers R i (K' := K + 1) (by omega) ht0 (by simpa using k₃) g5 hCw G hM hs hp'
  obtain ⟨n, m, μ, ε, u1, ⟨u2, u3, u4, u5⟩, ⟨u6, u7⟩, ⟨u8, u9⟩, ⟨u10, u11, u12⟩, u13, u14, u15, u16⟩ :=
    count_numbers k i (p := p) hK ht3 g8 hBt k₂ q₁ q₂ g10 (p_lt_L G) hjp hj₂ hl₂ hη hη' hlogQ
  -- the short gates
  obtain ⟨Cd, hCd⟩ : ∃ Cd, Cd = gateConst R i := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = normalConst R i := ⟨_, rfl⟩
  have hC₂' : C₂ = Cd + (6678 + i.𝒩.c₁ + i.𝒩.c₂) + tableOverlap i.𝒩.ρ * (9 + 4 * Cd) ^ 2 := by
    rw [hC₂, hCd, normalConst]
  have hCd1' : 1 ≤ Cd := by rw [hCd, gateConst]; omega
  rw [← hCd] at g7 s1 s2 s3 s4 s6 s7
  rw [← hC₂] at g2 g3 g4
  have hd₁ : Cd * t ≤ C₂ * t := Nat.mul_le_mul_right _ (by omega)
  have hns : layerCount i.𝒩.c₁ i.𝒩.c₂ j₁ ≤ C₂ * t := by
    have h8 : i.𝒩.c₁ ≤ i.𝒩.c₁ * t := Nat.le_mul_of_pos_right _ ht0
    have h9 : i.𝒩.c₂ ≤ i.𝒩.c₂ * t := Nat.le_mul_of_pos_right _ ht0
    refine le_trans ?_ (Nat.mul_le_mul_right t (by omega : 6678 + i.𝒩.c₁ + i.𝒩.c₂ ≤ C₂))
    rw [layerCount, Nat.add_mul, Nat.add_mul]
    omega
  have hNc : crowdBound (tableOverlap i.𝒩.ρ) (t ^ 3) (Cd * t) ≤ C₂ * t ^ 6 :=
    (crowd_le ht0).trans (Nat.mul_le_mul_right _ (by omega))
  have hr : Cd * t ≤ C₂ * t ^ 2 := hd₁.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t))
  have hCd1 : (1 : ℝ) ≤ Cd := by exact_mod_cast hCd1'
  have hCC : (Cd : ℝ) ≤ C₂ := by exact_mod_cast (by omega : Cd ≤ C₂)
  have hA2 : 2 ≤ Real.exp (Cd * (t : ℝ) ^ 3) := by
    have h8 : (1 : ℝ) ≤ Cd * (t : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hx1)
    linarith [Real.add_one_le_exp (Cd * (t : ℝ) ^ 3)]
  have hA' : Real.exp (Cd * (t : ℝ) ^ 3) ≤ Real.exp (C₂ * (t : ℝ) ^ 3) := Real.exp_le_exp.mpr (by gcongr)
  have hA₀ : Real.exp (Cd * (t : ℝ) ^ 2) ≤ Real.exp ((t : ℝ) ^ 45) := by
    refine Real.exp_le_exp.mpr ?_
    calc (Cd : ℝ) * (t : ℝ) ^ 2 ≤ t * (t : ℝ) ^ 2 := by
          have : (Cd : ℝ) ≤ t := by exact_mod_cast g7
          gcongr
      _ = (t : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  have hΛ : Real.exp (t : ℝ) ≤ Real.exp (C₂ * t) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left hx0.le (hCd1.trans hCC))
  have hd0 : 1 ≤ decayLength i := Nat.mul_pos i.Q_pos (Nat.pow_pos (by have := i.ρ_pos; omega))
  have hξ1 : (1 : ℝ) ≤ decayLength i := by exact_mod_cast hd0
  have g4' : 3 * (decayLength i : ℝ) * (4 + 6 * (4 : ℕ) * (2 * (C₂ : ℝ) + 1) ^ 2 + C₂ + 3) ≤ t := by
    have h8 : ((3 * (decayLength i * (7 + 24 * (2 * C₂ + 1) ^ 2 + C₂)) : ℕ) : ℝ) ≤ t := by exact_mod_cast g4
    refine le_trans (le_of_eq ?_) h8
    push_cast
    ring
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ :=
    normal_numbers (N₀ := 4) (by omega) hξ1 ht1 g2 g3 (by omega) g4' hd₁ hr hns hNc hd₁ hA2 hA' hA₀
      (by positivity) (half_pow_le t) (Real.exp_pos _).le hΛ
  -- the long gates
  have hlowE : InputShape.lowBound R p (t + 2 * t ^ 12) * ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 10 ≤ 1 := by
    have h8 : (0 : ℝ) < 2 ^ (t + 2 * t ^ 12) := by positivity
    have h9 : (2 : ℝ) ^ t ≤ 2 ^ (t + 2 * t ^ 12) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    rw [InputShape.lowBound, div_mul_eq_mul_div, div_le_one h8]
    refine le_trans ?_ (k₄.trans h9)
    have h10 : ((t : ℝ) ^ (K + 1)) ^ 10 = (t : ℝ) ^ (10 * (K + 1)) := by rw [← pow_mul, mul_comm]
    have h12 : ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) = 10 ^ 8 * (t : ℝ) ^ (K + 1) := by push_cast; ring
    calc (2 : ℝ) ^ (3 * ballCard R + 2) * p * ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 10 ≤
          2 ^ (3 * ballCard R + 2) * (2 * (t : ℝ) ^ K) * ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 10 := by gcongr
      _ = 2 ^ (3 * ballCard R + 2) * 2 * (10 ^ 8) ^ 10 * (t : ℝ) ^ (K + 10 * (K + 1)) := by
          rw [h12, mul_pow, h10, pow_add]; ring
  have hP : corrBound 4 (Cd * t) (t ^ 3) (decayLength i) * Real.exp t ≤ Real.exp (-t) :=
    n9.trans (Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ hx1 (by norm_num))))
  have hm1 : m ≤ 4 * t ^ ((133 * (K + 1) + 2) * (wordConst i * t ^ (K - 1))) *
      2 ^ (wordConst i * t ^ (K - 1)) := by
    rw [u9]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (n12 _))
  clear k₁ k₂ k₃ k₄ u9 n12 hΛ hA₀ hA' hCC hr hNc hns hd₁ hC₂ hC₂' hlogQ hp hp' hη' g2 g3 g4 g4' g5 g6 g7 g8
    g10 hl₂ hj₁ hj₂ hCw q₁ q₂ hBt hCd
  exact ⟨
    { x₀ := i.x₀, j₁ := j₁, j₂ := j₂, p₃ := t, d := Cd * t, ℓ := t ^ 3, r := Cd * t,
      kc := layerCount i.𝒩.c₁ i.𝒩.c₂ j₁ * (crowdBound (tableOverlap i.𝒩.ρ) (t ^ 3) (Cd * t) + 1),
      ρ₀ := Cd * t, ρ' := t ^ 13, Rn := wordConst i * t ^ (K + 1), n := n, Nw := wordConst i * t ^ (K - 1),
      w := t ^ 40, m := m, E := 10 ^ 8 * t ^ (K + 1), A := Real.exp (Cd * (t : ℝ) ^ 3),
      A₀ := Real.exp (Cd * (t : ℝ) ^ 2), A' := Real.exp ((t : ℝ) ^ 46), Λ := Real.exp t, μ := μ,
      P := Real.exp (-t), M := ((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ) ^ 130 * μ,
      δ := Real.exp (-((10 ^ 8 * t ^ (K + 1) : ℕ) : ℝ)), ε := ε,
      ε' := η * i.κT / 64 }, rfl,
    { j_le := hj
      j_le_p := hjp
      p₃_le := Nat.le_add_right _ _
      low_short := s5
      d_stage := s3
      d_table := s2
      two_le_A := hA2
      A_ge := s6
      r_ge := s4
      one_le_ℓ := n1
      ℓ_ge := n2
      kc_ge := le_rfl
      low := n3
      A₀_nonneg := (Real.exp_pos _).le
      ρ'_ge := n4
      ρ'_ge' := n5
      A'_ge := n6
      A'_ge' := n7
      one_le_A' := n8
      one_lt_Λ := Real.one_lt_exp_iff.mpr hx0
      μ_pos := u2
      μ_le_one := u3
      δ_nonneg := (Real.exp_pos _).le
      P_ge := hP
      M_ge := u5
      long := fun h =>
        { side_le := (s7 h).2.1
          side_ge := (s7 h).2.2.1
          low := hlowE
          Λ_le := Real.exp_le_exp.mpr ((s7 h).1.trans_eq (one_mul _).symm)
          μ_le := u4
          ρ₀_ge := (s7 h).2.2.2.1
          A₀_ge := (s7 h).2.2.2.2
          P_ge := Real.exp_le_exp.mpr (neg_le_neg (s7 h).1)
          M_ge := le_rfl
          δ_ge := le_rfl }
      n_ge := u1
      n_P := u6
      n_M := u7
      one_le_w := n10
      ρ'_le_w := n11
      m_ge := u8
      ε_ge := u10
      ε'_ge := u13
      ε'_ge' := fun h => u14 _ (hlen₂ h)
      ε'_nonneg := u15
      ε'_le := u16 },
    s1, Real.one_le_exp (by positivity), u11, u12, rfl, rfl, rfl, rfl, hm1⟩

/-! ### The sizes of the circuits -/

/-- The constant for the sizes of the circuits. -/
def circuitConst (K e₁ e₂ C : ℕ) : ℕ :=
  12 + 3 * C + (C + 14 + 8 * (C + 1 + e₂)) * (C + 1 + e₂) +
    2 * ((C + 10 + 2 * (C + 1 + e₂)) * (C + 14 + 8 * (C + 1 + e₂) + 4) + (2 * K + e₁))

/-- **The sizes of the circuits for the input digits**, with an explicit constant. This is
`exists_localSizes`. -/
theorem localSizes {K : ℕ} (hK : 1 ≤ K) (e₁ e₂ : ℕ) {C : ℕ} (hC' : 1 ≤ C) {t m N a b ϱ q : ℕ} {A P : ℝ}
    (ht : 1 ≤ t) (hA : A ≤ Real.exp (C * (t : ℝ) ^ (K + e₁))) (hP : P ≤ Real.exp (C * (t : ℝ) ^ (K + e₁)))
    (hm : (m : ℝ) ≤ Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)))
    (hN : (N : ℝ) ≤ C * (t : ℝ) ^ (K - 1)) (ha : (a : ℝ) ≤ C * (t : ℝ) ^ (K - 1))
    (hb : (b : ℝ) ≤ C * (t : ℝ) ^ e₂) (hq : (q : ℝ) ≤ C * (t : ℝ) ^ K) (hϱ : t ^ (e₁ + 1) ≤ ϱ) :
    ∃ l D : ℕ, A ≤ 2 ^ l ∧ P ≤ 2 ^ l ∧ m ≤ 2 ^ l ∧ N + 1 ≤ 2 ^ l ∧ b + 1 ≤ 2 ^ l ∧
      q + 7 + 4 * l + 3 ≤ ϱ * (D + 1) ∧
      (localCost m N a b D l 2 q : ℝ) ≤
        Real.exp (circuitConst K e₁ e₂ C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast hC'
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C + 1 + e₂ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = C + 14 + 8 * C₁ := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = (C + 10 + 2 * C₁) * (C₂ + 4) := ⟨_, rfl⟩
  have hconst : (circuitConst K e₁ e₂ C : ℝ) = 12 + 3 * C + C₂ * C₁ + 2 * (C₃ + (2 * K + e₁ : ℕ)) := by
    rw [hC₃, hC₂, hC₁, circuitConst]; push_cast; ring
  rw [hconst]
  clear hconst
  have he₂ : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨l, D, hle, hl2, hD1, hD2⟩ :=
    exists_order hK e₁ (C := C) (C₁ := C₁) (by linarith) (by linarith) ht hq hϱ
  rw [← hC₂] at hD2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (t : ℝ) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact_mod_cast ht
  rw [← hT] at hA hP hm hN ha hb hq hle hl2 hD2 ⊢
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + Real.log T := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := hv ▸ one_le_one_add_log hT1
  have hvT : v ≤ T := hv ▸ one_add_log_le hT1
  obtain ⟨S, hS⟩ : ∃ S, S = T ^ (K - 1) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ one_le_pow₀ hT1
  have hTK : S * T = T ^ K := by rw [hS, ← pow_succ, Nat.sub_add_cancel hK]
  have hbig : T ^ K ≤ T ^ (K + e₁) := pow_le_pow_right₀ hT1 (Nat.le_add_right _ _)
  have hSK : S ≤ T ^ K := by rw [← hTK]; exact le_mul_of_one_le_right (by linarith) hT1
  have hTK1 : T ≤ T ^ K := by rw [← hTK]; exact le_mul_of_one_le_left (by linarith) hS1
  have hbig1 : 1 ≤ T ^ (K + e₁) := one_le_pow₀ hT1
  rw [← hS] at hm hN ha hD2 ⊢
  rw [← hv] at hm ⊢
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hCC₁ : C * T ^ (K + e₁) ≤ C₁ * T ^ (K + e₁) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the numbers `b + 1` and `N + 1`
  have hb1 : (b : ℝ) + 1 ≤ Real.exp (C₁ * v) := by
    have h1 : (b : ℝ) + 1 ≤ (C + 1) * T ^ e₂ := by linarith [one_le_pow₀ hT1 (n := e₂)]
    rw [hC₁, hv]
    exact h1.trans (mul_pow_le_exp (by linarith) hT1)
  have hN1 : (N : ℝ) + 1 ≤ Real.exp (C * S) := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hN)
  refine ⟨l, D, hA.trans (hle _ hCC₁), hP.trans (hle _ hCC₁), ?_, ?_, ?_, hD1, ?_⟩
  · have h1 : (m : ℝ) ≤ 2 ^ l := by
      refine hm.trans (hle _ (le_trans ?_ hCC₁))
      calc C * S * v ≤ C * S * T := by gcongr
        _ = C * T ^ K := by rw [← hTK]; ring
        _ ≤ _ := by gcongr
    exact_mod_cast h1
  · have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ l := by
      push_cast
      refine hN1.trans (hle _ (le_trans ?_ hCC₁))
      exact mul_le_mul_of_nonneg_left (hSK.trans hbig) hC0
    exact_mod_cast h1
  · have h1 : ((b + 1 : ℕ) : ℝ) ≤ 2 ^ l := by
      push_cast
      exact hb1.trans (hle _ (mul_le_mul_of_nonneg_left (hvT.trans (hTK1.trans hbig)) (by linarith)))
    exact_mod_cast h1
  -- the number of gates
  have hw : ((q + 2 * 2 + l + 5 : ℕ) : ℝ) * ((D + 4 : ℕ) : ℝ) ≤ Real.exp ((C₃ + (2 * K + e₁ : ℕ)) * v) := by
    have h1 : ((q + 2 * 2 + l + 5 : ℕ) : ℝ) ≤ (C + 10 + 2 * C₁) * T ^ (K + e₁) := by
      push_cast
      have : C * T ^ K ≤ C * T ^ (K + e₁) := mul_le_mul_of_nonneg_left hbig hC0
      linarith
    have h2 : ((D + 4 : ℕ) : ℝ) ≤ (C₂ + 4) * T ^ K := by
      push_cast
      have h4 : C₂ * S ≤ C₂ * T ^ K := mul_le_mul_of_nonneg_left hSK hC₂0
      linarith
    calc _ ≤ ((C + 10 + 2 * C₁) * T ^ (K + e₁)) * ((C₂ + 4) * T ^ K) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = C₃ * T ^ (2 * K + e₁) := by rw [hC₃]; ring
      _ ≤ _ := by rw [hv]; exact mul_pow_le_exp hC₃0 hT1
  refine (localCost_le_exp hm (by positivity) hN1 ha hb1 hw).trans (Real.exp_le_exp.mpr ?_)
  have hSv : 1 ≤ S * v := one_le_mul_of_one_le_of_one_le hS1 hv1
  have h1 : C * S ≤ C * (S * v) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hv1) hC0
  have h2 : (D : ℝ) * (C₁ * v) ≤ C₂ * S * (C₁ * v) := mul_le_mul_of_nonneg_right hD2 (by positivity)
  have h3 : (C₃ + (2 * K + e₁ : ℕ)) * v ≤ (C₃ + (2 * K + e₁ : ℕ)) * (S * v) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hS1) (by positivity)
  have e1 : (12 + 3 * C + C₂ * C₁ + 2 * (C₃ + (2 * K + e₁ : ℕ))) * S * v = 12 * (S * v) + 3 * (C * (S * v)) +
      C₂ * S * (C₁ * v) + 2 * ((C₃ + (2 * K + e₁ : ℕ)) * (S * v)) := by ring
  have e2 : C * S * v = C * (S * v) := by ring
  rw [e1, e2]
  linarith

/-! ### The numbers of the program -/

section Program
variable (R k K : ℕ)

/-- The largest number of entries of the interaction that belong to one site (`card_site_le`). -/
def bitConst (R : ℕ) : ℕ := 2 ^ (3 * ballCard R + 1)

/-- The constant for the sizes that enter the circuits. -/
def programConst (i : Given) : ℕ :=
  3 + wordConst i + (weightLog i + 3 + (k + 1)) +
    (4 + (133 * (K + 1) + 2) * wordConst i + wordConst i) +
    81 * (i.cf + bitConst R * (6 + ⌈i.b₀⌉₊)) + 162 * bitConst R

/-- The constant for the number of gates of one local computation. -/
def costConst (i : Given) : ℕ :=
  circuitConst K 45 (K + 80) (programConst R k K i) + (⌈2 * (k * i.Λ₀)⌉₊ + 1 + K)

theorem bdd_programConst : Bdd (programConst R k K) := by
  have h1 : Bdd fun i => ⌈i.b₀⌉₊ := by
    have h : PowerLE size fun i : Given => |i.b₀| := of_le fun i => i.le.b₀_le
    exact (Bdd.ceil h fun _ => abs_nonneg _).mono fun i => by exact_mod_cast Nat.ceil_mono (le_abs_self i.b₀)
  have hw := bdd_wordConst
  have h2 : Bdd fun i => 3 + wordConst i := (Bdd.const 3).add hw
  have h3 : Bdd fun i => weightLog i + 3 + (k + 1) :=
    (bdd_weightLog.add (Bdd.const 3)).add (Bdd.const (k + 1))
  have h4 : Bdd fun i => 4 + (133 * (K + 1) + 2) * wordConst i + wordConst i :=
    ((Bdd.const 4).add ((Bdd.const _).mul hw)).add hw
  have h5 : Bdd fun i => 81 * (i.cf + bitConst R * (6 + ⌈i.b₀⌉₊)) :=
    (Bdd.const 81).mul (bdd_cf.add ((Bdd.const _).mul ((Bdd.const 6).add h1)))
  exact (((h2.add h3).add h4).add h5).add (Bdd.const (162 * bitConst R))

theorem bdd_circuitConst (e₁ e₂ : ℕ) {f : Given → ℕ} (hf : Bdd f) :
    Bdd fun i => circuitConst K e₁ e₂ (f i) := by
  have h1 : Bdd fun i => f i + 1 + e₂ := (hf.add (Bdd.const 1)).add (Bdd.const e₂)
  have h2 : Bdd fun i => f i + 14 + 8 * (f i + 1 + e₂) := (hf.add (Bdd.const 14)).add ((Bdd.const 8).mul h1)
  have h3 : Bdd fun i => f i + 10 + 2 * (f i + 1 + e₂) := (hf.add (Bdd.const 10)).add ((Bdd.const 2).mul h1)
  exact (((Bdd.const 12).add ((Bdd.const 3).mul hf)).add (h2.mul h1)).add
    ((Bdd.const 2).mul ((h3.mul (h2.add (Bdd.const 4))).add (Bdd.const (2 * K + e₁))))

theorem bdd_costConst : Bdd (costConst R k K) := by
  have h1 : Bdd fun i => ⌈2 * (k * i.Λ₀)⌉₊ := by
    have h0 : ∀ i : Given, 0 ≤ (k : ℝ) * i.Λ₀ := fun i => mul_nonneg (Nat.cast_nonneg k) i.Λ₀_pos.le
    have h : PowerLE size fun i : Given => i.Λ₀ := of_le fun i => i.le.Λ₀_le
    exact Bdd.ceil ((h.const_mul two_le_size k fun i => i.Λ₀_pos.le).const_mul two_le_size 2 h0) fun i => by
      have := h0 i; positivity
  exact (bdd_circuitConst K 45 (K + 80) (bdd_programConst R k K)).add
    ((h1.add (Bdd.const 1)).add (Bdd.const K))

variable {K}

/-- **The numbers of the programs**, for all length scales `t` from the threshold on. -/
theorem program_fits (hK : 127 ≤ K) : ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (i : Given) (t : ℕ), limit R k T₀ i ≤ t →
    ∀ {L p : ℕ} {η : ℝ} (G : Scales L R), G.M = 10000 → G.s = i.𝒩.s → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K →
      ∃ (𝔫 : LocalNumbers) (𝔭 : ProgramNumbers), 𝔫.x₀ = i.x₀ ∧
        𝔫.Fits i.𝒩 G i.b i.Q i.K i.c p 𝔭.p₂ 1 i.Cw (i.Q * (22 * i.𝒩.ρ) ^ 9 : ℕ) ∧
        𝔭.Fits 𝔫 R k i.Rr i.p₀ i.cf i.b₀ i.κT i.Λ₀ p η ∧
        (localCost 𝔫.m 𝔫.Nw 𝔭.tableBits 𝔭.lowDigits 𝔭.order 𝔭.l 2 𝔭.q : ℝ) ≤
          Real.exp (costConst R k K i * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) ∧
        (𝔭.D + 1 : ℝ) ≤ Real.exp (costConst R k K i * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  obtain ⟨T₀, hT₀, h₁⟩ := fits R k (K := K) (by omega)
  refine ⟨T₀, hT₀, fun i t ht {L p η} G hM hs hη hη' hlogQ => ?_⟩
  obtain ⟨g1, -, -, -, -, -, -, -, -, -, g2, hp₀⟩ := of_limit_le ht
  obtain ⟨𝔫, hx, hfit, k1, k2, k3, k4, hw, hA', hΛ, hNw, hm⟩ := h₁ i t ht G hM hs hη hη' hlogQ
  clear ht h₁
  have ht1 : 1 ≤ t := by omega
  have hκ := i.κT_pos
  have hk : i.Λ₀ * (k : ℝ) ^ 2 ≤ t := by
    have h8 : ((⌈i.Λ₀⌉₊ * k ^ 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast g2
    push_cast at h8
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil i.Λ₀) (sq_nonneg _)).trans h8
  -- the constants
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = bitConst R := ⟨_, rfl⟩
  have hB' : B = 2 ^ (3 * ballCard R + 1) := by rw [hB, bitConst]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = wordConst i := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = 133 * (K + 1) + 2 := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y : ℕ, y = weightLog i + 3 + (k + 1) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : ℕ, y = 4 + f * C₁ + C₁ := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y : ℕ, y = 81 * (i.cf + B * (6 + ⌈i.b₀⌉₊)) := ⟨_, rfl⟩
  obtain ⟨y₄, hy₄⟩ : ∃ y : ℕ, y = 162 * B := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℕ, C₂ = programConst R k K i := ⟨_, rfl⟩
  have hC₂' : C₂ = 3 + C₁ + y₁ + y₂ + y₃ + y₄ := by
    rw [hC₂, programConst, hy₁, hy₂, hy₃, hy₄, hf, hC₁, hB]
  obtain ⟨Dq, hDq⟩ : ∃ Dq : ℕ, Dq = ⌈2 * (k * i.Λ₀)⌉₊ := ⟨_, rfl⟩
  have hcost : (costConst R k K i : ℝ) = circuitConst K 45 (K + 80) C₂ + (Dq + 1 + K) := by
    rw [costConst, ← hC₂, ← hDq]; push_cast; ring
  rw [hcost]
  rw [← hC₁] at hNw hm
  rw [← hf] at hm
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨hlog0, -, hp, hη1⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hp' : (p : ℝ) ≤ 2 * (t : ℝ) ^ K := by linarith
  have hfar := query_error (k := k) i.Λ₀_pos (by omega : 1 ≤ K) ht1 hk hL hη hη' hlogQ
  rw [← hDq] at hfar
  -- the bounds in the form of `localSizes`
  have hexp : ∀ {x y : ℝ}, x ≤ y → Real.exp x ≤ Real.exp y := fun h => Real.exp_le_exp.mpr h
  have hlt : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg hx1]
  have hle : ∀ {a : ℕ} (j : ℕ), a ≤ C₂ → (a : ℝ) * (t : ℝ) ^ j ≤ C₂ * (t : ℝ) ^ j := fun {a} j h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have e₁ : 𝔫.A' ^ 𝔫.Nw ≤ Real.exp (C₂ * (t : ℝ) ^ (K + 45)) := by
    rw [hA', hNw, ← Real.exp_nat_mul]
    refine hexp ?_
    have e : ((C₁ * t ^ (K - 1) : ℕ) : ℝ) * (t : ℝ) ^ 46 = C₁ * (t : ℝ) ^ (K + 45) := by
      push_cast
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    rw [e]
    exact hle _ (by omega)
  have e₂ : 8 * 𝔫.Λ ^ (k + 1) / i.κT ≤ Real.exp (C₂ * (t : ℝ) ^ (K + 45)) := by
    have h8 : 8 / i.κT ≤ Real.exp (weightLog i + 3) := by
      have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := by gcongr
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h9 : 1 / i.κT ≤ Real.exp (weightLog i) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        exact Nat.le_ceil _
      calc 8 / i.κT = 1 / i.κT * 8 := by ring
        _ ≤ Real.exp (weightLog i) * Real.exp 3 := by gcongr
        _ = _ := (Real.exp_add _ _).symm
    have h9 : (1 : ℝ) ≤ (t : ℝ) ^ (K + 45) := one_le_pow₀ hx1
    have h10 : (t : ℝ) ≤ (t : ℝ) ^ (K + 45) := le_self_pow₀ hx1 (by omega)
    have h11 : (0 : ℝ) ≤ weightLog i + 3 := by positivity
    rw [hΛ, ← Real.exp_nat_mul]
    calc 8 * Real.exp ((k + 1 : ℕ) * t) / i.κT = 8 / i.κT * Real.exp ((k + 1 : ℕ) * t) := by ring
      _ ≤ Real.exp (weightLog i + 3) * Real.exp ((k + 1 : ℕ) * t) := by gcongr
      _ = Real.exp (weightLog i + 3 + (k + 1 : ℕ) * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (y₁ * (t : ℝ) ^ (K + 45)) := by
          refine hexp ?_
          rw [hy₁]
          push_cast
          rw [add_mul _ ((k : ℝ) + 1)]
          exact add_le_add (le_mul_of_one_le_right h11 h9) (mul_le_mul_of_nonneg_left h10 (by positivity))
      _ ≤ _ := hexp (hle _ (by omega))
  have e₃ : (𝔫.m : ℝ) ≤ Real.exp (C₂ * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
    have h8 : (𝔫.m : ℝ) ≤ ((4 * t ^ (f * (C₁ * t ^ (K - 1))) * 2 ^ (C₁ * t ^ (K - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hm
    refine (h8.trans (word_count_le ht1)).trans (hexp ?_)
    have h9 : (4 + f * C₁ + C₁ : ℝ) = (y₂ : ℝ) := by rw [hy₂]; push_cast; ring
    rw [h9]
    exact mul_le_mul_of_nonneg_right (hle _ (by omega)) hlt
  have e₄ : (𝔫.Nw : ℝ) ≤ C₂ * (t : ℝ) ^ (K - 1) := by
    rw [hNw]
    push_cast
    exact hle _ (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = (8 * t ^ 40 + 1) ^ 2 * (i.cf + B * (t + 2 * t ^ 12 + t ^ 46 + ⌈i.b₀⌉₊ + 2)) :=
    ⟨_, rfl⟩
  have e₅ : (a : ℝ) ≤ C₂ * (t : ℝ) ^ (K - 1) := by
    have h8 : a ≤ y₃ * t ^ (K - 1) := by rw [ha, hy₃]; exact table_bits_le ht1 hK
    have h9 : (a : ℝ) ≤ y₃ * (t : ℝ) ^ (K - 1) := by exact_mod_cast h8
    exact h9.trans (hle _ (by omega))
  obtain ⟨d, hd⟩ : ∃ d, d = (8 * t ^ 40 + 1) ^ 2 * (B * p) := ⟨_, rfl⟩
  have e₆ : (d : ℝ) ≤ C₂ * (t : ℝ) ^ (K + 80) := by
    have h8 : (d : ℝ) ≤ y₄ * (t : ℝ) ^ (K + 80) := by
      rw [hd, hy₄]
      refine (low_count_le ht1 hp').trans_eq ?_
      push_cast; ring
    exact h8.trans (hle _ (by omega))
  -- the number of digits after the point
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 * Real.log (1 / η)⌉₊ := ⟨_, rfl⟩
  have hηl : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hq1 : 1 / 2 ^ q ≤ η := by
    have h8 : Real.exp (Real.log (1 / η)) ≤ 2 ^ q := exp_le_two_pow (by rw [hq]; exact Nat.le_ceil _)
    rw [Real.exp_log (by positivity)] at h8
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at h8
    linarith
  have e₇ : (q : ℝ) ≤ C₂ * (t : ℝ) ^ K := by
    have h8 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log (1 / η))).le
    have h9 : (1 : ℝ) ≤ (t : ℝ) ^ K := one_le_pow₀ hx1
    rw [← hq] at h8
    calc (q : ℝ) ≤ (3 : ℕ) * (t : ℝ) ^ K := by push_cast; linarith
      _ ≤ _ := hle _ (by omega)
  obtain ⟨l, D, l1, l2, l3, l4, l5, l6, l7⟩ := localSizes (K := K) (by omega) 45 (K + 80) (ϱ := t ^ 46)
    (by omega : 1 ≤ C₂) ht1 e₁ e₂ e₃ e₄ e₅ e₆ e₇ le_rfl
  have hone : (1 : ℝ) ≤ (t : ℝ) ^ (K - 1) := one_le_pow₀ hx1
  have hcc : (0 : ℝ) ≤ circuitConst K 45 (K + 80) C₂ := Nat.cast_nonneg _
  have hDK : (0 : ℝ) ≤ Dq + 1 + K := by positivity
  refine ⟨𝔫, ⟨t + 2 * t ^ 12 + t ^ 46, t + 2 * t ^ 12, q, l, D, Dq * t ^ K, a, d⟩, hx, hfit,
    { ρ₀_ge := k1
      A₀_ge := k2
      ε_nonneg := k3
      small := k4
      far := hfar
      p₀_le := by dsimp only; omega
      p₂_le := Nat.le_add_right _ _
      bits := by rw [hw, ← hB', ha]
      digits := by rw [hw, ← hB', hd]
      A_le := l1
      P_le := l2
      m_le := l3
      N_lt := l4
      digits_lt := l5
      order_ge := l6.trans (Nat.mul_le_mul_right _ (by dsimp only; omega))
      accuracy := hq1 }, l7.trans (hexp ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hlt
  · have h8 : (1 : ℝ) ≤ (t : ℝ) ^ K := one_le_pow₀ hx1
    have h9 : ((Dq * t ^ K : ℕ) : ℝ) + 1 ≤ (Dq + 1) * (t : ℝ) ^ K := by push_cast; linarith
    refine (h9.trans (mul_pow_le_exp (by positivity) hx1)).trans (hexp ?_)
    refine mul_le_mul_of_nonneg_right ?_ hlt
    calc (Dq : ℝ) + 1 + K ≤ (Dq + 1 + K) * (t : ℝ) ^ (K - 1) := le_mul_of_one_le_right hDK hone
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Program

/-! ### The cost is smaller than every power -/

/-- **The number of gates is at most `e^B Q^ξ`**, with an explicit number `B`. This is `exists_cost_le`. -/
theorem cost_le {K : ℕ} (hK : 1 ≤ K) {C CE ξ Q T : ℝ} (hC : 0 ≤ C) (hCE : 1 ≤ CE) (hξ : 0 < ξ) (hQ : 1 ≤ Q)
    (hT : 1 ≤ T) (h : T ^ K ≤ 2 ^ K * (CE * (Real.log Q + 1) + 1)) :
    Real.exp (C * T ^ (K - 1) * (1 + Real.log T)) ≤
      Real.exp (2 * ξ + 2 * C * (2 ^ (K + 1) / ξ * (C * CE)) ^ (2 * K)) * Q ^ ξ := by
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < T := by linarith
  have hCE0 : 0 < CE := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = √T := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_sqrt.mpr hT
  have huT : u ^ 2 = T := by rw [hu]; exact Real.sq_sqrt hT0.le
  have hlog : 1 + Real.log T ≤ 2 * u := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT0)
    rw [Real.log_sqrt hT0.le, ← hu] at h1
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = T ^ (K - 1) := ⟨_, rfl⟩
  have hS0 : 0 < S := hS ▸ pow_pos hT0 _
  have hTK : S * u ^ 2 = T ^ K := by rw [huT, hS, ← pow_succ, Nat.sub_add_cancel hK]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ (K + 1) / ξ * (C * CE) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hS, ← hY, Real.rpow_def_of_pos hQ0, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : C * S * (1 + Real.log T) ≤ 2 * C * (S * u) := by
    calc C * S * (1 + Real.log T) ≤ C * S * (2 * u) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  refine h1.trans ?_
  have hl0 := Real.log_nonneg hQ
  rcases le_or_gt Y u with hle | hlt
  · -- the scale is large
    have h2 : 2 * C * (S * u) * (2 ^ K * CE) ≤ ξ * (S * u ^ 2) := by
      have h3 : 2 * C * (2 ^ K * CE) ≤ ξ * u := by
        rw [hY, div_mul_eq_mul_div, div_le_iff₀ hξ] at hle
        calc 2 * C * (2 ^ K * CE) = 2 ^ (K + 1) * (C * CE) := by ring
          _ ≤ u * ξ := hle
          _ = _ := by ring
      calc 2 * C * (S * u) * (2 ^ K * CE) = S * u * (2 * C * (2 ^ K * CE)) := by ring
        _ ≤ S * u * (ξ * u) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have h4 : 2 * C * (S * u) * (2 ^ K * CE) ≤ ξ * (Real.log Q + 2) * (2 ^ K * CE) := by
      refine h2.trans ?_
      rw [hTK]
      have h5 : CE * (Real.log Q + 1) + 1 ≤ (Real.log Q + 2) * CE := by linarith
      calc ξ * T ^ K ≤ ξ * (2 ^ K * ((Real.log Q + 2) * CE)) := by
            refine mul_le_mul_of_nonneg_left (h.trans ?_) hξ.le
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_right h4 (by positivity)
    have h7 : 0 ≤ 2 * C * Y ^ (2 * K) := by positivity
    linarith
  · -- the scale is at most a constant
    have h2 : S * u ≤ Y ^ (2 * K) := by
      have h3 : S * u ≤ S * u ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hS0.le
        nlinarith
      refine h3.trans ?_
      rw [hTK, ← huT, ← pow_mul]
      exact pow_le_pow_left₀ (by linarith) hlt.le _
    have h4 : 2 * C * (S * u) ≤ 2 * C * Y ^ (2 * K) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : 0 ≤ Real.log Q * ξ := mul_nonneg hl0 hξ.le
    linarith

end AssemblyNumbersSized

open AssemblyNumbersSized AssemblyNumbers

/-- **The numbers exist, with an explicit constant.** Let all given numbers be at most `Θ`, where the
constants `c` and `κT`, which may be small, enter with `1/c` and `log(1/κT)`. Then on every torus, for every
precision `p` and every accuracy `η`, there are numbers with all the properties that the analysis and the
programs need, and the number of gates for one local computation is at most `e^(Θ^e) Q^ξ` with
`Q = 2^p 2 L² / η`. The exponent `e` depends only on `R`, `k` and `ξ`. -/
theorem exists_programNumbers_sized (R k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ e : ℕ,
    ∀ {x₀ Rr p₀ cf : ℕ} {b : ℝ}, 0 ≤ b → ∀ {𝒩 : MeasurementNumbers}, 1 ≤ 𝒩.ρ → ∀ {Q : ℕ}, 1 ≤ Q →
    ∀ {K : ℕ} {c Cw κT Λ₀ b₀ Θ : ℝ}, 0 < c → 1 ≤ Cw → 0 < κT → κT ≤ 1 → 0 < Λ₀ →
    NumbersLE 𝒩 x₀ Rr p₀ cf Q K b b₀ c Cw κT Λ₀ Θ →
    ∀ {L : ℕ} (G : Scales L R), G.M = 10000 → G.s = 𝒩.s → ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
      ∃ (𝔫 : LocalNumbers) (𝔭 : ProgramNumbers), 𝔫.x₀ = x₀ ∧
        𝔫.Fits 𝒩 G b Q K c p 𝔭.p₂ 1 Cw (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) ∧ 𝔭.Fits 𝔫 R k Rr p₀ cf b₀ κT Λ₀ p η ∧
        (localCost 𝔫.m 𝔫.Nw 𝔭.tableBits 𝔭.lowDigits 𝔭.order 𝔭.l 2 𝔭.q : ℝ) ≤
          Real.exp (Θ ^ e) * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
        (𝔭.D + 1 : ℝ) ≤ Real.exp (Θ ^ e) * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
  obtain ⟨T₀, hT₀, h⟩ := program_fits R k (le_refl 127)
  -- the exponent
  have hC := bdd_costConst R k 127
  have hC0 : ∀ i : Given, (0 : ℝ) ≤ costConst R k 127 i := fun i => Nat.cast_nonneg _
  have hE : Bdd fun i => limit R k T₀ i ^ 127 := (bdd_limit R k T₀).pow 127
  have hE0 : ∀ i : Given, (0 : ℝ) ≤ (limit R k T₀ i ^ 127 : ℕ) := fun i => Nat.cast_nonneg _
  have hCE := hC.real.mul hE.real hC0 hE0
  have hCE0 : ∀ i : Given, (0 : ℝ) ≤ costConst R k 127 i * (limit R k T₀ i ^ 127 : ℕ) := fun i =>
    mul_nonneg (hC0 i) (hE0 i)
  have hY := hCE.const_mul two_le_size (2 ^ (127 + 1) / ξ) hCE0
  have hY0 : ∀ i : Given,
      (0 : ℝ) ≤ 2 ^ (127 + 1) / ξ * (costConst R k 127 i * (limit R k T₀ i ^ 127 : ℕ)) :=
    fun i => mul_nonneg (by positivity) (hCE0 i)
  have hB := (PowerLE.const two_le_size (2 * ξ)).add two_le_size ((hC.real.const_mul two_le_size 2 hC0).mul
    (hY.pow hY0 (2 * 127)) (fun i => mul_nonneg (by norm_num) (hC0 i)) fun i => pow_nonneg (hY0 i) _)
  obtain ⟨e, he⟩ := hB
  refine ⟨2 * e, ?_⟩
  intro x₀ Rr p₀ cf b hb 𝒩 hρ Q hQ K c Cw κT Λ₀ b₀ Θ hc hCw hκ hκ1 hΛ₀ hle L G hM hs p η hη hη'
  obtain ⟨i, hi⟩ : ∃ i : Given, i =
    ⟨𝒩, x₀, Rr, p₀, cf, Q, K, b, b₀, c, Cw, κT, Λ₀, Θ, hb, hρ, hQ, hc, hCw, hκ, hκ1, hΛ₀, hle⟩ := ⟨_, rfl⟩
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨h1, -, -, -⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have h2 := (inputNumber_bounds (p := p) hL hη hη').1
  -- the length scale
  obtain ⟨CE, hCE'⟩ : ∃ CE : ℕ, CE = limit R k T₀ i ^ 127 := ⟨_, rfl⟩
  have hlim : 1 ≤ limit R k T₀ i := hT₀.trans (of_limit_le le_rfl).1
  have hCE1 : (1 : ℝ) ≤ CE := by rw [hCE']; exact_mod_cast Nat.one_le_pow _ _ hlim
  obtain ⟨E, hE'⟩ : ∃ E : ℝ, E = CE * (Real.log (inputNumber L p η) + 1) := ⟨_, rfl⟩
  have hEge : Real.log (inputNumber L p η) + 1 ≤ E := by
    rw [hE']; exact le_mul_of_one_le_left (by linarith) hCE1
  have hEge' : (CE : ℝ) ≤ E := by rw [hE']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := le_scaleNumber_pow (K := 127) (by norm_num) (by linarith : 0 ≤ E)
  have h5 := scaleNumber_pow_le (K := 127) (by norm_num) (by linarith : 0 ≤ E)
  have h6 : limit R k T₀ i ≤ scaleNumber 127 E := le_scaleNumber (by norm_num) (by
    refine le_trans (le_of_eq ?_) hEge'
    rw [hCE']; push_cast; rfl)
  have h7 : (1 : ℝ) ≤ scaleNumber 127 E := by exact_mod_cast one_le_scaleNumber 127 E
  obtain ⟨t, ht⟩ : ∃ t, t = scaleNumber 127 E := ⟨_, rfl⟩
  rw [← ht] at h4 h5 h6 h7
  have h8 := cost_le (K := 127) (by norm_num) (hC0 i) hCE1 hξ (by linarith : 1 ≤ inputNumber L p η) h7
    (by rw [← hE']; exact h5)
  -- the constant
  have h9 : Real.exp (2 * ξ + 2 * (costConst R k 127 i : ℝ) *
      (2 ^ (127 + 1) / ξ * ((costConst R k 127 i : ℝ) * CE)) ^ (2 * 127)) ≤ Real.exp (Θ ^ (2 * e)) := by
    refine Real.exp_le_exp.mpr ?_
    have h10 := he i
    beta_reduce at h10
    rw [← hCE'] at h10
    refine h10.trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((size_le i).trans_eq ?_) e
    rw [hi]
  have h10 := h8.trans (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg (by linarith) ξ))
  obtain ⟨𝔫, 𝔭, a1, a2, a3, a4, a5⟩ := h i t h6 (p := p) G hM (by rw [hs, hi]) hη hη' (by linarith)
  have b4 := a4.trans h10
  have b5 := a5.trans h10
  rw [hi] at a1 a2 a3
  exact ⟨𝔫, 𝔭, a1, a2, a3, b4, b5⟩

end LocalExpectations
