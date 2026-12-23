import LocalExpectations.AssemblyNumbers
import LocalExpectations.ProgramNumbers

/-!
# The numbers of the final assembly exist

The theorems on the local computations and on the programs hold for all numbers that satisfy the conditions
`LocalNumbers.Fits` and `ProgramNumbers.Fits`. This file shows that such numbers exist on every large torus,
for every precision `p` of the input and every accuracy `η`, and that the cost of a local computation is
smaller than every power of `Q = 2^p 2 L² / η`. The main statement is `exists_programNumbers`.

**The choice of the numbers.** Let `K = 127`, and let `t` be the smallest number with `log Q + 1 ≤ t^K`. Every
number is a power of `t`, up to constants, or the exponential of such a power.
* The stages below `j₁` are short and have lengths below `t`. The stages between `j₁` and `j₂` are long and
  have sides of at most `E = 10^8 t^K`. The later stages have lengths of at least `t^K` and are omitted
  (`exists_levels`).
* The short gates have diameters `C t` and digit norms `e^(C t³)`. For their normal form see
  `exists_normal_numbers` in AssemblyNumbers.lean: balls of radius `t³`, letters of diameter `t^13`, a grid of
  pitch `t^40`.
* The weights are `Λ = e^t` for the letters and `μ = t^(-133 K - 2)` for the count of the words. The words
  have at most `C t^(K-1)` letters, and the near list has the radius `C t^K`. So all errors are at most a
  constant times `η` (`word_errors`, `gate_errors`).
* The low digits of the input have the offset `p₂ = t + 2 t^12`, and the digits up to `p₁ = p₂ + t^46` are
  read from tables.

**The proof.** `exists_stage_numbers`, `exists_count_numbers` and `exists_normal_numbers` check three groups
of conditions. `exists_fits` puts them together, `exists_program_fits` adds the numbers of the programs. The
logarithm of the cost is at most `C t^(K-1) (1 + log t)`, and this is smaller than `ξ log Q` for every
`ξ > 0`, up to a constant.
-/

noncomputable section
open Finset GibbsDepth Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations
namespace AssemblyNumbers

/-! ### Estimates for large `t` -/

/-- Exponentials beat powers. -/
theorem exists_mul_pow_mul_exp_le (C : ℝ) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → C * (t : ℝ) ^ e * Real.exp (-t) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero e).comp tendsto_natCast_atTop_atTop
  have h2 := (h1.const_mul C).eventually (gt_mem_nhds (by rw [mul_zero]; exact hε))
  obtain ⟨t₀, h3⟩ := eventually_atTop.mp h2
  refine ⟨t₀, fun t ht => ?_⟩
  have h4 := (h3 t ht).le
  simp only [Function.comp] at h4
  linarith

/-- Squares of logarithms are small. -/
theorem exists_log_sq_le (C : ℝ) (K : ℕ) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
    C * (1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 2 ≤ t := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = max C 0 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := hC₁ ▸ le_max_right _ _
  have hCC : C ≤ C₁ := hC₁ ▸ le_max_left _ _
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
    simpa using this
  have h2 := ((h1.comp tendsto_natCast_atTop_atTop).const_mul (C₁ * (2 * (25 + K)) ^ 2)).eventually
    (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  obtain ⟨t₀, h3⟩ := eventually_atTop.mp h2
  refine ⟨max 3 t₀, by omega, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := (le_max_left _ _).trans ht
  have hT3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hT0 : (0 : ℝ) < t := by linarith
  have h4 := (h3 t ((le_max_right _ _).trans ht)).le
  simp only [Function.comp] at h4
  -- the logarithm of `t` is at least one
  have hl1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) ≤ 24 + K * Real.log t := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h5 : Real.log (100000000 : ℝ) ≤ 24 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h6 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (100000000 : ℝ) ≤ 2.7 ^ 24 := by norm_num
        _ ≤ Real.exp 1 ^ 24 := by gcongr
        _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h0 : 0 ≤ 1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) := by
    have h6 : (1 : ℝ) ≤ ((10 ^ 8 * t ^ K : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))
    linarith [Real.log_nonneg h6]
  have h7 : 1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ) ≤ 2 * (25 + K) * Real.log t := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  calc C * (1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 2 ≤ C₁ * (2 * (25 + K) * Real.log t) ^ 2 := by gcongr
    _ = C₁ * (2 * (25 + K)) ^ 2 * (Real.log t ^ 2 / t) * t := by field_simp
    _ ≤ 1 * t := by gcongr
    _ = t := one_mul _

/-- A constant is smaller than the logarithm of `t`. -/
theorem exists_le_log (C : ℝ) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → C ≤ Real.log t := by
  refine ⟨max 1 ⌈Real.exp C⌉₊, le_max_left _ _, fun t ht => ?_⟩
  have h1 : 1 ≤ t := (le_max_left _ _).trans ht
  rw [Real.le_log_iff_exp_le (by exact_mod_cast h1)]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ht)

/-! ### The stages of the thermal list -/

section Levels
variable {L r₀ : ℕ} (G : Scales L r₀)

/-- The first stage of length at least `x`, or the last stage. -/
theorem exists_level (x : ℕ) : ∃ j, j ≤ G.p ∧ (∀ i < j, G.len i < x) ∧ (j < G.p → x ≤ G.len j) := by
  classical
  have h : ∃ j, G.p ≤ j ∨ x ≤ G.len j := ⟨G.p, .inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (.inl le_rfl), fun i hi => ?_, fun hj => ?_⟩
  · have h1 := Nat.find_min h hi
    exact not_le.mp (not_or.mp h1).2
  · rcases Nat.find_spec h with h1 | h1
    · omega
    · exact h1

theorem lt_len (i : ℕ) : i < G.len i := by
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ G.M ^ i := Nat.pow_le_pow_left (by have := G.hM; omega) i
  have h3 := G.s_pos
  calc i < G.M ^ i * 1 := by omega
    _ ≤ G.len i := Nat.mul_le_mul_left _ h3

/-- **The stages.** The stages `j < j₁` are short, the stages `j₁ ≤ j < j₂` are long, and the lengths of the
other stages are at least `t^K`. -/
theorem exists_levels (hM : G.M = 10000) {C t K : ℕ} (hs : G.s ≤ C) (ht : 1 ≤ t) (hK : 1 ≤ K) :
    ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ G.p ∧ j₁ ≤ t ∧ j₂ ≤ t ^ K ∧ G.side j₁ ≤ (10 ^ 4 * C + 10 ^ 8) * t ∧
      (∀ j < j₁, G.len j < t) ∧ (j₁ < j₂ → t ≤ G.len j₁) ∧ (∀ j < j₂, G.side (j + 1) ≤ 10 ^ 8 * t ^ K) ∧
      (j₂ < G.p → t ^ K ≤ G.len j₂) := by
  obtain ⟨j₁, h1, h2, h3⟩ := exists_level G t
  obtain ⟨j₂, k1, k2, k3⟩ := exists_level G (t ^ K)
  have htK : t ≤ t ^ K := Nat.le_self_pow (by omega) t
  have hle : ∀ {j x : ℕ}, (∀ i < j, G.len i < x) → j ≤ x := fun {j x} h => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Nat.zero_le _
    · have h4 := h (j - 1) (by omega)
      have h5 := lt_len G (j - 1)
      omega
  have hside : ∀ i, i + 1 ≤ G.p → G.side (i + 1) + 1 ≤ 10 ^ 8 * G.len i := fun i hi => by
    have h4 := G.side_succ_le hi
    rw [hM] at h4
    exact h4.trans (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨j₁, j₂, ?_, k1, hle h2, hle k2, ?_, h2, fun h => h3 (by omega), fun j hj => ?_, k3⟩
  · by_contra h
    have h := not_le.mp h
    have h4 := h2 j₂ h
    have h5 := k3 (by omega)
    omega
  · rcases Nat.eq_zero_or_pos j₁ with rfl | hj
    · have h4 := G.side_zero_succ_le
      rw [hM] at h4
      have h5 : 10000 * G.s ≤ 10000 * C := Nat.mul_le_mul_left _ hs
      nlinarith
    · obtain ⟨i, rfl⟩ : ∃ i, j₁ = i + 1 := ⟨j₁ - 1, by omega⟩
      have h4 := hside i h1
      have h5 := h2 i (by omega)
      nlinarith
  · have h4 := hside j (by omega)
    have h5 := k2 j hj
    nlinarith

theorem p_lt_L : G.p < L := (lt_len G G.p).trans_le G.le_L

end Levels

/-! ### The errors -/

theorem exp_neg_le_of_log {η T : ℝ} (hη : 0 < η) (h : Real.log (1 / η) ≤ T) : Real.exp (-T) ≤ η := by
  rw [one_div, Real.log_inv] at h
  rw [← Real.le_log_iff_exp_le hη]
  linarith

/-- The numbers that all error estimates share. Here `T = t^K` is at least `log Q`. -/
theorem error_basics {t K L p : ℕ} {η κ D₀ : ℝ} (ht : 1 ≤ t) (hK : 2 ≤ K) (hL : 1 ≤ L) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (hκ : 0 < κ) (hD₀ : D₀ = 1024 / κ) (hQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) :
    (t : ℝ) ^ 2 ≤ (t : ℝ) ^ K ∧ (t : ℝ) ≤ (t : ℝ) ^ K ∧ Real.exp (-((t : ℝ) ^ K + D₀)) ≤ η * κ / 1024 ∧
      (L : ℝ) ^ 4 ≤ Real.exp (4 * (t : ℝ) ^ K) := by
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  obtain ⟨-, hL', -, hη1⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hx2 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ K := pow_le_pow_right₀ hx1 hK
  refine ⟨hx2, (le_self_pow₀ hx1 (by norm_num)).trans hx2, ?_, ?_⟩
  · have h1 : Real.exp (-(t : ℝ) ^ K) ≤ η := exp_neg_le_of_log hη (hη1.trans hQ)
    have h2 : Real.exp (-D₀) ≤ κ / 1024 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ hD₀0 (by linarith [Real.add_one_le_exp D₀] : D₀ ≤ Real.exp D₀)).trans_eq ?_
      rw [hD₀, inv_div]
    calc Real.exp (-((t : ℝ) ^ K + D₀)) = Real.exp (-(t : ℝ) ^ K) * Real.exp (-D₀) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ η * (κ / 1024) := by gcongr
      _ = _ := by ring
  · have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 : (L : ℝ) ≤ Real.exp ((t : ℝ) ^ K) := (Real.log_le_iff_le_exp hL0).mp (hL'.trans hQ)
    calc (L : ℝ) ^ 4 ≤ Real.exp ((t : ℝ) ^ K) ^ 4 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-- **The errors of the words.** The number `n` of the near gates is at most a power of `t`, the word sums
have the errors `e^(-E)` with `E = 10^8 t^K`, and the words have at most `C₁ t^(K-1)` letters. -/
theorem word_errors (k e₀ : ℕ) {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ {L p C₁ : ℕ} {η : ℝ}, 2 ≤ C₁ → 1 ≤ L → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K → ∀ n : ℝ, n ≤ (t : ℝ) ^ e₀ →
        Real.exp t ^ (k + 1) * (16 * (n * Real.exp (-((10 ^ 8 * t ^ K : ℕ) : ℝ)) +
          (1 / Real.exp t) ^ (C₁ * t ^ (K - 1) + 1))) ≤ η * κ / 512 := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 1024 / κ := ⟨_, rfl⟩
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = k + 2 + e₀ + 16 + D₀ := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he0 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg e₀
  refine ⟨1 + ⌈B₀⌉₊, by omega, fun t ht {L p C₁ η} hC₁ hL hη hη' hQ n hn => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hxB : B₀ ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈B₀⌉₊ ≤ t))
  obtain ⟨hx2, hxT, htarget, -⟩ := error_basics ht1 hK hL hη hη' hκ hD₀ hQ
  have hTK : (t : ℝ) * (t : ℝ) ^ (K - 1) = (t : ℝ) ^ K := by rw [← pow_succ']; congr 1; omega
  have e2 : ((10 ^ 8 * t ^ K : ℕ) : ℝ) = 10 ^ 8 * (t : ℝ) ^ K := by push_cast; ring
  have e3 : (1 / Real.exp (t : ℝ)) ^ (C₁ * t ^ (K - 1) + 1) = Real.exp (-(C₁ * (t : ℝ) ^ K + t)) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [← hTK]; ring
  rw [e2, e3]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (t : ℝ) ^ K := ⟨_, rfl⟩
  rw [← hT] at hx2 hxT htarget ⊢
  have hBx : B₀ * t ≤ T := by
    calc B₀ * t ≤ t * t := mul_le_mul_of_nonneg_right hxB (by linarith)
      _ = (t : ℝ) ^ 2 := by ring
      _ ≤ T := hx2
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have e1 : Real.exp (t : ℝ) ^ (k + 1) = Real.exp ((k + 1) * t) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h1 : n ≤ Real.exp ((1 + e₀) * t) := by
    have h2 := mul_pow_le_exp (e := e₀) zero_le_one hx1
    rw [one_mul] at h2
    refine hn.trans (h2.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (one_add_log_le hx1) (by positivity)
  have hBt : (k + 2 + e₀) * (t : ℝ) + 16 + D₀ ≤ T := by
    refine le_trans ?_ hBx
    rw [hB₀]
    have h2 : (16 + D₀) * 1 ≤ (16 + D₀) * (t : ℝ) := mul_le_mul_of_nonneg_left hx1 (by linarith)
    linarith
  have p1 : Real.exp (t : ℝ) ^ (k + 1) * (16 * (n * Real.exp (-(10 ^ 8 * T)))) ≤ η * κ / 1024 := by
    refine le_trans ?_ htarget
    rw [e1]
    have h5 : n * Real.exp (-(10 ^ 8 * T)) ≤ Real.exp ((1 + e₀) * t) * Real.exp (-(10 ^ 8 * T)) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h6 : 16 * (n * Real.exp (-(10 ^ 8 * T))) ≤
        Real.exp 16 * (Real.exp ((1 + e₀) * t) * Real.exp (-(10 ^ 8 * T))) :=
      (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    calc _ ≤ Real.exp ((k + 1) * t) * (Real.exp 16 * (Real.exp ((1 + e₀) * t) * Real.exp (-(10 ^ 8 * T)))) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = Real.exp ((k + 1) * t + (16 + ((1 + e₀) * t + -(10 ^ 8 * T)))) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have p2 : Real.exp (t : ℝ) ^ (k + 1) * (16 * Real.exp (-(C₁ * T + t))) ≤ η * κ / 1024 := by
    refine le_trans ?_ htarget
    rw [e1]
    have h3 : 2 * T ≤ C₁ * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hC₁) (by linarith)
    have h4 : 0 ≤ e₀ * (t : ℝ) := by positivity
    calc _ ≤ Real.exp ((k + 1) * t) * (Real.exp 16 * Real.exp (-(C₁ * T + t))) := by gcongr
      _ = Real.exp ((k + 1) * t + (16 + -(C₁ * T + t))) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc _ = Real.exp (t : ℝ) ^ (k + 1) * (16 * (n * Real.exp (-(10 ^ 8 * T)))) +
        Real.exp (t : ℝ) ^ (k + 1) * (16 * Real.exp (-(C₁ * T + t))) := by ring
    _ ≤ η * κ / 1024 + η * κ / 1024 := add_le_add p1 p2
    _ = _ := by ring

/-- **The errors of the other gates.** There are at most `C L⁴` gates in all. The near list has the radius
`C₁ t^K` with `C₁ ≥ 6 ξ₀`, and the omitted stages have lengths of at least `t^K`. -/
theorem gate_errors {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 2 ≤ K) {c ξ₀ κ : ℝ} (hc : 0 < c) (hξ : 0 < ξ₀)
    (hκ : 0 < κ) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {L p C₁ : ℕ} {η : ℝ}, 6 * ξ₀ ≤ C₁ → 1 ≤ L → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K → ∀ N : ℝ, N ≤ C * (L : ℝ) ^ 4 →
        N * Real.exp (-(((C₁ * t ^ K : ℕ) : ℝ) / ξ₀)) ≤ η * κ / 1024 ∧
        ∀ ℓ : ℕ, t ^ K ≤ ℓ → N * Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ η * κ / 1024 := by
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 1024 / κ := ⟨_, rfl⟩
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  obtain ⟨t₁, ht₁, hlog⟩ := exists_le_log (6 / c)
  refine ⟨t₁ + ⌈C + D₀⌉₊, by omega, fun t ht {L p C₁ η} hC₁ hL hη hη' hQ N hN => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hxB : C + D₀ ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C + D₀⌉₊ ≤ t))
  obtain ⟨-, hxT, htarget, hL4⟩ := error_basics ht1 hK hL hη hη' hκ hD₀ hQ
  have key : ∀ y : ℝ, 6 * (t : ℝ) ^ K ≤ y → N * Real.exp (-y) ≤ η * κ / 1024 := fun y hy => by
    refine le_trans ?_ htarget
    have h4 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    calc N * Real.exp (-y) ≤ C * (L : ℝ) ^ 4 * Real.exp (-(6 * (t : ℝ) ^ K)) := by gcongr
      _ ≤ Real.exp C * Real.exp (4 * (t : ℝ) ^ K) * Real.exp (-(6 * (t : ℝ) ^ K)) := by gcongr
      _ = Real.exp (C + 4 * (t : ℝ) ^ K + -(6 * (t : ℝ) ^ K)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨key _ ?_, fun ℓ hℓ => key _ ?_⟩
  · rw [le_div_iff₀ hξ]
    push_cast
    have h5 : (0 : ℝ) ≤ (t : ℝ) ^ K := by positivity
    nlinarith
  · have hℓ1 : (t : ℝ) ≤ ℓ := by
      have : t ≤ t ^ K := Nat.le_self_pow (by omega) t
      exact_mod_cast this.trans hℓ
    have hℓT : (t : ℝ) ^ K ≤ ℓ := by exact_mod_cast hℓ
    have h1 : 6 / c ≤ Real.log ℓ := (hlog t (by omega)).trans (Real.log_le_log (by linarith) hℓ1)
    have h3 : 6 ≤ c * Real.log ℓ := by
      rw [div_le_iff₀ hc] at h1; linarith
    calc 6 * (t : ℝ) ^ K ≤ 6 * ℓ := by gcongr
      _ ≤ c * Real.log ℓ * ℓ := by gcongr
      _ = _ := by ring

/-- **The distance for the queries.** -/
theorem query_error {k : ℕ} {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) {t K L p : ℕ} {η : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t)
    (ht' : Λ₀ * (k : ℝ) ^ 2 ≤ t) (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hQ : Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K) :
    Λ₀ * (k : ℝ) ^ 2 * Real.exp (-(((⌈2 * (k * Λ₀)⌉₊ * t ^ K : ℕ) : ℝ) / (k * Λ₀))) ≤ η := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hη.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT : (t : ℝ) ≤ (t : ℝ) ^ K := le_self_pow₀ hx1 (by omega)
  obtain ⟨-, -, -, hη1⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have h1 : Real.exp (-(t : ℝ) ^ K) ≤ η := exp_neg_le_of_log hη (hη1.trans hQ)
  have h2 : 2 * (t : ℝ) ^ K ≤ ((⌈2 * (k * Λ₀)⌉₊ * t ^ K : ℕ) : ℝ) / (k * Λ₀) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have h3 := Nat.le_ceil (2 * (k * Λ₀))
    have h4 : (0 : ℝ) ≤ (t : ℝ) ^ K := by positivity
    nlinarith
  have h5 : Λ₀ * (k : ℝ) ^ 2 ≤ Real.exp ((t : ℝ) ^ K) := by linarith [Real.add_one_le_exp ((t : ℝ) ^ K)]
  calc _ ≤ Real.exp ((t : ℝ) ^ K) * Real.exp (-(2 * (t : ℝ) ^ K)) := by gcongr
    _ = Real.exp (-(t : ℝ) ^ K) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ η := h1

/-! ### Counts and weights -/

/-- The number of the near gates. -/
theorem near_count_le {c₁ c₂ ov x₀ C₁ K₁ s' u t K j₂ ℓ₂ : ℕ} (ht : 1 ≤ t) (hj : j₂ ≤ t ^ K)
    (hℓ : ℓ₂ ≤ s' * t ^ K) :
    layerCount c₁ c₂ j₂ * (ov * (x₀ * (16 * (1 + (C₁ * t ^ K + (K₁ * ℓ₂ + u))) ^ 2))) ≤
      (6678 + c₁ + c₂) * (ov * (x₀ * (16 * (1 + C₁ + K₁ * s' + u) ^ 2))) * t ^ (3 * K) := by
  obtain ⟨T, hT⟩ : ∃ T, T = t ^ K := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_pow _ _ ht
  have e : t ^ (3 * K) = T ^ 3 := by rw [hT, ← pow_mul, mul_comm]
  rw [← hT] at hj hℓ ⊢
  rw [e]
  have h1 : layerCount c₁ c₂ j₂ ≤ (6678 + c₁ + c₂) * T := by
    have h2 : c₁ ≤ c₁ * T := Nat.le_mul_of_pos_right _ hT1
    have h3 : c₂ ≤ c₂ * T := Nat.le_mul_of_pos_right _ hT1
    rw [layerCount, Nat.add_mul, Nat.add_mul]
    omega
  have h4 : 1 + (C₁ * T + (K₁ * ℓ₂ + u)) ≤ (1 + C₁ + K₁ * s' + u) * T := by
    have h5 : K₁ * ℓ₂ ≤ K₁ * s' * T := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hℓ
    have h6 : u ≤ u * T := Nat.le_mul_of_pos_right _ hT1
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  calc _ ≤ (6678 + c₁ + c₂) * T * (ov * (x₀ * (16 * ((1 + C₁ + K₁ * s' + u) * T) ^ 2))) := by gcongr
    _ = _ := by ring

/-- The weight `μ` of a letter in the count of the words. -/
theorem count_weights {t K B f : ℕ} {n E μ : ℝ} (ht : 1 ≤ t) (hB : B = (10 ^ 8) ^ 130) (hBt : 2 * B ≤ t)
    (hf : f = 133 * K + 2) (hn : n ≤ (t : ℝ) ^ (3 * K + 1)) (hE : E = 10 ^ 8 * (t : ℝ) ^ K)
    (hμ : μ = 1 / (t : ℝ) ^ f) :
    0 < μ ∧ μ ≤ 1 ∧ μ * E ^ 130 ≤ 1 ∧ μ ≤ E ^ 130 * μ ∧ n * (E ^ 130 * μ) ≤ 1 / 2 := by
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx0 : (0 : ℝ) < t := by linarith
  have hE130 : E ^ 130 = B * (t : ℝ) ^ (130 * K) := by
    have e : ((t : ℝ) ^ K) ^ 130 = (t : ℝ) ^ (130 * K) := by rw [← pow_mul, Nat.mul_comm]
    rw [hE, mul_pow, hB, e, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hB1 : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hBt' : 2 * (B : ℝ) ≤ t := by exact_mod_cast hBt
  have hE1 : 1 ≤ E ^ 130 := by
    rw [hE130]; exact one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hx1)
  have hf0 : (0 : ℝ) < (t : ℝ) ^ f := by positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have key : (t : ℝ) ^ (3 * K + 1) * (E ^ 130 * μ) ≤ 1 / 2 := by
    rw [hE130, hμ]
    have e : (t : ℝ) ^ f = (t : ℝ) ^ (3 * K + 1) * (t : ℝ) ^ (130 * K) * t := by
      rw [← pow_add, ← pow_succ, hf]; congr 1; ring
    have h1 : 0 < (t : ℝ) ^ (3 * K + 1) * (t : ℝ) ^ (130 * K) := by positivity
    rw [e]
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (t : ℝ) ^ (3 * K + 1) * (t : ℝ) ^ (130 * K) := ⟨_, rfl⟩
    rw [← hz] at h1 ⊢
    have e₁ : (t : ℝ) ^ (3 * K + 1) * ((B : ℝ) * (t : ℝ) ^ (130 * K) * (1 / (z * t))) = B / t := by
      have h2 : (t : ℝ) ^ (3 * K + 1) * ((B : ℝ) * (t : ℝ) ^ (130 * K) * (1 / (z * t))) =
          B * z * (1 / (z * t)) := by
        rw [hz]; ring
      rw [h2]
      field_simp
    rw [e₁, div_le_div_iff₀ hx0 (by norm_num)]
    linarith
  have hk1 : (1 : ℝ) ≤ (t : ℝ) ^ (3 * K + 1) := one_le_pow₀ hx1
  have hEμ : 0 ≤ E ^ 130 * μ := by positivity
  have hEμ1 : E ^ 130 * μ ≤ 1 / 2 := (le_mul_of_one_le_left hEμ hk1).trans key
  refine ⟨hμ0, ?_, by linarith [mul_comm μ (E ^ 130)], le_mul_of_one_le_left hμ0.le hE1,
    (mul_le_mul_of_nonneg_right hn hEμ).trans key⟩
  rw [hμ, div_le_one hf0]
  exact one_le_pow₀ hx1

/-- The number of the words, as a natural number. -/
theorem word_count_eq {t f Nw X : ℕ} {μ : ℝ} (hμ : μ = 1 / (t : ℝ) ^ f) :
    4 * (1 / μ) ^ Nw * ((2 ^ X : ℕ) : ℝ) = ((4 * t ^ (f * Nw) * 2 ^ X : ℕ) : ℝ) := by
  rw [hμ, one_div_one_div, ← pow_mul]
  push_cast
  rfl

/-- The number of all gates. -/
theorem all_count_le {c₁ c₂ x₀ j₂ p L : ℕ} (hj : j₂ ≤ p) (hp : p < L) :
    (48 * (layerCount c₁ c₂ j₂ * layerSize p L : ℕ) * (2 + 3 * x₀) : ℝ) ≤
        (150000 * (6678 + c₁ + c₂) * (2 + 3 * x₀) : ℕ) * (L : ℝ) ^ 4 ∧
      (64 * (256 * p * layerSize p L : ℕ) : ℝ) ≤
        (150000 * (6678 + c₁ + c₂) * (2 + 3 * x₀) : ℕ) * (L : ℝ) ^ 4 := by
  have hL : 1 ≤ L := by omega
  have h1 : layerSize p L ≤ 3 * L ^ 3 := by
    calc layerSize p L ≤ 3 * L * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
      _ = 3 * L ^ 3 := by ring
  have h2 : layerCount c₁ c₂ j₂ ≤ (6678 + c₁ + c₂) * L := by
    have h3 : c₁ ≤ c₁ * L := Nat.le_mul_of_pos_right _ hL
    have h4 : c₂ ≤ c₂ * L := Nat.le_mul_of_pos_right _ hL
    rw [layerCount, Nat.add_mul, Nat.add_mul]
    omega
  constructor
  · have h5 : 48 * (layerCount c₁ c₂ j₂ * layerSize p L) * (2 + 3 * x₀) ≤
        150000 * (6678 + c₁ + c₂) * (2 + 3 * x₀) * L ^ 4 := by
      calc _ ≤ 48 * ((6678 + c₁ + c₂) * L * (3 * L ^ 3)) * (2 + 3 * x₀) := by gcongr
        _ = 144 * ((6678 + c₁ + c₂) * (2 + 3 * x₀) * L ^ 4) := by ring
        _ ≤ 150000 * ((6678 + c₁ + c₂) * (2 + 3 * x₀) * L ^ 4) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact_mod_cast h5
  · have h5 : 64 * (256 * p * layerSize p L) ≤ 150000 * (6678 + c₁ + c₂) * (2 + 3 * x₀) * L ^ 4 := by
      calc _ ≤ 64 * (256 * L * (3 * L ^ 3)) := by gcongr
        _ = 49152 * (1 * 1 * L ^ 4) := by ring
        _ ≤ 150000 * ((6678 + c₁ + c₂) * (2 + 3 * x₀) * L ^ 4) := by
            refine Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)) <;> omega
        _ = _ := by ring
    exact_mod_cast h5

/-! ### The short and the long stages -/

theorem crowd_le {ov Cd t : ℕ} (ht : 1 ≤ t) :
    crowdBound ov (t ^ 3) (Cd * t) ≤ ov * (9 + 4 * Cd) ^ 2 * t ^ 6 := by
  have h1 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht
  have h2 : Cd * t ≤ Cd * t ^ 3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t)
  have h3 : 4 * (2 * t ^ 3 + Cd * t) + 1 ≤ (9 + 4 * Cd) * t ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  calc crowdBound ov (t ^ 3) (Cd * t) ≤ ov * ((9 + 4 * Cd) * t ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
    _ = _ := by ring

/-- **The conditions on the stages.** With a constant `Cd`, the short gates have diameters `Cd t` and digit
norms `e^(Cd t³)`, their cones have the radius `Cd t`, and the letters of the long gates have diameters `Cd t`
and digit norms `e^(Cd t²)`. The sides of the long stages are at least `t` and at most `E = 10^8 t^K`. -/
theorem exists_stage_numbers (R Rr s ρ Q u : ℕ) {b : ℝ} (hb : 0 ≤ b) (Cw : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    ∃ Cd t₀ : ℕ, 1 ≤ Cd ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ {L p : ℕ} (G : Scales L R), G.M = 10000 → G.s = s →
      (p : ℝ) ≤ 2 * (t : ℝ) ^ K → ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ G.p ∧ j₁ ≤ t ∧ j₂ ≤ t ^ K ∧
        G.len j₂ ≤ (s + 10 ^ 8) * t ^ K ∧ (j₂ < G.p → t ^ K ≤ G.len j₂) ∧
        2 * Rr ≤ Cd * t ∧ 22 * ρ ≤ Cd * t ∧ famDiam 10000 * G.len (j₁ - 1) ≤ Cd * t ∧
        Q * G.len j₁ + u ≤ Cd * t ∧
        InputShape.lowBound R p t * (famConst R 10000 s b * (10000 ^ 2 * G.len j₁) ^ 2) ≤ 1 ∧
        Real.exp (famConst R 10000 s b * (1 + b) * (10000 ^ 2 * G.len j₁) ^ 3) ≤ Real.exp (Cd * (t : ℝ) ^ 3) ∧
        (j₁ < j₂ → (t : ℝ) ≤ G.side j₁ ∧ G.side j₂ ≤ 10 ^ 8 * t ^ K ∧
          Cw * (1 + Real.log ((10 ^ 8 * t ^ K : ℕ) : ℝ)) ^ 2 ≤ G.side j₁ ∧ 1201 * G.side j₁ ≤ Cd * t ∧
          Real.exp (Cw * (G.side j₁ : ℝ) ^ 2) ≤ Real.exp (Cd * (t : ℝ) ^ 2)) := by
  -- the constants
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = 10 ^ 4 * s + 10 ^ 8 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ, famConst R 10000 s b ≤ F := exists_nat_ge _
  obtain ⟨F', hF'⟩ : ∃ F' : ℕ, (F : ℝ) * (1 + b) * (10000 ^ 2 * Cs) ^ 3 ≤ F' := exists_nat_ge _
  obtain ⟨W, hW⟩ : ∃ W : ℕ, |Cw| * (Cs : ℝ) ^ 2 ≤ W := exists_nat_ge _
  obtain ⟨Cd, hCd⟩ : ∃ Cd, Cd = famDiam 10000 * (s + 1) + 22 * ρ + (Q * Cs + u) + (1201 * Cs + 2 * Rr) +
    F' + W + 1 := ⟨_, rfl⟩
  have b1 : famDiam 10000 * (s + 1) ≤ Cd := by omega
  have b2 : 22 * ρ ≤ Cd := by omega
  have b3 : Q * Cs + u ≤ Cd := by omega
  have b4 : 1201 * Cs ≤ Cd := by omega
  have b5 : 2 * Rr ≤ Cd := by omega
  have b6 : F' ≤ Cd := by omega
  have b7 : W ≤ Cd := by omega
  have b8 : 1 ≤ Cd := by omega
  clear hCd
  obtain ⟨t₂, -, h₂⟩ := exists_digit_numbers R 0 K (2 + F * (10000 ^ 2 * Cs) ^ 2 : ℝ) (by positivity)
  obtain ⟨t₃, -, h₃⟩ := exists_log_sq_le Cw K
  refine ⟨Cd, t₂ + t₃ + 1, b8, by omega, fun t ht {L p} G hM hs hp => ?_⟩
  have ht1 : 1 ≤ t := by omega
  replace h₂ := h₂ t (by omega) p
  replace h₃ := h₃ t (by omega)
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hx0 : (0 : ℝ) < t := by linarith
  have hT1 : 1 ≤ t ^ K := Nat.one_le_pow _ _ ht1
  obtain ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hside, hlow, hlen₁, hsides, hlen₂⟩ :=
    exists_levels G hM (C := s) hs.le ht1 (by omega : 1 ≤ K)
  rw [← hCs] at hside
  -- the lengths of the two stages
  have hls : G.len j₁ ≤ G.side j₁ := G.len_le_side (hj.trans hjp)
  have hl₁ : G.len j₁ ≤ Cs * t := hls.trans hside
  have hlen0 : G.len 0 = s := by rw [Scales.len, pow_zero, one_mul, hs]
  have hl₀ : G.len (j₁ - 1) ≤ (s + 1) * t := by
    rcases Nat.eq_zero_or_pos j₁ with h | h
    · rw [h, hlen0]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht1)
    · exact (hlow _ (by omega)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hside₂ : 1 ≤ j₂ → G.side j₂ ≤ 10 ^ 8 * t ^ K := fun h => by
    have h8 := hsides (j₂ - 1) (by omega)
    rwa [Nat.sub_add_cancel h] at h8
  have hl₂ : G.len j₂ ≤ (s + 10 ^ 8) * t ^ K := by
    rcases Nat.eq_zero_or_pos j₂ with h | h
    · rw [h, hlen0]
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hT1)
    · exact ((G.len_le_side hjp).trans (hside₂ h)).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hl₁' : (10000 ^ 2 * (G.len j₁ : ℝ)) ≤ 10000 ^ 2 * Cs * t := by
    have h8 : (G.len j₁ : ℝ) ≤ Cs * t := by exact_mod_cast hl₁
    calc 10000 ^ 2 * (G.len j₁ : ℝ) ≤ 10000 ^ 2 * (Cs * t) := by gcongr
      _ = _ := by ring
  have hside' : (G.side j₁ : ℝ) ≤ Cs * t := by exact_mod_cast hside
  have hCdt : Cd ≤ Cd * t := Nat.le_mul_of_pos_right _ ht1
  have hmul' : ∀ {a : ℕ} (i : ℕ), a ≤ Cd → (a : ℝ) * (t : ℝ) ^ i ≤ Cd * (t : ℝ) ^ i := fun {a} i h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  refine ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hl₂, hlen₂, b5.trans hCdt, b2.trans hCdt, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · refine (Nat.mul_le_mul_left _ hl₀).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right t b1
  · calc Q * G.len j₁ + u ≤ Q * (Cs * t) + u * t :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hl₁) (Nat.le_mul_of_pos_right _ ht1)
      _ = (Q * Cs + u) * t := by ring
      _ ≤ _ := Nat.mul_le_mul_right t b3
  · have hp' : (p : ℝ) ≤ (2 + F * (10000 ^ 2 * Cs) ^ 2) * (t : ℝ) ^ K := by
      have h8 : (0 : ℝ) ≤ F * (10000 ^ 2 * Cs) ^ 2 * (t : ℝ) ^ K := by positivity
      rw [add_mul]; linarith
    obtain ⟨-, d₂, -⟩ := h₂ hp'
    have hlow0 : 0 ≤ InputShape.lowBound R p t := by unfold InputShape.lowBound; positivity
    refine (mul_le_mul_of_nonneg_left ?_ hlow0).trans d₂
    calc famConst R 10000 s b * (10000 ^ 2 * (G.len j₁ : ℝ)) ^ 2 ≤ F * (10000 ^ 2 * Cs * t) ^ 2 :=
          mul_le_mul hF (pow_le_pow_left₀ (by positivity) hl₁' 2) (by positivity) (Nat.cast_nonneg F)
      _ = F * (10000 ^ 2 * Cs) ^ 2 * (t : ℝ) ^ 2 := by ring
      _ ≤ _ := by rw [add_mul]; linarith [pow_nonneg hx0.le 2]
  · refine Real.exp_le_exp.mpr ?_
    have h8 : famConst R 10000 s b * (1 + b) ≤ F * (1 + b) := mul_le_mul_of_nonneg_right hF (by linarith)
    calc _ ≤ F * (1 + b) * (10000 ^ 2 * Cs * t) ^ 3 :=
          mul_le_mul h8 (pow_le_pow_left₀ (by positivity) hl₁' 3) (by positivity) (by positivity)
      _ = F * (1 + b) * (10000 ^ 2 * Cs) ^ 3 * (t : ℝ) ^ 3 := by ring
      _ ≤ F' * (t : ℝ) ^ 3 := by gcongr
      _ ≤ _ := hmul' 3 b6
  · have hts : (t : ℝ) ≤ G.side j₁ := by exact_mod_cast (hlen₁ h).trans hls
    refine ⟨hts, hside₂ (by omega), h₃.trans hts, ?_, Real.exp_le_exp.mpr ?_⟩
    · calc 1201 * G.side j₁ ≤ 1201 * (Cs * t) := Nat.mul_le_mul_left _ hside
        _ = 1201 * Cs * t := by ring
        _ ≤ _ := Nat.mul_le_mul_right t b4
    · calc Cw * (G.side j₁ : ℝ) ^ 2 ≤ |Cw| * (Cs * t) ^ 2 :=
            mul_le_mul (le_abs_self Cw) (pow_le_pow_left₀ (Nat.cast_nonneg _) hside' 2) (by positivity)
              (abs_nonneg _)
        _ = |Cw| * (Cs : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
        _ ≤ W * (t : ℝ) ^ 2 := by gcongr
        _ ≤ _ := hmul' 2 b7

/-! ### The near list, the words and the errors -/

/-- **The conditions on the near list, on the words and on the errors.** The near list has the radius
`C₁ t^K`, the words have at most `C₁ t^(K-1)` letters, and `Gp` is the number of the last stage. The error of
the other gates is `η κ / 64`. -/
theorem exists_count_numbers (k x₀ c₁ c₂ ov u K₁ s' : ℕ) {c ξ κ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {K : ℕ} (hK : 2 ≤ K) : ∃ C₁ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {L p Gp j₂ ℓ₂ : ℕ} {η : ℝ}, Gp < L → j₂ ≤ Gp → j₂ ≤ t ^ K → ℓ₂ ≤ s' * t ^ K → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K → ∃ (n m : ℕ) (μ ε : ℝ),
        layerCount c₁ c₂ j₂ * (ov * (x₀ * (16 * (1 + (C₁ * t ^ K + (K₁ * ℓ₂ + u))) ^ 2))) ≤ n ∧
        (0 < μ ∧ μ ≤ 1 ∧ μ * ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 130 ≤ 1 ∧
          μ ≤ ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 130 * μ) ∧
        (n * (Real.exp (-t) + Real.exp (-((10 ^ 8 * t ^ K : ℕ) : ℝ))) ≤ 1 / 8 ∧
          n * (((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 130 * μ) ≤ 1 / 2) ∧
        (4 * (1 / μ) ^ (C₁ * t ^ (K - 1)) * ((2 ^ (2 * (4 * (2 * t ^ 13 + 1) ^ 2) *
            (4 * t ^ 13 * (C₁ * t ^ (K - 1)) / t ^ 40)) : ℕ) : ℝ) ≤ m ∧
          m = 4 * t ^ ((133 * K + 2) * (C₁ * t ^ (K - 1))) * 2 ^ (2 * (4 * (2 * t ^ 13 + 1) ^ 2) *
            (4 * t ^ 13 * (C₁ * t ^ (K - 1)) / t ^ 40))) ∧
        (16 * (n * Real.exp (-((10 ^ 8 * t ^ K : ℕ) : ℝ)) + (1 / Real.exp t) ^ (C₁ * t ^ (K - 1) + 1)) ≤ ε ∧
          0 ≤ ε ∧ 8 * (Real.exp t ^ (k + 1) * ε + η * κ / 64) ≤ η * κ) ∧
        (48 * (layerCount c₁ c₂ j₂ * layerSize Gp L : ℕ) * (2 + 3 * x₀) *
              Real.exp (-(((C₁ * t ^ K : ℕ) : ℝ) / ξ)) ≤
            η * κ / 64 ∧
          (∀ ℓ : ℕ, t ^ K ≤ ℓ → 64 * (256 * Gp * layerSize Gp L : ℕ) * Real.exp (-(c * (ℓ * Real.log ℓ))) ≤
            η * κ / 64) ∧ 0 ≤ η * κ / 64 ∧ η * κ / 64 ≤ 1) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 + ⌈6 * ξ⌉₊ := ⟨_, rfl⟩
  have hC₁2 : 2 ≤ C₁ := by omega
  have hC₁ξ : 6 * ξ ≤ C₁ := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈6 * ξ⌉₊ ≤ C₁))
  obtain ⟨Cn, hCn⟩ : ∃ Cn, Cn = (6678 + c₁ + c₂) * (ov * (x₀ * (16 * (1 + C₁ + K₁ * s' + u) ^ 2))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = (10 ^ 8) ^ 130 := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = 150000 * (6678 + c₁ + c₂) * (2 + 3 * x₀) := ⟨_, rfl⟩
  obtain ⟨t₄, -, h₄⟩ := word_errors k (3 * K + 1) hK hκ
  obtain ⟨t₅, -, h₅⟩ := gate_errors (Nat.cast_nonneg N₁) hK hc hξ hκ
  obtain ⟨t₆, h₆⟩ := exists_mul_pow_mul_exp_le 2 (3 * K + 1) (ε := 1 / 8) (by norm_num)
  refine ⟨C₁, t₄ + t₅ + t₆ + Cn + 2 * B + 1, by omega,
    fun t ht {L p Gp j₂ ℓ₂ η} hGp hj hj₂ hℓ₂ hη hη' hlogQ => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hBt : 2 * B ≤ t := by omega
  have hCnt : Cn ≤ t := by omega
  have hL : 1 ≤ L := by omega
  replace h₄ := h₄ t (by omega) (p := p) hC₁2 hL hη hη' hlogQ
  replace h₅ := h₅ t (by omega) (p := p) hC₁ξ hL hη hη' hlogQ
  replace h₆ := h₆ t (by omega)
  clear ht
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hx0 : (0 : ℝ) < t := by linarith
  -- the near gates and the weights
  have hE' : ((10 ^ 8 * t ^ K : ℕ) : ℝ) = 10 ^ 8 * (t : ℝ) ^ K := by push_cast; ring
  have hEt : (t : ℝ) ≤ ((10 ^ 8 * t ^ K : ℕ) : ℝ) := by
    rw [hE']
    have h8 : (t : ℝ) ≤ (t : ℝ) ^ K := le_self_pow₀ hx1 (by omega)
    linarith [pow_nonneg hx0.le K]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((10 ^ 8 * t ^ K : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hE] at h₄ hE' hEt ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = layerCount c₁ c₂ j₂ *
    (ov * (x₀ * (16 * (1 + (C₁ * t ^ K + (K₁ * ℓ₂ + u))) ^ 2))) := ⟨_, rfl⟩
  have hn1 : n ≤ t ^ (3 * K + 1) := by
    rw [hn]
    refine (near_count_le ht1 hj₂ hℓ₂).trans ?_
    rw [← hCn, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hCnt
  have hn2 : (n : ℝ) ≤ (t : ℝ) ^ (3 * K + 1) := by exact_mod_cast hn1
  obtain ⟨m1, m2, m3, m4, m5⟩ := count_weights ht1 hB hBt rfl hn2 hE' rfl
  have hδ : Real.exp (-E) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have hnP : (n : ℝ) * (Real.exp (-t) + Real.exp (-E)) ≤ 1 / 8 := by
    calc (n : ℝ) * (Real.exp (-t) + Real.exp (-E))
        ≤ (t : ℝ) ^ (3 * K + 1) * (Real.exp (-t) + Real.exp (-t)) := by gcongr
      _ = 2 * (t : ℝ) ^ (3 * K + 1) * Real.exp (-t) := by ring
      _ ≤ 1 / 8 := h₆
  -- the errors
  have hw := h₄ n hn2
  obtain ⟨a1, a2⟩ := all_count_le (c₁ := c₁) (c₂ := c₂) (x₀ := x₀) hj hGp
  rw [← hN₁] at a1 a2
  have hηκ : 0 < η * κ := mul_pos hη hκ
  have hηκ1 : η * κ ≤ 1 := mul_le_one₀ (by linarith) hκ.le hκ1
  refine ⟨n, _, 1 / (t : ℝ) ^ (133 * K + 2), _, hn.ge, ⟨m1, m2, m3, m4⟩, ⟨hnP, m5⟩,
    ⟨(word_count_eq rfl).le, rfl⟩, ⟨le_rfl, by positivity, by linarith⟩, ?_, fun ℓ hℓ => ?_, by positivity,
    by linarith⟩
  · exact (h₅ _ a1).1.trans (by linarith)
  · exact ((h₅ _ a2).2 ℓ hℓ).trans (by linarith)

/-! ### All conditions together -/

/-- **All conditions on the numbers of a local computation can be satisfied.** Everything is a function of the
number `t`, from a constant on: the accuracy is `t^K` on a logarithmic scale, the short stages have lengths
below `t`, the omitted stages have lengths of at least `t^K`. -/
theorem exists_fits (R k x₀ Rr : ℕ) {b : ℝ} (hb : 0 ≤ b) (𝒩 : MeasurementNumbers) (hρ : 1 ≤ 𝒩.ρ) {Q : ℕ}
    (hQ : 1 ≤ Q) (K₁ : ℕ) {c κw : ℝ} (hc : 0 < c) (hκw : 1 ≤ κw) (Cw : ℝ) {κT : ℝ} (hκT : 0 < κT)
    (hκT1 : κT ≤ 1) {K : ℕ} (hK : 2 ≤ K) : ∃ C₁ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {L p : ℕ} {η : ℝ} (G : Scales L R), G.M = 10000 → G.s = 𝒩.s → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K → ∃ 𝔫 : LocalNumbers, 𝔫.x₀ = x₀ ∧
        𝔫.Fits 𝒩 G b Q K₁ c p (t + 2 * t ^ 12) κw Cw (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) ∧
        2 * Rr ≤ 𝔫.ρ₀ ∧ 1 ≤ 𝔫.A₀ ∧ 0 ≤ 𝔫.ε ∧ 8 * (𝔫.Λ ^ (k + 1) * 𝔫.ε + 𝔫.ε') ≤ η * κT ∧
        𝔫.w = t ^ 40 ∧ 𝔫.A' = Real.exp ((t : ℝ) ^ 46) ∧ 𝔫.Λ = Real.exp t ∧ 𝔫.Nw = C₁ * t ^ (K - 1) ∧
        𝔫.m ≤ 4 * t ^ ((133 * K + 2) * (C₁ * t ^ (K - 1))) * 2 ^ (C₁ * t ^ (K - 1)) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by
    rw [hξ]
    exact_mod_cast Nat.mul_pos hQ (Nat.pow_pos (by omega))
  obtain ⟨Cd, t₁, hCd, -, h₁⟩ := exists_stage_numbers R Rr 𝒩.s 𝒩.ρ Q ((𝒩.c₁ + 𝒩.c₂ + 6) * (22 * 𝒩.ρ)) hb Cw hK
  obtain ⟨C₁, t₂, -, h₂⟩ := exists_count_numbers k x₀ 𝒩.c₁ 𝒩.c₂ (tableOverlap 𝒩.ρ)
    ((𝒩.c₁ + 𝒩.c₂ + 6) * (22 * 𝒩.ρ)) K₁ (𝒩.s + 10 ^ 8) hc hξ0 hκT hκT1 hK
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = Cd + (6678 + 𝒩.c₁ + 𝒩.c₂) + tableOverlap 𝒩.ρ * (9 + 4 * Cd) ^ 2 := ⟨_, rfl⟩
  obtain ⟨t₃, -, h₃⟩ := exists_normal_numbers (C := C₂) (by omega) hξ0 4
  obtain ⟨t₄, -, h₄⟩ := exists_digit_numbers R 0 K 2 zero_le_two
  obtain ⟨t₅, -, h₅⟩ := exists_pow_le_two_pow (2 ^ (3 * ballCard R + 2) * 2 * (10 ^ 8) ^ 10) (11 * K)
  refine ⟨C₁, t₁ + t₂ + t₃ + t₄ + t₅ + Cd + 1, by omega, fun t ht {L p η} G hM hs hη hη' hlogQ => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hCdt : Cd ≤ t := by omega
  have z₂ : t₂ ≤ t := by omega
  have z₃ : t₃ ≤ t := by omega
  replace h₁ := h₁ t (by omega) (p := p) G hM hs
  replace h₄ := h₄ t (by omega) p
  replace h₅ := h₅ t (by omega)
  clear ht
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hx0 : (0 : ℝ) < t := by linarith
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨-, -, hp, -⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hp' : (p : ℝ) ≤ 2 * (t : ℝ) ^ K := by linarith
  obtain ⟨j₁, j₂, hj, hjp, hj₁, hj₂, hl₂, hlen₂, s1, s2, s3, s4, s5, s6, s7⟩ := h₁ hp'
  obtain ⟨n, m, μ, ε, u1, ⟨u2, u3, u4, u5⟩, ⟨u6, u7⟩, ⟨u8, u9⟩, ⟨u10, u11, u12⟩, u13, u14, u15, u16⟩ :=
    h₂ t z₂ (p := p) (p_lt_L G) hjp hj₂ hl₂ hη hη' hlogQ
  obtain ⟨-, -, d₃⟩ := h₄ hp'
  -- the short gates
  have hd₁ : Cd * t ≤ C₂ * t := Nat.mul_le_mul_right _ (by omega)
  have hns : layerCount 𝒩.c₁ 𝒩.c₂ j₁ ≤ C₂ * t := by
    have h8 : 𝒩.c₁ ≤ 𝒩.c₁ * t := Nat.le_mul_of_pos_right _ ht1
    have h9 : 𝒩.c₂ ≤ 𝒩.c₂ * t := Nat.le_mul_of_pos_right _ ht1
    refine le_trans ?_ (Nat.mul_le_mul_right t (by omega : 6678 + 𝒩.c₁ + 𝒩.c₂ ≤ C₂))
    rw [layerCount, Nat.add_mul, Nat.add_mul]
    omega
  have hNc : crowdBound (tableOverlap 𝒩.ρ) (t ^ 3) (Cd * t) ≤ C₂ * t ^ 6 :=
    (crowd_le ht1).trans (Nat.mul_le_mul_right _ (by omega))
  have hr : Cd * t ≤ C₂ * t ^ 2 := hd₁.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t))
  have hCd1 : (1 : ℝ) ≤ Cd := by exact_mod_cast hCd
  have hCC : (Cd : ℝ) ≤ C₂ := by exact_mod_cast (by omega : Cd ≤ C₂)
  have hA2 : 2 ≤ Real.exp (Cd * (t : ℝ) ^ 3) := by
    have h8 : (1 : ℝ) ≤ Cd * (t : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hx1)
    linarith [Real.add_one_le_exp (Cd * (t : ℝ) ^ 3)]
  have hA' : Real.exp (Cd * (t : ℝ) ^ 3) ≤ Real.exp (C₂ * (t : ℝ) ^ 3) := Real.exp_le_exp.mpr (by gcongr)
  have hA₀ : Real.exp (Cd * (t : ℝ) ^ 2) ≤ Real.exp ((t : ℝ) ^ 45) := by
    refine Real.exp_le_exp.mpr ?_
    calc (Cd : ℝ) * (t : ℝ) ^ 2 ≤ t * (t : ℝ) ^ 2 := by
          have : (Cd : ℝ) ≤ t := by exact_mod_cast hCdt
          gcongr
      _ = (t : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  have hΛ : Real.exp (t : ℝ) ≤ Real.exp (C₂ * t) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left hx0.le (hCd1.trans hCC))
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := h₃ t z₃ hd₁ hr hns hNc hd₁ hA2 hA' hA₀
    (by positivity) d₃ (Real.exp_pos _).le hΛ
  -- the long gates
  have hlowE : InputShape.lowBound R p (t + 2 * t ^ 12) * ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 10 ≤ 1 := by
    have h8 : (0 : ℝ) < 2 ^ (t + 2 * t ^ 12) := by positivity
    have h9 : (2 : ℝ) ^ t ≤ 2 ^ (t + 2 * t ^ 12) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    rw [InputShape.lowBound, div_mul_eq_mul_div, div_le_one h8]
    refine le_trans ?_ (h₅.trans h9)
    have h10 : ((t : ℝ) ^ K) ^ 10 = (t : ℝ) ^ (10 * K) := by rw [← pow_mul, mul_comm]
    have h11 : (t : ℝ) ^ (11 * K) = (t : ℝ) ^ K * (t : ℝ) ^ (10 * K) := by rw [← pow_add]; congr 1; ring
    have h12 : ((10 ^ 8 * t ^ K : ℕ) : ℝ) = 10 ^ 8 * (t : ℝ) ^ K := by push_cast; ring
    calc (2 : ℝ) ^ (3 * ballCard R + 2) * p * ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 10 ≤
          2 ^ (3 * ballCard R + 2) * (2 * (t : ℝ) ^ K) * ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 10 := by gcongr
      _ = 2 ^ (3 * ballCard R + 2) * 2 * (10 ^ 8) ^ 10 * (t : ℝ) ^ (11 * K) := by
          rw [h12, mul_pow, h10, h11]; ring
  have hP : corrBound 4 (Cd * t) (t ^ 3) ξ * Real.exp t ≤ Real.exp (-t) :=
    n9.trans (Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ hx1 (by norm_num))))
  have hm1 : m ≤ 4 * t ^ ((133 * K + 2) * (C₁ * t ^ (K - 1))) * 2 ^ (C₁ * t ^ (K - 1)) := by
    rw [u9]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (n12 _))
  clear h₁ h₂ h₃ h₄ h₅ u9 n12 hΛ hA₀ hA' hCC hr hNc hns hd₁ hC₂ hlogQ hp hp' hη' hCdt hl₂ hj₁ hj₂
  subst hξ
  exact ⟨
    { x₀ := x₀, j₁ := j₁, j₂ := j₂, p₃ := t, d := Cd * t, ℓ := t ^ 3, r := Cd * t,
      kc := layerCount 𝒩.c₁ 𝒩.c₂ j₁ * (crowdBound (tableOverlap 𝒩.ρ) (t ^ 3) (Cd * t) + 1), ρ₀ := Cd * t,
      ρ' := t ^ 13, Rn := C₁ * t ^ K, n := n, Nw := C₁ * t ^ (K - 1), w := t ^ 40, m := m,
      E := 10 ^ 8 * t ^ K,
      A := Real.exp (Cd * (t : ℝ) ^ 3), A₀ := Real.exp (Cd * (t : ℝ) ^ 2), A' := Real.exp ((t : ℝ) ^ 46),
      Λ := Real.exp t, μ := μ, P := Real.exp (-t), M := ((10 ^ 8 * t ^ K : ℕ) : ℝ) ^ 130 * μ,
      δ := Real.exp (-((10 ^ 8 * t ^ K : ℕ) : ℝ)), ε := ε, ε' := η * κT / 64 }, rfl,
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
          Λ_le := Real.exp_le_exp.mpr ((s7 h).1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hκw))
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

/-! ### The numbers of the programs -/

/-- The number of table bits in a cell of the grid, for `p₁ = t + 2 t^12 + t^46` digits. -/
theorem table_bits_le {t K cf B u : ℕ} (ht : 1 ≤ t) (hK : 127 ≤ K) :
    (8 * t ^ 40 + 1) ^ 2 * (cf + B * (t + 2 * t ^ 12 + t ^ 46 + u + 2)) ≤
      81 * (cf + B * (6 + u)) * t ^ (K - 1) := by
  have h1 : 1 ≤ t ^ 40 := Nat.one_le_pow _ _ ht
  have h2 : 1 ≤ t ^ 46 := Nat.one_le_pow _ _ ht
  have h3 : t ≤ t ^ 46 := Nat.le_self_pow (by norm_num) t
  have h4 : t ^ 12 ≤ t ^ 46 := Nat.pow_le_pow_right ht (by norm_num)
  have h5 : t + 2 * t ^ 12 + t ^ 46 + u + 2 ≤ (6 + u) * t ^ 46 := by
    have : u ≤ u * t ^ 46 := Nat.le_mul_of_pos_right _ h2
    rw [Nat.add_mul]
    omega
  have h6 : cf + B * (t + 2 * t ^ 12 + t ^ 46 + u + 2) ≤ (cf + B * (6 + u)) * t ^ 46 := by
    calc _ ≤ cf * t ^ 46 + B * ((6 + u) * t ^ 46) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ h2) (Nat.mul_le_mul_left _ h5)
      _ = _ := by ring
  calc _ ≤ (9 * t ^ 40) ^ 2 * ((cf + B * (6 + u)) * t ^ 46) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) h6
    _ = 81 * (cf + B * (6 + u)) * t ^ 126 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega))

/-- The number of low digits in a cell of the grid. -/
theorem low_count_le {t K B p : ℕ} (ht : 1 ≤ t) (hp : (p : ℝ) ≤ 2 * (t : ℝ) ^ K) :
    (((8 * t ^ 40 + 1) ^ 2 * (B * p) : ℕ) : ℝ) ≤ 162 * B * (t : ℝ) ^ (K + 80) := by
  have h1 : 1 ≤ t ^ 40 := Nat.one_le_pow _ _ ht
  have h2 : (8 * t ^ 40 + 1) ^ 2 * (B * p) ≤ 81 * t ^ 80 * (B * p) := by
    refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ (9 * t ^ 40) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  calc (((8 * t ^ 40 + 1) ^ 2 * (B * p) : ℕ) : ℝ) ≤ ((81 * t ^ 80 * (B * p) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = 81 * (t : ℝ) ^ 80 * (B * p) := by push_cast; ring
    _ ≤ 81 * (t : ℝ) ^ 80 * (B * (2 * (t : ℝ) ^ K)) := by gcongr
    _ = _ := by ring

/-- The number of the words on a logarithmic scale. -/
theorem word_count_le {t K C₁ f : ℕ} (ht : 1 ≤ t) :
    ((4 * t ^ (f * (C₁ * t ^ (K - 1))) * 2 ^ (C₁ * t ^ (K - 1)) : ℕ) : ℝ) ≤
      Real.exp ((4 + f * C₁ + C₁) * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx0 : (0 : ℝ) < t := by linarith
  have hl := Real.log_nonneg hx1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (t : ℝ) ^ (K - 1) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ one_le_pow₀ hx1
  have e1 : (t : ℝ) ^ (f * (C₁ * t ^ (K - 1))) = Real.exp (f * C₁ * S * Real.log t) := by
    rw [mul_comm _ (Real.log (t : ℝ)), Real.exp_mul, Real.exp_log hx0, ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [hS]; ring
  have e2 : (2 : ℝ) ^ (C₁ * t ^ (K - 1)) ≤ Real.exp (C₁ * S) := by
    refine (two_pow_le_exp _).trans_eq ?_
    congr 1
    push_cast
    rw [hS]
  have e3 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  push_cast
  rw [e1, ← hS]
  have h1 : (0 : ℝ) ≤ f * C₁ := by positivity
  have h2 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  calc _ ≤ Real.exp 4 * Real.exp (f * C₁ * S * Real.log t) * Real.exp (C₁ * S) := by gcongr
    _ = Real.exp (4 + f * C₁ * S * Real.log t + C₁ * S) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : 0 ≤ S * Real.log t := by positivity
        have h4 : 0 ≤ (f : ℝ) * C₁ * S := by positivity
        have h5 : 0 ≤ (C₁ : ℝ) * (S * Real.log t) := by positivity
        have e : (4 + f * C₁ + C₁) * S * (1 + Real.log t) = 4 * S + 4 * (S * Real.log t) + f * C₁ * S +
            f * C₁ * S * Real.log t + C₁ * S + C₁ * (S * Real.log t) := by ring
        rw [e]
        linarith

/-- The numbers of the programs as functions of `t`, with the bounds for the cost on a logarithmic scale. -/
theorem exists_program_fits (R k x₀ Rr p₀ cf : ℕ) {b : ℝ} (hb : 0 ≤ b) (𝒩 : MeasurementNumbers) (hρ : 1 ≤ 𝒩.ρ)
    {Q : ℕ} (hQ : 1 ≤ Q) (K₁ : ℕ) {c Cw κT Λ₀ : ℝ} (b₀ : ℝ) (hc : 0 < c) (hκ : 0 < κT) (hκ1 : κT ≤ 1)
    (hΛ₀ : 0 < Λ₀) {K : ℕ} (hK : 127 ≤ K) : ∃ (C : ℝ) (t₀ : ℕ), 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {L p : ℕ} {η : ℝ} (G : Scales L R), G.M = 10000 → G.s = 𝒩.s → 0 < η → η ≤ 1 / 4 →
      Real.log (inputNumber L p η) ≤ (t : ℝ) ^ K →
      ∃ (𝔫 : LocalNumbers) (𝔭 : ProgramNumbers), 𝔫.x₀ = x₀ ∧
        𝔫.Fits 𝒩 G b Q K₁ c p 𝔭.p₂ 1 Cw (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) ∧ 𝔭.Fits 𝔫 R k Rr p₀ cf b₀ κT Λ₀ p η ∧
        (localCost 𝔫.m 𝔫.Nw 𝔭.tableBits 𝔭.lowDigits 𝔭.order 𝔭.l 2 𝔭.q : ℝ) ≤
          Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) ∧
        (𝔭.D + 1 : ℝ) ≤ Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  obtain ⟨C₁, t₁, -, h₁⟩ := exists_fits R k x₀ Rr hb 𝒩 hρ hQ K₁ hc le_rfl Cw hκ hκ1 (K := K) (by omega)
  -- the constants
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ (3 * ballCard R + 1) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = 133 * K + 2 := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y : ℝ, y = 8 / κT + (k + 1) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : ℝ, y = 4 + f * C₁ + C₁ := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y : ℝ, y = (81 * (cf + B * (6 + ⌈b₀⌉₊)) : ℕ) := ⟨_, rfl⟩
  obtain ⟨y₄, hy₄⟩ : ∃ y : ℝ, y = 162 * B := ⟨_, rfl⟩
  have z₁ : 0 ≤ y₁ := by rw [hy₁]; positivity
  have z₂ : 0 ≤ y₂ := by rw [hy₂]; positivity
  have z₃ : 0 ≤ y₃ := by rw [hy₃]; positivity
  have z₄ : 0 ≤ y₄ := by rw [hy₄]; positivity
  have z₅ : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 3 + C₁ + y₁ + y₂ + y₃ + y₄ := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃, h₂⟩ := exists_localSizes (K := K) (by omega) 45 (K + 80) (C := C₂) (by linarith)
  obtain ⟨Dq, hDq⟩ : ∃ Dq : ℕ, Dq = ⌈2 * (k * Λ₀)⌉₊ := ⟨_, rfl⟩
  refine ⟨C₃ + (Dq + 1 + K), t₁ + ⌈Λ₀ * (k : ℝ) ^ 2⌉₊ + p₀ + 1, by omega,
    fun t ht {L p η} G hM hs hη hη' hlogQ => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hp₀ : p₀ ≤ t := by omega
  have hk : Λ₀ * (k : ℝ) ^ 2 ≤ t :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Λ₀ * (k : ℝ) ^ 2⌉₊ ≤ t))
  obtain ⟨𝔫, hx, hfit, k1, k2, k3, k4, hw, hA', hΛ, hNw, hm⟩ := h₁ t (by omega) G hM hs hη hη' hlogQ
  clear ht h₁
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨hlog0, -, hp, hη1⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have hp' : (p : ℝ) ≤ 2 * (t : ℝ) ^ K := by linarith
  have hfar := query_error (k := k) hΛ₀ (by omega : 1 ≤ K) ht1 hk hL hη hη' hlogQ
  rw [← hDq] at hfar
  -- the bounds in the form of `exists_localSizes`
  have hexp : ∀ {x y : ℝ}, x ≤ y → Real.exp x ≤ Real.exp y := fun h => Real.exp_le_exp.mpr h
  have hlt : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg hx1]
  have hpow : ∀ i : ℕ, (0 : ℝ) ≤ (t : ℝ) ^ i := fun i => by positivity
  have e₁ : 𝔫.A' ^ 𝔫.Nw ≤ Real.exp (C₂ * (t : ℝ) ^ (K + 45)) := by
    rw [hA', hNw, ← Real.exp_nat_mul]
    refine hexp ?_
    have e : ((C₁ * t ^ (K - 1) : ℕ) : ℝ) * (t : ℝ) ^ 46 = C₁ * (t : ℝ) ^ (K + 45) := by
      push_cast
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (hpow _)
  have e₂ : 8 * 𝔫.Λ ^ (k + 1) / κT ≤ Real.exp (C₂ * (t : ℝ) ^ (K + 45)) := by
    have h8 : 8 / κT ≤ Real.exp (8 / κT) := by linarith [Real.add_one_le_exp (8 / κT)]
    have h9 : (1 : ℝ) ≤ (t : ℝ) ^ (K + 45) := one_le_pow₀ hx1
    have h10 : (t : ℝ) ≤ (t : ℝ) ^ (K + 45) := le_self_pow₀ hx1 (by omega)
    have h11 : 0 ≤ 8 / κT := by positivity
    rw [hΛ, ← Real.exp_nat_mul]
    calc 8 * Real.exp ((k + 1 : ℕ) * t) / κT = 8 / κT * Real.exp ((k + 1 : ℕ) * t) := by ring
      _ ≤ Real.exp (8 / κT) * Real.exp ((k + 1 : ℕ) * t) := by gcongr
      _ = Real.exp (8 / κT + (k + 1 : ℕ) * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (y₁ * (t : ℝ) ^ (K + 45)) := by
          refine hexp ?_
          rw [hy₁, add_mul]
          push_cast
          exact add_le_add (le_mul_of_one_le_right h11 h9) (mul_le_mul_of_nonneg_left h10 (by positivity))
      _ ≤ _ := hexp (mul_le_mul_of_nonneg_right (by linarith) (hpow _))
  have e₃ : (𝔫.m : ℝ) ≤ Real.exp (C₂ * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
    have h8 : (𝔫.m : ℝ) ≤ ((4 * t ^ (f * (C₁ * t ^ (K - 1))) * 2 ^ (C₁ * t ^ (K - 1)) : ℕ) : ℝ) := by
      rw [hf]; exact_mod_cast hm
    refine (h8.trans (word_count_le ht1)).trans (hexp ?_)
    rw [← hy₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hpow _)) hlt
  have e₄ : (𝔫.Nw : ℝ) ≤ C₂ * (t : ℝ) ^ (K - 1) := by
    rw [hNw]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (hpow _)
  obtain ⟨a, ha⟩ : ∃ a, a = (8 * t ^ 40 + 1) ^ 2 * (cf + B * (t + 2 * t ^ 12 + t ^ 46 + ⌈b₀⌉₊ + 2)) :=
    ⟨_, rfl⟩
  have e₅ : (a : ℝ) ≤ C₂ * (t : ℝ) ^ (K - 1) := by
    have h8 : a ≤ 81 * (cf + B * (6 + ⌈b₀⌉₊)) * t ^ (K - 1) := ha ▸ table_bits_le ht1 hK
    have h9 : (a : ℝ) ≤ y₃ * (t : ℝ) ^ (K - 1) := by rw [hy₃]; exact_mod_cast h8
    exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) (hpow _))
  obtain ⟨d, hd⟩ : ∃ d, d = (8 * t ^ 40 + 1) ^ 2 * (B * p) := ⟨_, rfl⟩
  have e₆ : (d : ℝ) ≤ C₂ * (t : ℝ) ^ (K + 80) := by
    have h8 : (d : ℝ) ≤ y₄ * (t : ℝ) ^ (K + 80) := by rw [hd, hy₄]; exact low_count_le ht1 hp'
    exact h8.trans (mul_le_mul_of_nonneg_right (by linarith) (hpow _))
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
    calc (q : ℝ) ≤ 3 * (t : ℝ) ^ K := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hpow _)
  obtain ⟨l, D, l1, l2, l3, l4, l5, l6, l7⟩ := h₂ (ϱ := t ^ 46) ht1 e₁ e₂ e₃ e₄ e₅ e₆ e₇ le_rfl
  have hone : (1 : ℝ) ≤ (t : ℝ) ^ (K - 1) := one_le_pow₀ hx1
  refine ⟨𝔫, ⟨t + 2 * t ^ 12 + t ^ 46, t + 2 * t ^ 12, q, l, D, Dq * t ^ K, a, d⟩, hx, hfit,
    { ρ₀_ge := k1
      A₀_ge := k2
      ε_nonneg := k3
      small := k4
      far := hfar
      p₀_le := by dsimp only; omega
      p₂_le := Nat.le_add_right _ _
      bits := by rw [hw, ← hB, ha]
      digits := by rw [hw, ← hB, hd]
      A_le := l1
      P_le := l2
      m_le := l3
      N_lt := l4
      digits_lt := l5
      order_ge := l6.trans (Nat.mul_le_mul_right _ (by dsimp only; omega))
      accuracy := hq1 }, l7.trans (hexp ?_), ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hpow _)) hlt
    have : (0 : ℝ) ≤ Dq + 1 + K := by positivity
    linarith
  · have h8 : (1 : ℝ) ≤ (t : ℝ) ^ K := one_le_pow₀ hx1
    have h9 : ((Dq * t ^ K : ℕ) : ℝ) + 1 ≤ (Dq + 1) * (t : ℝ) ^ K := by push_cast; linarith
    refine (h9.trans (mul_pow_le_exp (by positivity) hx1)).trans (hexp ?_)
    refine mul_le_mul_of_nonneg_right ?_ hlt
    have h10 : (0 : ℝ) ≤ Dq + 1 + K := by positivity
    calc (Dq : ℝ) + 1 + K ≤ (Dq + 1 + K) * (t : ℝ) ^ (K - 1) := le_mul_of_one_le_right h10 hone
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hpow _)

end AssemblyNumbers

open AssemblyNumbers

/-- **The numbers exist.** For all constants and for every `ξ > 0` there is a constant `C`, such that on every
large torus, for every precision `p` and every accuracy `η`, there are numbers with all the properties that
the analysis and the programs need, and the number of gates for one local computation is at most `C Q^ξ` with
`Q = 2^p 2 L² / η`. -/
theorem exists_programNumbers (R k x₀ Rr p₀ cf : ℕ) {b : ℝ} (hb : 0 ≤ b) (𝒩 : MeasurementNumbers)
    (hρ : 1 ≤ 𝒩.ρ) {Q : ℕ} (hQ : 1 ≤ Q) (K : ℕ) {c Cw κT Λ₀ : ℝ} (b₀ : ℝ) (hc : 0 < c) (_hCw : 1 ≤ Cw)
    (hκ : 0 < κT) (hκ1 : κT ≤ 1) (hΛ₀ : 0 < Λ₀) :
    ∃ L₁ : ℕ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, ∀ {L : ℕ} (G : Scales L R), L₁ ≤ L → G.M = 10000 → G.s = 𝒩.s →
      ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 → ∃ (𝔫 : LocalNumbers) (𝔭 : ProgramNumbers), 𝔫.x₀ = x₀ ∧
        𝔫.Fits 𝒩 G b Q K c p 𝔭.p₂ 1 Cw (Q * (22 * 𝒩.ρ) ^ 9 : ℕ) ∧ 𝔭.Fits 𝔫 R k Rr p₀ cf b₀ κT Λ₀ p η ∧
        (localCost 𝔫.m 𝔫.Nw 𝔭.tableBits 𝔭.lowDigits 𝔭.order 𝔭.l 2 𝔭.q : ℝ) ≤
          C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
        (𝔭.D + 1 : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
  obtain ⟨C, t₀, -, h⟩ := exists_program_fits R k x₀ Rr p₀ cf hb 𝒩 hρ hQ K (Cw := Cw) b₀ hc hκ hκ1 hΛ₀
    (le_refl 127)
  refine ⟨⌈Real.exp ((t₀ : ℝ) ^ 127)⌉₊, fun ξ hξ => ?_⟩
  obtain ⟨C', -, h'⟩ := exists_power_le (K := 127) (by norm_num) C one_pos hξ
  refine ⟨C', fun {L} G hLL hM hs p η hη hη' => ?_⟩
  have hL : 1 ≤ L := (Nat.zero_le _).trans_lt (p_lt_L G)
  obtain ⟨h1, h2, -, -⟩ := log_inputNumber_bounds (p := p) hL hη hη'
  have h3 := (inputNumber_bounds (p := p) hL hη hη').1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.log (inputNumber L p η) + 1 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by linarith
  -- the length scale
  have h4 := le_scaleNumber_pow (K := 127) (by norm_num) hE0
  have h5 := scaleNumber_pow_le (K := 127) (by norm_num) hE0
  have h6 : t₀ ≤ scaleNumber 127 E := by
    refine le_scaleNumber (by norm_num) ?_
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h7 : Real.exp ((t₀ : ℝ) ^ 127) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hLL)
    have h8 := (Real.le_log_iff_exp_le hL0).mpr h7
    linarith
  have h7 := one_le_scaleNumber 127 E
  obtain ⟨t, ht⟩ : ∃ t, t = scaleNumber 127 E := ⟨_, rfl⟩
  rw [← ht] at h4 h5 h6 h7
  obtain ⟨𝔫, 𝔭, a1, a2, a3, a4, a5⟩ := h t h6 (p := p) G hM hs hη hη' (by linarith)
  have h8 := h' (inputNumber L p η) (by linarith) t h7 (by rw [one_mul, ← hE]; exact h5)
  exact ⟨𝔫, 𝔭, a1, a2, a3, a4.trans h8, a5.trans h8⟩

end LocalExpectations
