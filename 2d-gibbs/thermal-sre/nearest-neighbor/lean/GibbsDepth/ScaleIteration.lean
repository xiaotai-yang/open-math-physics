import GibbsDepth.ScaleIterationAux

/-!
# The iteration of the change of scale with circuits

`circuitScales_of_step`: `CircuitStepStatement q r₀ → CircuitScalesStatement q r₀`. One change of scale with
circuits is applied twice, from the start length `x` to `l₁` and from `l₁` to the end length `l`. In
`circuitScales_of_step_of_two_le` the hypothesis is needed for `q ≥ 2` only.

**The intermediate length** is `l₁ = max (⌈log l⌉²) ((Ks x) ^ (p₁ + 1))` (`mid`). Here `Ks x` bounds the
diameters of the resolution at the start, and `p₁` is the power of the first step.
* First step: the weak changes at `x` are `e^{-c x log x}`. They must be below `l₁ ^ (-110)`, that is
  `log l₁ ≤ c' x log x`, and `log l₁` is at most `2 log (log l + 1) + (p₁ + 1) log (Ks x)`. This is the
  condition `C₂ log log l ≤ x`.
* Second step: the weak changes at `l₁` are `e^{-c l₁ log l₁}`, and `l₁ ≥ (log l)²`. So they are below
  `l ^ (-110)`. Fixed powers of `l₁` are below `l`, since `x ^ p₂ ≤ l`.

**The constants.** The number of layers at the start is `3 k₀ + 3`. It fixes the constants of the first step,
whose number of layers fixes the constants of the second step. The numbers `p₂`, `X₀`, `C₂` are chosen after
both.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace ScaleIteration
open LengthSteps WordPhase

/-! ### Numbers -/

/-- The intermediate length. -/
def mid (K e x l : ℕ) : ℕ := max (⌈Real.log l⌉₊ ^ 2) ((K * x) ^ e)

/-- A weak change is below the power of the new length that is needed. -/
theorem exp_neg_le_rpow {t : ℝ} {X : ℕ} (hX : 1 ≤ X) (h : 110 * Real.log X ≤ t) :
    Real.exp (-t) ≤ (X : ℝ) ^ (-110 : ℝ) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hX), Real.exp_le_exp]
  linarith

/-- Fixed powers of the intermediate length are below the end length. -/
theorem exists_mid_pow_le (C m K e : ℕ) : ∃ p₂ X₀ : ℕ, 1 ≤ p₂ ∧ ∀ x l : ℕ, X₀ ≤ x → x ^ p₂ ≤ l →
    C * (mid K e x l + 1) ^ m ≤ l := by
  -- powers of the logarithm
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → C * (⌈Real.log l⌉₊ ^ 2 + 1) ^ m ≤ l := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2 * m)).def
      (show (0 : ℝ) < 1 / (C * 5 ^ m + 1) by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h1)
    refine ⟨max N 3, fun l hl => ?_⟩
    have h2 := hN l ((le_max_left _ _).trans hl)
    have h3 : (3 : ℝ) ≤ l := by exact_mod_cast (le_max_right _ _).trans hl
    have hlog : 1 ≤ Real.log l := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by linarith)] at h2
    have h4 : (⌈Real.log l⌉₊ : ℝ) ≤ 2 * Real.log l := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log l by linarith)]
    have h5 : (⌈Real.log l⌉₊ : ℝ) ^ 2 + 1 ≤ 5 * Real.log l ^ 2 := by
      have h6 : (⌈Real.log l⌉₊ : ℝ) ^ 2 ≤ (2 * Real.log l) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
      nlinarith
    have h7 : (C : ℝ) * ((⌈Real.log l⌉₊ : ℝ) ^ 2 + 1) ^ m ≤ l := by
      calc (C : ℝ) * ((⌈Real.log l⌉₊ : ℝ) ^ 2 + 1) ^ m ≤ C * (5 * Real.log l ^ 2) ^ m := by gcongr
        _ = C * 5 ^ m * Real.log l ^ (2 * m) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ C * 5 ^ m * (1 / (C * 5 ^ m + 1) * l) := by gcongr
        _ = C * 5 ^ m / (C * 5 ^ m + 1) * l := by ring
        _ ≤ 1 * l := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = l := one_mul _
    exact_mod_cast h7
  refine ⟨1 + (2 * e + 1) * m, N + K + C + 2, by omega, fun x l hx hxl => ?_⟩
  have hx1 : 1 ≤ x := by omega
  have hNl : N ≤ l := (show N ≤ x by omega).trans ((Nat.le_self_pow (by omega) x).trans hxl)
  rcases le_total ((K * x) ^ e) (⌈Real.log l⌉₊ ^ 2) with h | h
  · rw [mid, max_eq_left h]
    exact hN l hNl
  · rw [mid, max_eq_right h]
    have h1 : (K * x) ^ e ≤ x ^ (2 * e) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right x (by omega)) e
    have h2 : (K * x) ^ e + 1 ≤ x ^ (2 * e + 1) := by
      have h3 : 1 ≤ x ^ (2 * e) := Nat.one_le_pow _ _ hx1
      calc (K * x) ^ e + 1 ≤ x ^ (2 * e) + x ^ (2 * e) := Nat.add_le_add h1 h3
        _ = x ^ (2 * e) * 2 := by ring
        _ ≤ x ^ (2 * e) * x := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_succ x (2 * e)).symm
    calc C * ((K * x) ^ e + 1) ^ m ≤ x * (x ^ (2 * e + 1)) ^ m :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 m)
      _ = x ^ (1 + (2 * e + 1) * m) := by rw [← pow_mul, pow_add, pow_one]
      _ ≤ l := hxl

/-- **The rate of the first step.** The weak changes at the start length are small compared with powers of the
intermediate length, if `C₂ log log l ≤ x`. -/
theorem exists_start_rate {κ : ℝ} (hκ : 0 < κ) (K e : ℕ) (hK : 1 ≤ K) : ∃ (X₀ : ℕ) (C₂ : ℝ), 0 < C₂ ∧
    ∀ x l : ℕ, X₀ ≤ x → x ≤ l → C₂ * Real.log (Real.log l) ≤ x →
      110 * Real.log (mid K e x l) + Real.log (2 * ((K * x : ℕ) : ℝ) ^ 2) ≤ κ * (x * Real.log x) := by
  refine ⟨⌈(880 / κ) * (e + 3)⌉₊ + K + 3, 880 / κ, by positivity, fun x l hx hxl hC => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have hl3 : (3 : ℝ) ≤ l := hx3.trans (by exact_mod_cast hxl)
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogl : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hKx : (1 : ℝ) ≤ ((K * x : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    exact Nat.mul_ne_zero (by omega) (by omega))
  -- the logarithms of the two numbers in the maximum
  have h1 : Real.log ((K * x : ℕ) : ℝ) ≤ 2 * Real.log x := by
    rw [show 2 * Real.log x = Real.log ((x : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by linarith) ?_
    push_cast
    have : (K : ℝ) ≤ x := by exact_mod_cast (show K ≤ x by omega)
    nlinarith
  have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hc1 : (1 : ℝ) ≤ ⌈Real.log l⌉₊ := hlogl.trans (Nat.le_ceil _)
  have h3 : Real.log ⌈Real.log l⌉₊ ≤ Real.log x + κ / 880 * x := by
    have h4 : (⌈Real.log l⌉₊ : ℝ) ≤ 2 * Real.log l := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log l by linarith)]
    have h5 : Real.log ⌈Real.log l⌉₊ ≤ Real.log 2 + Real.log (Real.log l) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) h4
    have h6 : Real.log (Real.log l) ≤ κ / 880 * x := by
      calc Real.log (Real.log l) = κ / 880 * (880 / κ * Real.log (Real.log l)) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  have h7 : Real.log (mid K e x l) ≤ 2 * (Real.log x + κ / 880 * x) + e * (2 * Real.log x) := by
    have h8 : (mid K e x l : ℝ) ≤ (⌈Real.log l⌉₊ : ℝ) ^ 2 * ((K * x : ℕ) : ℝ) ^ e := by
      rw [mid, Nat.cast_max]
      push_cast at hKx ⊢
      have h9 : (1 : ℝ) ≤ (⌈Real.log l⌉₊ : ℝ) ^ 2 := one_le_pow₀ hc1
      have h10 : (1 : ℝ) ≤ ((K : ℝ) * x) ^ e := one_le_pow₀ hKx
      exact max_le (le_mul_of_one_le_right (by linarith) h10) (le_mul_of_one_le_left (by linarith) h9)
    have h11 : (0 : ℝ) < mid K e x l := by
      have : 0 < mid K e x l := lt_max_of_lt_right (pow_pos (Nat.mul_pos (by omega) (by omega)) e)
      exact_mod_cast this
    calc Real.log (mid K e x l) ≤ Real.log ((⌈Real.log l⌉₊ : ℝ) ^ 2 * ((K * x : ℕ) : ℝ) ^ e) :=
          Real.log_le_log h11 h8
      _ = 2 * Real.log ⌈Real.log l⌉₊ + e * Real.log ((K * x : ℕ) : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          norm_num
      _ ≤ _ := by gcongr
  have h12 : Real.log (2 * ((K * x : ℕ) : ℝ) ^ 2) ≤ 5 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast at h1 ⊢
    linarith
  -- the length `x` is large
  have h13 : 880 * ((e : ℝ) + 3) ≤ κ * x := by
    have h17 : ⌈(880 / κ) * ((e : ℝ) + 3)⌉₊ ≤ x := by omega
    have h14 : (880 / κ) * ((e : ℝ) + 3) ≤ x := (Nat.le_ceil _).trans (Nat.cast_le.mpr h17)
    calc 880 * ((e : ℝ) + 3) = κ * ((880 / κ) * (e + 3)) := by field_simp
      _ ≤ _ := by gcongr
  have h15 : κ * x ≤ κ * x * Real.log x := le_mul_of_one_le_right (by positivity) hlogx
  have h16 : 880 * ((e : ℝ) + 3) * Real.log x ≤ κ * x * Real.log x := by gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) e]

/-- **The rate of the second step.** The intermediate length is at least the square of `log l`. -/
theorem exists_end_rate {κ : ℝ} (hκ : 0 < κ) : ∃ X₀ : ℕ, ∀ l u : ℕ, X₀ ≤ l → 3 ≤ u → Real.log l ^ 2 ≤ u →
    110 * Real.log l ≤ κ * (u * Real.log u) := by
  refine ⟨⌈Real.exp (110 / κ)⌉₊, fun l u hl hu hlu => ?_⟩
  have h1 : Real.exp (110 / κ) ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast hl)
  have h2 : 110 / κ ≤ Real.log l := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).mpr h1
  have h3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have h4 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h5 : 0 ≤ Real.log l := (by positivity : (0 : ℝ) ≤ 110 / κ).trans h2
  calc 110 * Real.log l = κ * (110 / κ * Real.log l) := by field_simp
    _ ≤ κ * (Real.log l * Real.log l) := by gcongr
    _ = κ * (Real.log l ^ 2 * 1) := by ring
    _ ≤ κ * (u * Real.log u) := by gcongr

/-- The powers in the output are below one power of the end length. -/
theorem pow_out_le (k P : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    P * (l + 1) ^ P ≤ l ^ (k + 3 * P) ∧ k * (P * (l + 1) ^ P) ≤ l ^ (k + 3 * P) := by
  have h1 : ∀ n : ℕ, n ≤ l ^ n := fun n => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hl n)
  have h2 : l + 1 ≤ l ^ 2 := by nlinarith
  have h3 : P * (l + 1) ^ P ≤ l ^ (3 * P) := by
    calc P * (l + 1) ^ P ≤ l ^ P * (l ^ 2) ^ P := Nat.mul_le_mul (h1 P) (Nat.pow_le_pow_left h2 P)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  refine ⟨h3.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (h1 k) h3

/-- The first new length `s` above the old length `u`, or `u` itself if there is no new length. -/
theorem exists_first_length {L r₀ : ℕ} (G : Scales L r₀) {u X : ℕ} (hu : 1 ≤ u) (huX : u ≤ X) :
    ∃ s, 1 ≤ s ∧ u ≤ s ∧ s ≤ X ∧ (cut G u < cut G X → s = G.len (cut G u)) := by
  by_cases h : cut G u < cut G X
  · have h1 := (lt_len_cut G (h.trans_le (cut_le G X))).le
    exact ⟨_, hu.trans h1, h1, len_le_of_lt_cut G _ h, fun _ => rfl⟩
  · exact ⟨u, hu, le_rfl, huX, fun h' => absurd h' h⟩

/-! ### The iteration -/

/-- The iteration for local dimension at least two. -/
theorem circuitScales_of_two_le {q r₀ : ℕ} [NeZero q] (hq : 2 ≤ q) (hstep : CircuitStepStatement q r₀) :
    CircuitScalesStatement q r₀ := by
  intro k₀ Kx C₁ c₀ c₁ hc₀ hc₁ hC₁
  -- the constants of the two steps
  obtain ⟨k₁, K₁, P₁, p₁, Y₁, c₂, C₀₁, hc₂, -, hstep₁⟩ := hstep (3 * k₀ + 3) C₁ c₁ hC₁ hc₁
  obtain ⟨k₂, K₂, P₂, p₂', Y₂, c₃, C₀₂, hc₃, -, hstep₂⟩ := hstep k₁ C₁ c₁ hC₁ hc₁
  -- the constant of the diameters at the start
  obtain ⟨Ks, hKs⟩ : ∃ Ks, Ks = 24 * (1 + (k₀ + 1) * Kx) := ⟨_, rfl⟩
  have hKs1 : 24 ≤ Ks := by rw [hKs]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hKxs : Kx ≤ Ks := by
    rw [hKs]
    calc Kx ≤ (k₀ + 1) * Kx := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ 24 * (1 + (k₀ + 1) * Kx) := by omega
  -- the numbers
  obtain ⟨p₃, X₁, hp₃, hpow⟩ :=
    exists_mid_pow_le ((2 * P₁ + 1) ^ (p₂' + 1)) ((P₁ + 1) * (p₂' + 1)) Ks (p₁ + 1)
  obtain ⟨X₂, C₂, -, hrate₁⟩ := exists_start_rate (lt_min hc₀ hc₂) Ks (p₁ + 1) (by omega)
  obtain ⟨X₃, hrate₂⟩ := exists_end_rate (lt_min hc₂ hc₃)
  refine ⟨k₂, K₂, C₁ + Ks, k₂ + 3 * P₂, p₃ + p₁ + p₂', X₁ + X₂ + X₃ + Y₁ + Y₂ + 3, c₃, max C₀₁ C₀₂, C₂,
    hc₃, ?_⟩
  intro L _ J β H hβ G x l hGM hlog hF hX hsx hbx hxl hC hlL hB
  have hb : 0 ≤ 1 + β * J := by linarith [mul_nonneg hβ H.strength_nonneg]
  have hlog₁ : C₀₁ * (1 + β * J) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hb).trans hlog
  have hlog₂ : C₀₂ * (1 + β * J) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb).trans hlog
  -- the lengths
  have hx3 : 3 ≤ x := by omega
  have hx1 : 1 ≤ x := by omega
  have hpows : ∀ {n : ℕ}, n ≤ p₃ + p₁ + p₂' → x ^ n ≤ l := fun hn => (Nat.pow_le_pow_right hx1 hn).trans hxl
  have hxl' : x ≤ l := by simpa using hpows (n := 1) (by omega)
  have hl1 : 1 ≤ l := hx1.trans hxl'
  have hpowL : ∀ {u n : ℕ}, u ≤ l → n ≤ p₃ + p₁ + p₂' → u ^ n ≤ L := fun hu hn =>
    ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hl1 hn)).trans hlL
  have hKx1 : x ≤ Ks * x := Nat.le_mul_of_pos_left x (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = mid Ks (p₁ + 1) x l := ⟨_, rfl⟩
  have hKu : (Ks * x) ^ (p₁ + 1) ≤ u := by rw [hu]; exact le_max_right _ _
  have hKu1 : Ks * x ≤ u := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hKu
  have hxu : x ≤ u := hKx1.trans hKu1
  have hu1 : 1 ≤ u := hx1.trans hxu
  have hlu : Real.log l ^ 2 ≤ u := by
    have h1 : ⌈Real.log l⌉₊ ^ 2 ≤ u := by rw [hu]; exact le_max_left _ _
    calc Real.log l ^ 2 ≤ (⌈Real.log l⌉₊ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hl1)) (Nat.le_ceil _) 2
      _ ≤ u := by exact_mod_cast h1
  -- all diameters after the first step are at most `ρ`, and a power of `ρ` is below `l`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (2 * P₁ + 1) * (u + 1) ^ (P₁ + 1) := ⟨_, rfl⟩
  have hρl : ρ ^ (p₂' + 1) ≤ l := by
    have h1 := hpow x l (by omega) (hpows (by omega))
    rw [← hu, pow_mul, ← mul_pow, ← hρ] at h1
    exact h1
  have hu11 : 1 ≤ u + 1 := Nat.le_add_left _ _
  have hPρ : P₁ * (u + 1) ^ P₁ ≤ ρ := by
    rw [hρ]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hu11 (Nat.le_succ _))
  have hyρ : (P₁ + 1) * u ≤ ρ := by
    rw [hρ]
    exact Nat.mul_le_mul (by omega) ((Nat.le_succ u).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have hρ1 : 1 ≤ ρ := (Nat.mul_pos (Nat.succ_pos _) hu1).trans_le hyρ
  have hρl1 : ρ ≤ l := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hρl
  have huy : u ≤ (P₁ + 1) * u := Nat.le_mul_of_pos_left u (Nat.succ_pos _)
  have hul : u ≤ l := (huy.trans hyρ).trans hρl1
  -- the common factor of the depths
  obtain ⟨F, hFdef⟩ : ∃ F, F = startFactor q ((C₁ + Ks) * x) := ⟨_, rfl⟩
  have hFs : synthDepth q ((2 * (C₁ * G.s) + 1) ^ 2 + 1) ≤ F := by
    rw [hFdef]
    refine synthDepth_mono (Nat.succ_le_succ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (Nat.mul_le_mul_left 2 ?_)) 2))
    exact Nat.mul_le_mul (Nat.le_add_right _ _) hsx
  -- the start
  obtain ⟨R, hR⟩ : ∃ R, 1 + (k₀ + 1) * (Kx * x) = R := ⟨_, rfl⟩
  have hRK : 24 * R ≤ Ks * x := by
    have h1 : (1 + (k₀ + 1) * Kx) * x = x + (k₀ + 1) * (Kx * x) := by ring
    rw [← hR, hKs, mul_assoc, h1]
    exact Nat.mul_le_mul_left 24 (Nat.add_le_add_right hx1 _)
  have hFR : synthDepth q ((12 * R) ^ 2 + 1) ≤ F := by
    rw [hFdef]
    refine synthDepth_mono (Nat.succ_le_succ (Nat.pow_le_pow_left ?_ 2))
    have h1 : Ks * x ≤ (C₁ + Ks) * x := Nat.mul_le_mul_right x (Nat.le_add_left _ _)
    omega
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = Real.exp (-(c₀ * (x * Real.log x))) := ⟨_, rfl⟩
  have hη₀0 : 0 < η₀ := by rw [hη₀]; exact Real.exp_pos _
  have hxlog : 0 ≤ (x : ℝ) * Real.log x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hx1))
  have hulog : 0 ≤ (u : ℝ) * Real.log u :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hu1))
  have hr₁ := hrate₁ x l (by omega) hxl' hC
  rw [← hu] at hr₁
  -- the weak changes of the start, after the grouping
  have hηs : 2 * (((12 * R) ^ 2 : ℕ) * η₀) ≤ (u : ℝ) ^ (-110 : ℝ) := by
    have h1 : (((12 * R) ^ 2 : ℕ) : ℝ) ≤ ((Ks * x : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (show 12 * R ≤ Ks * x by omega) 2
    have h2 : (0 : ℝ) < 2 * ((Ks * x : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((Ks * x : ℕ) : ℝ) := by exact_mod_cast hx1.trans hKx1
      positivity
    calc 2 * (((12 * R) ^ 2 : ℕ) * η₀) ≤ 2 * (((Ks * x : ℕ) : ℝ) ^ 2 * η₀) := by gcongr
      _ = Real.exp (Real.log (2 * ((Ks * x : ℕ) : ℝ) ^ 2)) * η₀ := by rw [Real.exp_log h2]; ring
      _ = Real.exp (-(c₀ * (x * Real.log x) - Real.log (2 * ((Ks * x : ℕ) : ℝ) ^ 2))) := by
          rw [hη₀, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          refine exp_neg_le_rpow hu1 ?_
          have h3 := mul_le_mul_of_nonneg_right (min_le_left c₀ c₂) hxlog
          linarith
  have hηs1 : (((12 * R) ^ 2 : ℕ) : ℝ) * η₀ ≤ 1 := by
    have h1 : (u : ℝ) ^ (-110 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hu1) (by norm_num)
    have h2 : 0 ≤ (((12 * R) ^ 2 : ℕ) : ℝ) * η₀ := by positivity
    linarith
  have hstart := scaleResolution_mono (exists_start hq hη₀0 hR hηs1 hFR (hη₀ ▸ hB)) le_rfl hRK
    (Nat.mul_le_mul_right x hKxs)
  -- the first step
  obtain ⟨s₁, hs1, hxs, hsu, hsn⟩ := exists_first_length G hx1 hxu
  have hy : ∀ {v : ℕ}, x ≤ v → G.s ≤ v ∧ 1 + β * J ≤ v := fun hv =>
    ⟨hsx.trans hv, hbx.trans (by exact_mod_cast hv)⟩
  have hsmall₁ : Real.exp (-c₂ * (s₁ * Real.log s₁)) ≤ (u : ℝ) ^ (-110 : ℝ) := by
    refine (exp_rlogr_anti hc₂.le hx1 hxs).trans ?_
    rw [neg_mul]
    refine exp_neg_le_rpow hu1 ?_
    have h1 := mul_le_mul_of_nonneg_right (min_le_right c₀ c₂) hxlog
    have h2 : 0 ≤ Real.log (2 * ((Ks * x : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((Ks * x : ℕ) : ℝ) := by exact_mod_cast hx1.trans hKx1
      exact Real.log_nonneg (by nlinarith)
    linarith
  obtain ⟨ρ₁, -, hρ₁, hres₁⟩ := hstep₁ hGM hF hlog₁ (y := Ks * x) (X := u) (s := s₁) (n := cut G x)
    (n' := cut G u) (ρ := Ks * x) (F := F) (D := 1) (T := 1) ((show Y₁ ≤ x by omega).trans hKx1) le_rfl
    ((Nat.pow_le_pow_right (hx1.trans hKx1) (Nat.le_succ _)).trans hKu) (hpowL hul (by omega))
    (hy hKx1).1 (hy hKx1).2 (cut_mono G hxu) (cut_le G u) (fun j hj => (len_le_of_lt_cut G j hj).trans hKx1)
    (len_le_of_lt_cut G) hs1 hsu hsn hsmall₁ hηs hFs hu1 hu1 hstart
  -- the second step
  obtain ⟨s₂, ht1, hut, htl, htn⟩ := exists_first_length G hu1 hul
  have hr₂ := hrate₂ l u (by omega) (by omega) hlu
  have hsmall₂ : Real.exp (-c₃ * (s₂ * Real.log s₂)) ≤ (l : ℝ) ^ (-110 : ℝ) := by
    refine (exp_rlogr_anti hc₃.le hu1 hut).trans ?_
    rw [neg_mul]
    exact exp_neg_le_rpow hl1 (hr₂.trans (mul_le_mul_of_nonneg_right (min_le_right c₂ c₃) hulog))
  have hη₂ : Real.exp (-(c₂ * (u * Real.log u))) ≤ (l : ℝ) ^ (-110 : ℝ) :=
    exp_neg_le_rpow hl1 (hr₂.trans (mul_le_mul_of_nonneg_right (min_le_left c₂ c₃) hulog))
  have hxy : x ≤ (P₁ + 1) * u := hxu.trans huy
  obtain ⟨ρ₂, hlρ, hρ₂, hres₂⟩ := hstep₂ hGM hF hlog₂ (y := (P₁ + 1) * u) (X := l) (s := s₂) (n := cut G u)
    (n' := cut G l) (ρ := ρ) (F := F) ((show Y₂ ≤ x by omega).trans hxy) hyρ
    ((Nat.pow_le_pow_right hρ1 (Nat.le_succ _)).trans hρl) (hpowL le_rfl (by omega)) (hy hxy).1 (hy hxy).2
    (cut_mono G hul) (cut_le G l) (fun j hj => (len_le_of_lt_cut G j hj).trans huy) (len_le_of_lt_cut G)
    ht1 htl htn hsmall₂ hη₂ hFs (hPρ.trans hρl1) (hPρ.trans hρl1)
    (scaleResolution_mono (scaleResolution_of_ideal hres₁) le_rfl (hρ₁.trans hPρ)
      (Nat.mul_le_mul_right u (Nat.le_succ P₁)))
  -- the end
  obtain ⟨he₁, he₂⟩ := pow_out_le k₂ P₂ (show 2 ≤ l by omega)
  rw [← hFdef]
  exact circuitResolutionF_of_scale hres₂ hlρ (hρ₂.trans he₁) he₂ he₁

end ScaleIteration

/-- **The change of scale with circuits from a start length to an end length**, from one change of scale with
circuits. The hypothesis is only needed for `q ≥ 2`. For local dimension one no gates are needed. -/
theorem circuitScales_of_step_of_two_le {q r₀ : ℕ} [NeZero q] (hstep : 2 ≤ q → CircuitStepStatement q r₀) :
    CircuitScalesStatement q r₀ := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · obtain rfl : q = 1 := by have := NeZero.ne q; omega
    intro k₀ Kx C₁ c₀ c₁ _ _ _
    refine ⟨0, 0, 0, 1, 1, 1, 1, 0, 0, one_pos, fun {L} _ {J β} H hβ G x l _ _ _ _ _ _ _ _ _ _ => ?_⟩
    exact ScaleIteration.circuitResolutionF_of_one (posSemidef_self_mul_conjTranspose _) (pow_one l).ge
  · exact ScaleIteration.circuitScales_of_two_le hq (hstep hq)

/-- The same with the change of scale for the given local dimension as the hypothesis. -/
theorem circuitScales_of_step {q r₀ : ℕ} [NeZero q] (hstep : CircuitStepStatement q r₀) :
    CircuitScalesStatement q r₀ :=
  circuitScales_of_step_of_two_le fun _ => hstep

end GibbsDepth
