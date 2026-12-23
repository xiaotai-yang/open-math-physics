import GibbsDepth.FastInputs

/-!
# Numbers for the updates of whole cells

The conditions on the size of the budget `E` in `FastUpdates.lean`, and the errors of one update. Write
`R = E / log (2 + E)`. The length `ℓ` is between `E ^ γ` and `E ^ (2 γ)`, and the largest length `N` is
between `R` and `B₀ R`. So `N log ℓ` is at least a multiple of `E` (`budget_facts`), and a polynomial in `N`
times `e^{-c ℓ log ℓ}` is small (`total_size_le`).
-/

noncomputable section
open Filter Topology

namespace GibbsDepth

/-- The range for a smaller constant. -/
theorem LargeRange.mono {A A' b E : ℝ} {L : ℕ} (h : LargeRange A b E L) (hA : A' ≤ A)
    (hb : 0 ≤ b) : LargeRange A' b E L :=
  ⟨(Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (by positivity)))).trans h.hot,
    h.sqrt_le, h.le_exp⟩

/-- The budget is larger than the constant in its lower bound. -/
theorem le_of_exp_exp_le {A b E : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (h : Real.exp (Real.exp (A * (1 + b) ^ 3)) ≤ E) : A ≤ E := by
  refine le_trans ?_ h
  have h1 : A ≤ A * (1 + b) ^ 3 := le_mul_of_one_le_right hA (one_le_pow₀ (by linarith))
  have h2 := Real.add_one_le_exp (A * (1 + b) ^ 3)
  have h3 := Real.add_one_le_exp (Real.exp (A * (1 + b) ^ 3))
  linarith

theorem LargeRange.le {A b E : ℝ} {L : ℕ} (h : LargeRange A b E L) (hA : 0 ≤ A) (hb : 0 ≤ b) : A ≤ E :=
  le_of_exp_exp_le hA hb h.hot

namespace FastNumbers

/-- **Large budgets.** All conditions on the size of the budget `E` that are used below. -/
theorem exists_numbers (a₁ a₂ ℓ₀ : ℝ) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) : ∃ E₀ : ℝ, 1 ≤ E₀ ∧
    ∀ E : ℝ, E₀ ≤ E → 2 * E ^ (1 / 2 : ℝ) ≤ E / Real.log (2 + E) ∧ ℓ₀ ≤ E ^ γ ∧
      a₁ * E ^ 3 * Real.exp (-(c * E ^ γ)) ≤ 1 / 300 ∧ a₂ * E ^ 2 * Real.exp (-E) ≤ 1 := by
  have hpow : Tendsto (fun E : ℝ => E ^ γ) atTop atTop := tendsto_rpow_atTop hγ
  -- the logarithm is below the square root
  have h1 : ∀ᶠ E : ℝ in atTop, 2 * E ^ (1 / 2 : ℝ) ≤ E / Real.log (2 + E) := by
    have h2 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
    have h3 := (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).eventually h2
    filter_upwards [h3, eventually_ge_atTop 1] with E h3 hE
    simp only [id] at h3
    have hlog : 0 < Real.log (2 + E) := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at h3
    have h4 : (2 + E) ^ (1 / 2 : ℝ) ≤ 2 * E ^ (1 / 2 : ℝ) := by
      calc (2 + E) ^ (1 / 2 : ℝ) ≤ (4 * E) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 * E ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]
            norm_num
    have h5 : E ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) = E := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h6 : 0 ≤ E ^ (1 / 2 : ℝ) := by positivity
    rw [le_div_iff₀ hlog]
    calc 2 * E ^ (1 / 2 : ℝ) * Real.log (2 + E) ≤ 2 * E ^ (1 / 2 : ℝ) * (1 / 4 * (2 * E ^ (1 / 2 : ℝ))) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = E ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by ring
      _ = E := h5
  have h2 : ∀ᶠ E : ℝ in atTop, ℓ₀ ≤ E ^ γ := hpow.eventually_ge_atTop ℓ₀
  -- a power against the exponential of a small power
  have h3 : ∀ᶠ E : ℝ in atTop, a₁ * E ^ 3 * Real.exp (-(c * E ^ γ)) ≤ 1 / 300 := by
    have h4 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / γ) c hc).comp hpow).const_mul a₁
    rw [mul_zero] at h4
    filter_upwards [h4.eventually_le_const (show (0 : ℝ) < 1 / 300 by norm_num),
      eventually_ge_atTop 1] with E h5 hE
    simp only [Function.comp_apply] at h5
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hγ.ne'] at h5
    rw [mul_assoc, ← neg_mul]
    exact_mod_cast h5
  have h6 : ∀ᶠ E : ℝ in atTop, a₂ * E ^ 2 * Real.exp (-E) ≤ 1 := by
    have h7 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul a₂
    rw [mul_zero] at h7
    filter_upwards [h7.eventually_le_const one_pos] with E h8
    rwa [mul_assoc]
  obtain ⟨E₀, hE₀⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h6)))
  exact ⟨max E₀ 1, le_max_right _ _, fun E hE => hE₀ E ((le_max_left _ _).trans hE)⟩

/-- **The lengths `ℓ ≥ E ^ γ` and `N ≥ R`.** With `R = E / log (2 + E)` the product `N log ℓ` is at least a
multiple of `E`. Powers of `ℓ` with a small total exponent are below `N`. -/
theorem budget_facts {E γ : ℝ} {ℓ N p : ℕ} (hE : 1 ≤ E) (h1 : 2 * E ^ (1 / 2 : ℝ) ≤ E / Real.log (2 + E))
    (hγ : 0 < γ) (hγp : γ * (8 * (p + 1)) ≤ 1) (hℓ1 : E ^ γ ≤ ℓ) (hℓ2 : (ℓ : ℝ) ≤ E ^ (2 * γ))
    (hN : E / Real.log (2 + E) ≤ N) : ℓ + 1 ≤ N ∧ ℓ ^ (2 * p + 1) ≤ N ∧ γ / 2 * E ≤ N * Real.log ℓ ∧
      E / Real.log (2 + E) ≤ E := by
  have hE0 : 0 < E := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = E ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hs] at h1
  have hs1 : 1 ≤ s := hs ▸ Real.one_le_rpow hE (by norm_num)
  have hss : s * s = E := by rw [hs, ← Real.rpow_add hE0]; norm_num
  have hlog : 1 ≤ Real.log (2 + E) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 < Real.log (2 + E) := by linarith
  set R := E / Real.log (2 + E) with hR
  have hRE : R ≤ E := div_le_self hE0.le hlog
  have hRlog : R * Real.log (2 + E) = E := div_mul_cancel₀ E hlog0.ne'
  have hs2 : 2 ≤ s := by nlinarith
  have hE4 : 4 ≤ E := by nlinarith
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hR0 : 0 ≤ R := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hℓs : (ℓ : ℝ) ≤ s := hℓ2.trans (by
    rw [hs]; exact Real.rpow_le_rpow_of_exponent_le hE (by nlinarith))
  refine ⟨?_, ?_, ?_, hRE⟩
  · have : (ℓ : ℝ) + 1 ≤ N := by linarith
    exact_mod_cast this
  · have h2 : (ℓ : ℝ) ^ (2 * p + 1) ≤ s := by
      calc (ℓ : ℝ) ^ (2 * p + 1) ≤ (E ^ (2 * γ)) ^ (2 * p + 1) := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ2 _
        _ = E ^ (2 * γ * (2 * p + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le]; push_cast; ring_nf
        _ ≤ s := by rw [hs]; exact Real.rpow_le_rpow_of_exponent_le hE (by nlinarith)
    have h3 : (ℓ : ℝ) ^ (2 * p + 1) ≤ N := by linarith
    exact_mod_cast h3
  · have h2 : γ * Real.log E ≤ Real.log ℓ := by
      rw [← Real.log_rpow hE0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hE0 _) hℓ1
    have h3 : Real.log (2 + E) ≤ 2 * Real.log E := by
      have h4 := Real.log_le_log (by linarith) (show 2 + E ≤ E ^ 2 by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h4
    have h5 : γ / 2 * Real.log (2 + E) ≤ Real.log ℓ := by nlinarith
    calc γ / 2 * E = R * (γ / 2 * Real.log (2 + E)) := by linear_combination (-(γ / 2)) * hRlog
      _ ≤ N * Real.log ℓ := mul_le_mul hN h5 (by positivity) hN0.le

/-- A length `N ≥ R` has a logarithm of the order `log (2 + E)`. -/
theorem log_le_two_mul_log {E : ℝ} {N : ℕ} (hE : 1 ≤ E) (h1 : 2 * E ^ (1 / 2 : ℝ) ≤ E / Real.log (2 + E))
    (hN : E / Real.log (2 + E) ≤ N) : Real.log (2 + E) ≤ 2 * Real.log N := by
  have h2 : E ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) = E := by rw [← Real.rpow_add (by linarith)]; norm_num
  have h3 : 0 ≤ E ^ (1 / 2 : ℝ) := by positivity
  have h4 : 2 * E ^ (1 / 2 : ℝ) ≤ N := h1.trans hN
  have h5 := Real.log_le_log (by linarith) (show 2 + E ≤ (N : ℝ) ^ 2 by nlinarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at h5

/-! ### The errors of one update -/

section Errors
variable {E γ : ℝ} {ℓ N B₀ C : ℕ}

/-- The error of the work space, in a square of side `V N` with a large constant `V`. The weight for the
wrong letters is `s = c_s log ℓ / N`. -/
theorem blank_error_le {a : ℝ} {V : ℕ} (hE : 1 ≤ E) (hγ : 0 < γ) (ha : 0 < a) (hV1 : 1 ≤ V)
    (hV : 16 / (a * γ) ≤ V) (hNℓ : γ / 2 * E ≤ N * Real.log ℓ) {s α : ℝ}
    (hs : s * (α * ((V * N : ℕ) : ℝ) ^ 2) = a * ((V : ℝ) ^ 2 * (N * Real.log ℓ))) :
    Real.exp (2 - s * (α * ((V * N : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-(6 * E)) := by
  refine Real.exp_le_exp.mpr ?_
  rw [hs]
  rw [div_le_iff₀ (by positivity)] at hV
  have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have h3 : 0 ≤ (N : ℝ) * Real.log ℓ := le_trans (by positivity) hNℓ
  have h4 : 8 * E ≤ a * ((V : ℝ) ^ 2 * (N * Real.log ℓ)) := by
    calc 8 * E = 16 * E / 2 := by ring
      _ ≤ V * (a * γ) * E / 2 := by gcongr
      _ = a * (V * 1 * (γ / 2 * E)) := by ring
      _ ≤ a * (V * V * (N * Real.log ℓ)) := by gcongr
      _ = _ := by ring
  linarith

/-- A multiple of the largest length as a multiple of the budget. -/
theorem radius_le (hE : 1 ≤ E) (hNE : (N : ℝ) ≤ B₀ * E) :
    2 * ((C : ℝ) * N) + 1 ≤ (2 * C * B₀ + 1) * E := by
  have h4 : (C : ℝ) * N ≤ C * (B₀ * E) := by gcongr
  nlinarith

/-- The error of the localized projections, if the rows are kept up to a large multiple `b N`. -/
theorem line_error_le {c₂ : ℝ} {b : ℕ} (hE : 1 ≤ E) (hγ : 0 < γ) (hc₂ : 0 < c₂) (hb : 14 / (c₂ * γ) ≤ b)
    (hNℓ : γ / 2 * E ≤ N * Real.log ℓ) (hNE : (N : ℝ) ≤ B₀ * E)
    (h6 : (2 + 64 * (2 * C * B₀ + 1) ^ 2) * E ^ 2 * Real.exp (-E) ≤ 1) :
    lineError c₂ (C * N) (b * N) ℓ ≤ Real.exp (-(6 * E)) := by
  unfold lineError
  rw [div_le_iff₀ (by positivity)] at hb
  have hE0 : 0 ≤ E := by linarith
  have h1 : 7 * E ≤ c₂ * (((b * N : ℕ) : ℝ) * Real.log ℓ) := by
    push_cast
    calc 7 * E = 14 * E / 2 := by ring
      _ ≤ b * (c₂ * γ) * E / 2 := by gcongr
      _ = c₂ * (b * (γ / 2 * E)) := by ring
      _ ≤ c₂ * (b * (N * Real.log ℓ)) := by gcongr
      _ = _ := by ring
  have h2 : 2 + 64 * (2 * ((C * N : ℕ) : ℝ) + 1) ^ 2 ≤ (2 + 64 * (2 * C * B₀ + 1) ^ 2) * E ^ 2 := by
    have h3 := radius_le (C := C) hE hNE
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : 1 ≤ E ^ 2 := one_le_pow₀ hE
    rw [mul_pow] at h4
    push_cast
    linarith
  have e : Real.exp (-(7 * E)) = Real.exp (-E) * Real.exp (-(6 * E)) := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ (2 + 64 * (2 * (C : ℝ) * B₀ + 1) ^ 2) * E ^ 2 * Real.exp (-(7 * E)) :=
        mul_le_mul h2 (Real.exp_le_exp.mpr (neg_le_neg h1)) (Real.exp_pos _).le (by positivity)
    _ = (2 + 64 * (2 * (C : ℝ) * B₀ + 1) ^ 2) * E ^ 2 * Real.exp (-E) * Real.exp (-(6 * E)) := by rw [e]; ring
    _ ≤ 1 * Real.exp (-(6 * E)) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = _ := one_mul _

/-- The weak gates near an update have a small total size. -/
theorem total_size_le {c : ℝ} {k : ℕ} (hE : 1 ≤ E) (hc : 0 ≤ c) (hNE : (N : ℝ) ≤ B₀ * E)
    (hℓ : E ^ γ ≤ ℓ) (hlog : 1 ≤ Real.log ℓ)
    (h3 : (256 * B₀ + k) * (2 * C * B₀ + 1) ^ 2 * E ^ 3 * Real.exp (-(c * E ^ γ)) ≤ 1 / 300) :
    (((256 * N + k) * (2 * (C * N) + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ 1 / 300 := by
  refine le_trans ?_ h3
  have h1 : (((256 * N + k) * (2 * (C * N) + 1) ^ 2 : ℕ) : ℝ) ≤
      (256 * B₀ + k) * (2 * C * B₀ + 1) ^ 2 * E ^ 3 := by
    have h2 : (256 * N + k : ℝ) ≤ (256 * B₀ + k) * E := by
      have h4 : (k : ℝ) ≤ k * E := le_mul_of_one_le_right (Nat.cast_nonneg k) hE
      nlinarith
    push_cast
    calc (256 * N + k : ℝ) * (2 * (C * N) + 1) ^ 2 ≤ (256 * B₀ + k) * E * ((2 * C * B₀ + 1) * E) ^ 2 :=
          mul_le_mul h2 (pow_le_pow_left₀ (by positivity) (radius_le hE hNE) 2) (by positivity)
            (by positivity)
      _ = _ := by ring
  have h2 : Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ Real.exp (-(c * E ^ γ)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc))
    exact hℓ.trans (le_mul_of_one_le_right (Nat.cast_nonneg ℓ) hlog)
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- **The weight of one gate.** A gate of length `r` between `ℓ` and `N` has a support of at most
`(2 (K r + k X) + 1)²` sites after the conjugation with circuits of range `k X`, `X ≤ ℓ ^ p`. With the weight
`s = c_s log ℓ / N` for every site and a small constant `c_s` only half of its rate is lost. -/
theorem weight_le {c cs : ℝ} {K k r n X p : ℕ} (hc : 0 ≤ c) (hcs0 : 0 ≤ cs)
    (hcs1 : cs * (4 * (2 * K + 1) ^ 2) ≤ c) (hcs2 : cs * (8 * k ^ 2) ≤ 1) (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ r)
    (hrN : r ≤ N) (hX : X ≤ ℓ ^ p)
    (hpN : ℓ ^ (2 * p + 1) ≤ N) (hn : n ≤ (2 * (K * r + k * X) + 1) ^ 2) :
    Real.exp (cs * Real.log ℓ / N * n) * Real.exp (-(c * (r * Real.log r))) ≤
      3 * Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hr' : (ℓ : ℝ) ≤ r := by exact_mod_cast hℓr
  have hr1 : (1 : ℝ) ≤ r := hℓ'.trans hr'
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ'
  have hlogr : Real.log ℓ ≤ Real.log r := Real.log_le_log (by linarith) hr'
  -- the number of sites
  have h1 : (n : ℝ) ≤ 2 * (2 * K + 1) ^ 2 * (r : ℝ) ^ 2 + 8 * k ^ 2 * (X : ℝ) ^ 2 := by
    have h2 : (n : ℝ) ≤ (2 * (K * r + k * X) + 1) ^ 2 := by exact_mod_cast hn
    have h3 : (2 * (K * r + k * X) + 1 : ℝ) ≤ (2 * K + 1) * r + 2 * (k * X) := by nlinarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg (((2 * K + 1) * r : ℝ) - 2 * (k * X))]
  -- the part of the circuits
  have h2 : Real.log ℓ * (X : ℝ) ^ 2 ≤ N := by
    have h3 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h4 : (X : ℝ) ≤ (ℓ : ℝ) ^ p := by exact_mod_cast hX
    calc Real.log ℓ * (X : ℝ) ^ 2 ≤ ℓ * ((ℓ : ℝ) ^ p) ^ 2 := by gcongr
      _ = (ℓ : ℝ) ^ (2 * p + 1) := by ring
      _ ≤ N := by exact_mod_cast hpN
  have h3 : cs * Real.log ℓ / N * n ≤ c / 2 * (r * Real.log r) + 1 := by
    have h4 : cs * Real.log ℓ / N * n ≤
        cs * Real.log ℓ / N * (2 * (2 * K + 1) ^ 2 * (r : ℝ) ^ 2 + 8 * k ^ 2 * (X : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h4.trans ?_
    have h5 : cs * Real.log ℓ / N * (2 * (2 * K + 1) ^ 2 * (r : ℝ) ^ 2) ≤ c / 2 * (r * Real.log r) := by
      calc cs * Real.log ℓ / N * (2 * (2 * K + 1) ^ 2 * (r : ℝ) ^ 2)
          = cs * (4 * (2 * K + 1) ^ 2) / 2 * (Real.log ℓ * r * (r / N)) := by ring
        _ ≤ c / 2 * (Real.log r * r * 1) := by
            gcongr
            exact (div_le_one hN0).mpr hrN'
        _ = _ := by ring
    have h6 : cs * Real.log ℓ / N * (8 * k ^ 2 * (X : ℝ) ^ 2) ≤ 1 := by
      calc cs * Real.log ℓ / N * (8 * k ^ 2 * (X : ℝ) ^ 2)
          = cs * (8 * k ^ 2) * (Real.log ℓ * (X : ℝ) ^ 2 / N) := by ring
        _ ≤ 1 * 1 := by
            gcongr
            exact (div_le_one hN0).mpr h2
        _ = 1 := one_mul 1
    rw [mul_add]
    exact add_le_add h5 h6
  have h7 : (ℓ : ℝ) * Real.log ℓ ≤ r * Real.log r := mul_le_mul hr' hlogr hlogℓ (by linarith)
  calc Real.exp (cs * Real.log ℓ / N * n) * Real.exp (-(c * (r * Real.log r)))
      = Real.exp (cs * Real.log ℓ / N * n - c * (r * Real.log r)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (1 + -(c / 2 * (ℓ * Real.log ℓ))) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ c / 2)
        linarith
    _ = Real.exp 1 * Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (-(c / 2 * (ℓ * Real.log ℓ))) := by
        gcongr
        linarith [Real.exp_one_lt_d9]

end Errors

end FastNumbers

end GibbsDepth
