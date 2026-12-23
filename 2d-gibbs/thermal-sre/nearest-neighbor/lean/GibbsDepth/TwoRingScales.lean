import GibbsDepth.FirstRing
import GibbsDepth.TwoRings
import GibbsDepth.LengthFamily

/-!
# The choice of all lengths for two rings (Section 15, Eqs. (361) and (362))

The lengths of a disk with two rings are explicit functions of `y = 1 + b` and of the cell size `s`. Write
`x = log s`. The openings of the first squares are those of `FirstRing.lean`, with the radius
`w = ⌈Cw y x⌉`. They are the only reason for a large radius of the disk: a trial has the cost `y w`, so
`N₁ = exp (O(y² x))` candidates are needed.

* `g = 10^5 Ch s` is the spacing of the candidates, `N₁` their number, and `u₁ = 10^5 N₁ g` the distance of
  the marks of a first square. These are `spacing`, `firstCand` and `firstGap`.
* `squareMarks`: the number `k₁ = 1000 ⌈x⌉^k` of marks on each side of the middle of a face, and
  `squareRadius`: the radius `r₁ = (k₁ + 20) u₁` of a first square.
* `trialNumber`: the number `Nt = 10 + ⌈x⌉^4` of trials at a main mark. It has to be larger than a multiple
  of `log r`. The distance of two trials is `V = 10^5 r₁`, see `trialStep`.
* `mainGap`: the distance `u = 10^5 Nt V` of the main marks. `mainEnd`: `D₁ = u s^6`. `mainMargin`:
  `D = 10^6 D₁`. `mainRadius`: `r = 10^6 s D`.

**Results.**
* `exists_log_mainRadius_le`: **`log r = O(y² log s)`**. With `log s ~ y` this is `log r = O(y³)`, Eq.
  (362).
* `exists_two_conditions`: the numerical conditions for the trials (`TrialTree.lean`) and for the main ring
  (`MainRing.lean`). The number `Nt` of trials and the power `r₁^{1/4}` are larger than any given multiple
  of `log r`, and a power of `x` of marks suffices.
* `twoLengths`: the lengths as `TwoRingLengths`.
* `exists_twoRing`: the lengths are a `LengthFamily` with `e = 1`. So they satisfy the conditions
  `DiskScale` and `OrderScales` of the mesh.

All of this holds for `log s ≥ C y`, where `C` depends only on the range, on the constants `K` and on the
exponent `k`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Finset

namespace GibbsDepth

namespace LengthConsts

/-! ### The choice of the lengths -/

/-- The number `k₁ = 1000 ⌈log s⌉^k` of marks on each side of the middle of a face of a first square. -/
def squareMarks (k s : ℕ) : ℕ := 1000 * ⌈Real.log s⌉₊ ^ k

/-- The number `Nt = 10 + ⌈log s⌉^4` of trials at a main mark. It is larger than every fixed multiple of
`log r`. -/
def trialNumber (s : ℕ) : ℕ := 10 + ⌈Real.log s⌉₊ ^ 4

variable (K : LengthConsts) (k : ℕ) (y : ℝ) (s : ℕ)

/-- The radius `r₁ = (k₁ + 20) u₁` of a first square. The distance `u₁` of its marks is `K.firstGap y s`. -/
def squareRadius : ℕ := (squareMarks k s + 20) * K.firstGap y s

/-- The distance of two trials at a main mark, in units of the spacing of the candidates. It is chosen such
that `V = 10^5 r₁`, see `trialStep_mul`. -/
def trialStep : ℕ := 10 ^ 10 * ((squareMarks k s + 20) * K.firstCand y s)

/-- The distance `u = 10^5 Nt V` between two main marks. -/
def mainGap : ℕ := 10 ^ 5 * (trialNumber s * (K.trialStep k y s * K.spacing s))

/-- The half width `D₁ = u s^6` of the end regions of the designated lines. -/
def mainEnd : ℕ := K.mainGap k y s * s ^ 6

/-- The distance `D = 10^6 D₁` between the main ring and the boundary of the disk. -/
def mainMargin : ℕ := 10 ^ 6 * K.mainEnd k y s

/-- The radius `r = 10^6 s D` of the main ring. -/
def mainRadius : ℕ := 10 ^ 6 * s * K.mainMargin k y s

variable {K k y s}

theorem trialStep_mul : K.trialStep k y s * K.spacing s = 10 ^ 5 * K.squareRadius k y s := by
  unfold trialStep squareRadius firstGap
  ring

theorem mainRadius_eq : K.mainRadius k y s =
    10 ^ 32 * K.Ch * s ^ 8 * trialNumber s * (squareMarks k s + 20) * K.firstCand y s := by
  unfold mainRadius mainMargin mainEnd mainGap trialStep spacing
  ring

theorem one_le_squareMarks {k s : ℕ} (h : 1 ≤ Real.log s) : 1000 ≤ squareMarks k s := by
  have h₁ : 1 ≤ ⌈Real.log s⌉₊ ^ k := Nat.one_le_pow _ _ (one_le_ceil_log h)
  unfold squareMarks
  omega

/-- The number of marks of a first square is at most a power of `log s`. -/
theorem squareMarks_le {k s : ℕ} (h : 1 ≤ Real.log s) :
    (squareMarks k s : ℝ) ≤ 1000 * (2 * Real.log s) ^ k := by
  have h₁ : (⌈Real.log s⌉₊ : ℝ) ≤ 2 * Real.log s := by
    have := (Nat.ceil_lt_add_one (a := Real.log s) (by linarith)).le
    linarith
  unfold squareMarks
  push_cast
  gcongr

/-- The number of marks of a first square is at least a power of `log s`. -/
theorem le_squareMarks {k s : ℕ} (h : 1 ≤ Real.log s) : 1000 * Real.log s ^ k ≤ (squareMarks k s : ℝ) := by
  have h₁ := Nat.le_ceil (Real.log s)
  unfold squareMarks
  push_cast
  gcongr

theorem le_trialNumber (s : ℕ) : Real.log s ^ 4 ≤ trialNumber s := by
  have h₁ : Real.log s ^ 4 ≤ (⌈Real.log s⌉₊ : ℝ) ^ 4 := by
    rcases le_or_gt 0 (Real.log s) with h | h
    · exact pow_le_pow_left₀ h (Nat.le_ceil _) 4
    · -- the logarithm of a natural number is nonnegative
      exact absurd (Real.log_natCast_nonneg s) (not_le.mpr h)
  unfold trialNumber
  push_cast
  linarith

/-- **The size of the disks, Eq. (341) for two rings**: `log r` is at most a multiple of `y² log s`. The
first power of `log s` comes from the small openings of the first squares. -/
theorem exists_log_mainRadius_le (K : LengthConsts) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ} {s r₀ : ℕ},
    K.FirstGood y s r₀ → 0 < K.mainRadius k y s ∧
      Real.log (K.mainRadius k y s) ≤ C * (y ^ 2 * Real.log s) := by
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have ht := trialCost_nonneg K.a
  have hc : (1 : ℝ) ≤ K.Ch := by exact_mod_cast K.one_le_Ch
  have hc0 : 0 ≤ Real.log K.Ch := Real.log_nonneg hc
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨32 * Real.log 10 + Real.log K.Ch + 8 + 15 + (1020 + k) +
    2 * (trialCost K.a + 2) * K.Cv * K.Cw, by positivity, fun {y s r₀} h => ?_⟩
  have hs : 0 < s := h.s_pos
  have hN : 0 < K.firstCand y s := h.one_le_cand
  have hL : 0 < ⌈Real.log s⌉₊ := one_le_ceil_log h.one_le_log
  have hM := one_le_squareMarks (k := k) h.one_le_log
  have hT : 0 < trialNumber s := by unfold trialNumber; omega
  have hC : 0 < K.Ch := K.one_le_Ch
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hN' : (0 : ℝ) < K.firstCand y s := by exact_mod_cast hN
  have hL' : (0 : ℝ) < ⌈Real.log s⌉₊ := by exact_mod_cast hL
  have hT' : (0 : ℝ) < trialNumber s := by exact_mod_cast hT
  have hc1 : (0 : ℝ) < K.Ch := by linarith
  have hM' : (0 : ℝ) < squareMarks k s + 20 := by positivity
  refine ⟨by rw [mainRadius_eq]; positivity, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact h.one_le_log
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ h.one_le_y
  have h4 : x ≤ y ^ 2 * x := le_mul_of_one_le_left (by linarith) hy2
  have h3 : 1 ≤ y ^ 2 * x := hx1.trans h4
  have hlc : Real.log ⌈Real.log s⌉₊ ≤ x := by
    have h1 := Real.log_le_sub_one_of_pos hL'
    have h2 := (Nat.ceil_lt_add_one (a := Real.log s) (by linarith [h.one_le_log])).le
    linarith
  -- the factors
  have h1 : Real.log (K.firstCand y s) ≤ (trialCost K.a + 2) * K.firstPrice y s :=
    (Real.log_le_iff_le_exp hN').mpr h.cand_le
  have h2 : K.firstPrice y s ≤ K.Cv * y * (2 * (K.Cw * y * x)) := by
    have := h.one_le_y
    rw [firstPrice, hx]
    exact mul_le_mul_of_nonneg_left h.width_le (by positivity)
  have h5 : (trialCost K.a + 2) * K.firstPrice y s ≤
      (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x))) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : (trialCost K.a + 2) * (K.Cv * y * (2 * (K.Cw * y * x))) =
      2 * (trialCost K.a + 2) * K.Cv * K.Cw * (y ^ 2 * x) := by ring
  have h7 : 32 * Real.log 10 ≤ 32 * Real.log 10 * (y ^ 2 * x) := le_mul_of_one_le_right (by positivity) h3
  have h8 : Real.log K.Ch ≤ Real.log K.Ch * (y ^ 2 * x) := le_mul_of_one_le_right hc0 h3
  have h9 : Real.log (trialNumber s) ≤ 15 * (y ^ 2 * x) := by
    have e₁ : (trialNumber s : ℝ) ≤ 11 * (⌈Real.log s⌉₊ : ℝ) ^ 4 := by
      have e₂ : (1 : ℝ) ≤ (⌈Real.log s⌉₊ : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hL)
      unfold trialNumber
      push_cast
      linarith
    have e₃ : Real.log (11 * (⌈Real.log s⌉₊ : ℝ) ^ 4) = Real.log 11 + 4 * Real.log ⌈Real.log s⌉₊ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have e₄ : Real.log 11 ≤ 11 := Real.log_le_self (by norm_num)
    calc Real.log (trialNumber s) ≤ Real.log (11 * (⌈Real.log s⌉₊ : ℝ) ^ 4) := Real.log_le_log hT' e₁
      _ ≤ _ := by rw [e₃]; linarith
  have h11 : Real.log (squareMarks k s + 20) ≤ (1020 + k) * (y ^ 2 * x) := by
    have e₁ : (squareMarks k s : ℝ) + 20 ≤ 1020 * (⌈Real.log s⌉₊ : ℝ) ^ k := by
      have e₂ : (1 : ℝ) ≤ (⌈Real.log s⌉₊ : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hL)
      unfold squareMarks
      push_cast
      linarith
    have e₃ : Real.log (1020 * (⌈Real.log s⌉₊ : ℝ) ^ k) = Real.log 1020 + k * Real.log ⌈Real.log s⌉₊ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have e₄ : Real.log 1020 ≤ 1020 := Real.log_le_self (by norm_num)
    have e₅ : (k : ℝ) * Real.log ⌈Real.log s⌉₊ ≤ k * (y ^ 2 * x) :=
      mul_le_mul_of_nonneg_left (hlc.trans h4) hk
    have e₆ : (1020 : ℝ) ≤ 1020 * (y ^ 2 * x) := le_mul_of_one_le_right (by norm_num) h3
    calc Real.log (squareMarks k s + 20) ≤ Real.log (1020 * (⌈Real.log s⌉₊ : ℝ) ^ k) := Real.log_le_log hM' e₁
      _ ≤ _ := by rw [e₃]; linarith
  have e : (K.mainRadius k y s : ℝ) =
      10 ^ 32 * K.Ch * s ^ 8 * trialNumber s * (squareMarks k s + 20) * K.firstCand y s := by
    rw [mainRadius_eq]
    push_cast
    ring
  rw [e, Real.log_mul (by positivity) hN'.ne', Real.log_mul (by positivity) hM'.ne',
    Real.log_mul (by positivity) hT'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hc1.ne', Real.log_pow, Real.log_pow, ← hx]
  push_cast
  linarith

/-- **The conditions for the mesh, as numbers.** For large cells the logarithm of the pitch of the mesh and
the radius of the openings are at most `s^(1/8)`, and `100 log r ≤ s`. -/
theorem exists_mainRadius_small (K : LengthConsts) (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {y : ℝ} {s r₀ m : ℕ},
    K.FirstGood y s r₀ → C * y ≤ Real.log s → m ≤ 10 ^ 8 * K.mainRadius k y s →
      100 * Real.log (K.mainRadius k y s) ≤ s ∧ (K.firstWidth y s : ℝ) ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧
        Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_log_mainRadius_le K k
  obtain ⟨B, hB, h₂⟩ := CorridorOrder.exists_pow_le_exp 4 4096
  have hw := K.one_le_Cw
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * K.Cw + 200 * C₁ + 16 * Real.log 10 + 8 * B := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D, hD1, fun {y s r₀ m} h hs hm => ?_⟩
  obtain ⟨hr, h₃⟩ := h₁ h
  have hy := h.one_le_y
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h.s_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h.s_pos
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s := ⟨_, rfl⟩
  rw [← hx] at hs h₃
  have hDx : D ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hs
  have hx1 : 1 ≤ x := hD1.trans hDx
  have hyx : y ≤ x := (le_mul_of_one_le_left (by linarith) hD1).trans hs
  have use : ∀ {u : ℝ}, u ≤ D → u * y ≤ x := fun hu => (mul_le_mul_of_nonneg_right hu (by linarith)).trans hs
  have h8 : x ^ 4 ≤ (s : ℝ) ^ (1 / 8 : ℝ) := by
    rw [CorridorOrder.rpow_eq_exp hs0, ← hx]
    have := h₂ (x / 8) (by linarith)
    rw [div_pow] at this
    rw [show (1 / 8 : ℝ) * x = x / 8 by ring]
    linarith
  have h9 : 200 * C₁ * (y ^ 2 * x) ≤ x ^ 3 := by
    have e₁ : 200 * C₁ * y ≤ x := use (by linarith)
    calc 200 * C₁ * (y ^ 2 * x) = 200 * C₁ * y * y * x := by ring
      _ ≤ x * x * x := by gcongr
      _ = x ^ 3 := by ring
  have h34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have e₁ : (s : ℝ) ^ (1 / 8 : ℝ) ≤ s := by
      calc (s : ℝ) ^ (1 / 8 : ℝ) ≤ (s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
        _ = s := Real.rpow_one _
    linarith
  · refine le_trans ?_ h8
    calc (K.firstWidth y s : ℝ) ≤ 2 * (K.Cw * y * x) := by rw [hx]; exact h.width_le
      _ = 2 * K.Cw * y * x := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_right (use (by linarith)) (by linarith)
      _ = x ^ 2 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  · refine le_trans ?_ h8
    have hr' : (0 : ℝ) < K.mainRadius k y s := by exact_mod_cast hr
    have h₅ : 16 * Real.log 10 ≤ x ^ 4 := by
      calc 16 * Real.log 10 ≤ x := by linarith
        _ ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    calc Real.log m ≤ Real.log (10 ^ 8 * K.mainRadius k y s) :=
          Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hm)
      _ = 8 * Real.log 10 + Real.log (K.mainRadius k y s) := by
          rw [Real.log_mul (by positivity) hr'.ne', Real.log_pow]; norm_num
      _ ≤ x ^ 4 := by linarith


theorem firstGap_ge {K : LengthConsts} {y : ℝ} {s r₀ : ℕ} (h : K.FirstGood y s r₀) :
    10 ^ 10 * s ≤ K.firstGap y s := by
  have h₁ : 1 * (1 * s) ≤ K.firstCand y s * (K.Ch * s) :=
    Nat.mul_le_mul h.one_le_cand (Nat.mul_le_mul_right _ K.one_le_Ch)
  calc 10 ^ 10 * s = 10 ^ 5 * (10 ^ 5 * (1 * (1 * s))) := by ring
    _ ≤ 10 ^ 5 * (10 ^ 5 * (K.firstCand y s * (K.Ch * s))) := by gcongr
    _ = K.firstGap y s := by unfold firstGap spacing; ring

theorem squareRadius_ge {K : LengthConsts} {k : ℕ} {y : ℝ} {s r₀ : ℕ} (h : K.FirstGood y s r₀) :
    s ≤ K.squareRadius k y s := by
  have h₁ := firstGap_ge h
  have h₂ : 1 * K.firstGap y s ≤ (squareMarks k s + 20) * K.firstGap y s := Nat.mul_le_mul_right _ (by omega)
  unfold squareRadius
  omega

/-- **The conditions for the trials and for the main ring, as numbers.** For large cells, `log s ≥ C y`,
every given multiple `C₀` of `log r` is at most `(log s)^4`, and so at most the number of trials, and it is
at most `r₁^(1/4)`. The distance of the marks of the first squares is larger than `C₀ (log s)^20`. -/
theorem exists_two_conditions (K : LengthConsts) (k : ℕ) (C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {y : ℝ} {s r₀ : ℕ}, K.FirstGood y s r₀ → C * y ≤ Real.log s →
      K.Ch * s ≤ s ^ 2 ∧ K.firstPrice y s ≤ s ∧ (K.firstWidth y s : ℝ) ≤ Real.log s ^ 4 ∧
        4 * (2 * (squareMarks k s : ℝ) + 1) ≤ Real.log s ^ (k + 1) ∧
        C₀ * Real.log (K.mainRadius k y s) ≤ Real.log s ^ 4 ∧
        C₀ * Real.log (K.mainRadius k y s) ≤ (K.squareRadius k y s : ℝ) ^ (1 / 4 : ℝ) ∧
        C₀ * Real.log s ^ 20 ≤ K.firstGap y s := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_log_mainRadius_le K k
  obtain ⟨B₁, hB₁, g₁⟩ := CorridorOrder.exists_pow_le_exp 4 256
  obtain ⟨B₂, hB₂, g₂⟩ := CorridorOrder.exists_pow_le_exp 20 C₀
  have hw := K.one_le_Cw
  have hv := K.one_le_Cv
  have hCh : (0 : ℝ) ≤ K.Ch := Nat.cast_nonneg _
  have hC₀ := abs_nonneg C₀
  have hvw : 0 ≤ 2 * K.Cv * K.Cw := by positivity
  have hk : (0 : ℝ) ≤ 8004 * 2 ^ k := by positivity
  have hCC : 0 ≤ |C₀| * C₁ := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + K.Ch + 2 * K.Cv * K.Cw + 2 * K.Cw + 8004 * 2 ^ k + |C₀| * C₁ + 4 * B₁ + B₂ :=
    ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D, hD1, fun {y s r₀} h hs => ?_⟩
  obtain ⟨hr, h₃⟩ := h₁ h
  have hy := h.one_le_y
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h.s_pos
  have hlog := h.one_le_log
  have hprice : K.firstPrice y s ≤ K.Cv * y * (2 * (K.Cw * y * Real.log s)) := by
    rw [firstPrice]
    exact mul_le_mul_of_nonneg_left h.width_le (by positivity)
  have hwidth := h.width_le
  have hmarks := squareMarks_le (k := k) hlog
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s := ⟨_, rfl⟩
  rw [← hx] at hs h₃ hlog hprice hwidth hmarks ⊢
  have hex : Real.exp x = s := by rw [hx]; exact Real.exp_log hs0
  have hDx : D ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hs
  have use : ∀ {u : ℝ}, u ≤ D → u * y ≤ x := fun hu => (mul_le_mul_of_nonneg_right hu (by linarith)).trans hs
  have hyx : y ≤ x := by have := use hD1; linarith
  have h34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hlog (by norm_num)
  have h4 : x ^ 4 ≤ Real.exp (x / 4) := by
    have := g₁ (x / 4) (by linarith)
    rw [div_pow] at this
    linarith
  have h5 : Real.exp (x / 4) ≤ s := by rw [← hex]; exact Real.exp_le_exp.mpr (by linarith)
  have h6 : C₀ * Real.log (K.mainRadius k y s) ≤ x ^ 4 := by
    have e₁ : 0 ≤ Real.log (K.mainRadius k y s) := Real.log_natCast_nonneg _
    have e₂ : |C₀| * C₁ * y ≤ x := use (by linarith)
    calc C₀ * Real.log (K.mainRadius k y s) ≤ |C₀| * Real.log (K.mainRadius k y s) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) e₁
      _ ≤ |C₀| * (C₁ * (y ^ 2 * x)) := mul_le_mul_of_nonneg_left h₃ hC₀
      _ = |C₀| * C₁ * y * y * x := by ring
      _ ≤ x * x * x := by gcongr
      _ = x ^ 3 := by ring
      _ ≤ x ^ 4 := h34
  have hxs : x ≤ s := by
    have := Real.add_one_le_exp x
    rw [hex] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, h6, ?_, ?_⟩
  · have e₁ : (K.Ch : ℝ) ≤ s := le_trans (by linarith) hxs
    have e₂ : K.Ch ≤ s := by exact_mod_cast e₁
    rw [sq]
    exact Nat.mul_le_mul_right _ e₂
  · have e₂ : 2 * K.Cv * K.Cw * y ≤ x := use (by linarith)
    calc K.firstPrice y s ≤ K.Cv * y * (2 * (K.Cw * y * x)) := hprice
      _ = 2 * K.Cv * K.Cw * y * y * x := by ring
      _ ≤ x * x * x := by gcongr
      _ = x ^ 3 := by ring
      _ ≤ s := (h34.trans h4).trans h5
  · have e₂ : 2 * K.Cw * y ≤ x := use (by linarith)
    calc (K.firstWidth y s : ℝ) ≤ 2 * (K.Cw * y * x) := hwidth
      _ = 2 * K.Cw * y * x := by ring
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hlog (by norm_num)
  · have e₁ : (1 : ℝ) ≤ (2 * x) ^ k := one_le_pow₀ (by linarith)
    calc 4 * (2 * (squareMarks k s : ℝ) + 1) ≤ 4 * (2 * (1000 * (2 * x) ^ k) + 1) := by linarith
      _ ≤ 8004 * (2 * x) ^ k := by linarith
      _ = 8004 * 2 ^ k * x ^ k := by rw [mul_pow]; ring
      _ ≤ x * x ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ (k + 1) := by ring
  · have e₁ : (s : ℝ) ≤ K.squareRadius k y s := by exact_mod_cast squareRadius_ge h
    have e₂ : Real.exp (x / 4) = (s : ℝ) ^ (1 / 4 : ℝ) := by
      rw [CorridorOrder.rpow_eq_exp hs0, ← hx]
      congr 1
      ring
    calc C₀ * Real.log (K.mainRadius k y s) ≤ Real.exp (x / 4) := h6.trans h4
      _ = (s : ℝ) ^ (1 / 4 : ℝ) := e₂
      _ ≤ _ := Real.rpow_le_rpow hs0.le e₁ (by norm_num)
  · have e₁ : (s : ℝ) ≤ K.firstGap y s := by
      have := firstGap_ge h
      exact_mod_cast (by omega : s ≤ K.firstGap y s)
    calc C₀ * x ^ 20 ≤ Real.exp x := g₂ x (by linarith)
      _ = s := hex
      _ ≤ _ := e₁

open MeshData SeamScales

/-- The inequalities between the lengths of the two rings, in a form for `omega`. The numbers are the size
`s` of the cells, the spacing `g` of the candidates, the total displacements `N₁ g` and `N g`, and the total
displacement `Nt V` of the trials. -/
theorem two_bounds {K : LengthConsts} {y : ℝ} {s r₀ : ℕ} (k : ℕ) (h : K.FirstGood y s r₀) :
    10 ^ 5 * s ≤ K.spacing s ∧ K.spacing s ≤ K.firstCand y s * K.spacing s ∧
      10 ^ 10 * (K.firstCand y s * K.spacing s) ≤
        ((trialNumber s - 1) * K.trialStep k y s + K.firstCand y s) * K.spacing s ∧
      ((trialNumber s - 1) * K.trialStep k y s + K.firstCand y s) * K.spacing s ≤
        trialNumber s * (K.trialStep k y s * K.spacing s) := by
  have h₁ : s ≤ K.Ch * s := Nat.le_mul_of_pos_left _ K.one_le_Ch
  have h₂ := one_le_squareMarks (k := k) h.one_le_log
  -- one step of the trials is much larger than the displacement of the candidates
  have h₃ : 10 ^ 10 * (K.firstCand y s * K.spacing s) ≤ K.trialStep k y s * K.spacing s := by
    calc 10 ^ 10 * (K.firstCand y s * K.spacing s) = 10 ^ 10 * (1 * K.firstCand y s) * K.spacing s := by ring
      _ ≤ 10 ^ 10 * ((squareMarks k s + 20) * K.firstCand y s) * K.spacing s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := rfl
  obtain ⟨n, hn⟩ : ∃ n, trialNumber s = n + 2 := ⟨8 + ⌈Real.log s⌉₊ ^ 4, by unfold trialNumber; omega⟩
  have h₄ : ((trialNumber s - 1) * K.trialStep k y s + K.firstCand y s) * K.spacing s =
      n * (K.trialStep k y s * K.spacing s) + K.trialStep k y s * K.spacing s +
        K.firstCand y s * K.spacing s := by
    rw [hn, show n + 2 - 1 = n + 1 from rfl]
    ring
  have h₅ : trialNumber s * (K.trialStep k y s * K.spacing s) =
      n * (K.trialStep k y s * K.spacing s) + 2 * (K.trialStep k y s * K.spacing s) := by
    rw [hn]
    ring
  rw [h₄, h₅]
  refine ⟨Nat.mul_le_mul_left _ h₁, Nat.le_mul_of_pos_left _ h.one_le_cand, ?_, ?_⟩ <;> omega

section Mesh
variable {L ρ₀ : ℕ} {G : Scales L ρ₀}

/-- **The lengths of the two rings** for the cell size `s = G.s`. The first squares have openings of radius
`w = ⌈Cw y log s⌉` and `2 k₁ + 1` marks on every face, with `k₁ = 1000 ⌈log s⌉^k`. There are
`10 + ⌈log s⌉^4` trials at every main mark. -/
def twoLengths (K : LengthConsts) (k : ℕ) (y : ℝ) (G : Scales L ρ₀) (h : K.FirstGood y G.s ρ₀)
    (hM : G.M = 10000) (hL : 100 * K.mainRadius k y G.s ≤ L) : TwoRingLengths G where
  r := K.mainRadius k y G.s
  N := (trialNumber G.s - 1) * K.trialStep k y G.s + K.firstCand y G.s
  g := K.spacing G.s
  w := K.firstWidth y G.s
  hmax := K.firstCand y G.s * K.spacing G.s
  u := K.mainGap k y G.s
  s := G.s
  D₁ := K.mainEnd k y G.s
  D := K.mainMargin k y G.s
  one_le_N := h.one_le_cand.trans (Nat.le_add_left _ _)
  one_le_w := h.one_le_width
  w_le := by have := two_bounds k h; have := h.width_le_s; omega
  range_le := h.range_le
  scale_g := by have := two_bounds k h; have := h.width_le_s; have := h.range_le; omega
  scale_u := by have := two_bounds k h; unfold mainGap; omega
  scale_cell := by
    have h1 := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at h1
    have := two_bounds k h
    unfold mainGap
    omega
  scale_D₁ := by
    have h1 : 10000 ≤ G.s ^ 6 := by
      have h2 := G.hs
      calc 10000 ≤ 1000 ^ 6 := by norm_num
        _ ≤ G.s ^ 6 := Nat.pow_le_pow_left (by omega) 6
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h1
  scale_D := Nat.mul_le_mul_right _ (by norm_num)
  scale_r := Nat.mul_le_mul_right _ (by have := G.s_pos; omega)
  scale_L := hL
  k₁ := squareMarks k G.s
  u₁ := K.firstGap y G.s
  N₁ := K.firstCand y G.s
  h₁ := K.Ch * G.s
  Nt := trialNumber G.s
  V₀ := K.trialStep k y G.s
  one_le_N₁ := h.one_le_cand
  ten_le_Nt := Nat.le_add_right _ _
  le_k₁ := one_le_squareMarks h.one_le_log
  hmax_eq := rfl
  N_eq := rfl
  w_le_h₁ := h.width_le_s.trans (Nat.le_mul_of_pos_left _ K.one_le_Ch)
  scale_g₁ := by
    have h1 := h.range_le
    have h2 := h.width_le_s
    have h3 : G.s ≤ K.Ch * G.s := Nat.le_mul_of_pos_left _ K.one_le_Ch
    unfold spacing
    omega
  scale_u₁ := le_rfl
  scale_V := trialStep_mul.ge
  scale_Nt := Nat.mul_le_mul_right _ (by norm_num)

/-- The parameters of the seams for the mesh with two rings: balls of radius `side 0`, end blocks of height
`8 side 0`, and `s^5` walls. -/
theorem exists_seamScales_two (K : LengthConsts) {k : ℕ} {y : ℝ} (h : K.FirstGood y G.s ρ₀)
    (hM : G.M = 10000) (hL : 100 * K.mainRadius k y G.s ≤ L) {A : MeshData G}
    (hA : A.toDiskLengths = (K.twoLengths k y G h hM hL).toDiskLengths) (hs : 1000 ≤ G.s) :
    ∃ t : SeamScales A, t.Tight 80000 := by
  have hp : 0 + 1 ≤ G.p := by have := A.im_lt; omega
  have e₁ : A.w = K.firstWidth y G.s := by rw [hA]; rfl
  have e₂ : A.N * A.g = ((trialNumber G.s - 1) * K.trialStep k y G.s + K.firstCand y G.s) *
      K.spacing G.s := by rw [hA]; rfl
  have e₃ : A.D₁ = A.u * G.s ^ 6 := by rw [hA]; rfl
  have b := two_bounds k h
  have hside : G.side 0 ≤ 10000 * G.s := by
    have := G.side_lt (Nat.zero_le G.p)
    rw [G.len_zero, hM] at this
    omega
  have hside₁ : 10000 * G.side 0 ≤ G.side 1 := by
    have := G.mul_side_le hp
    rwa [hM] at this
  have hρ := G.hs.trans (G.s_le_side 0)
  have hs₀ := G.s_le_side 0
  refine ⟨⟨G.side 0, 8 * G.side 0, G.s ^ 5, le_rfl, by omega, le_rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [e₁]
    have := h.width_le_s
    omega
  · rw [e₂]
    omega
  · have e₄ : G.zw = 1600 * 10000 ^ 2 * G.s := by rw [Scales.zw, hM]
    rw [e₂, e₄]
    omega
  · rw [e₃]
    have a₁ : 1 ≤ G.s ^ 5 := Nat.one_le_pow _ _ G.s_pos
    calc 100 * A.u * (G.s ^ 5 + 1) ≤ 100 * A.u * (2 * G.s ^ 5) := Nat.mul_le_mul_left _ (by omega)
      _ = A.u * (200 * G.s ^ 5) := by ring
      _ ≤ A.u * (G.s * G.s ^ 5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = A.u * G.s ^ 6 := by ring
  · change 8 * G.side 0 ≤ 80000 * G.s
    omega
  · change G.s ^ 5 ≤ 80000 * G.s ^ 5
    omega

/-- The margin of the disks contains the factor `10^16 s^7`. -/
theorem le_mainMargin {K : LengthConsts} {k : ℕ} {y : ℝ} {s r₀ : ℕ} (h : K.FirstGood y s r₀) :
    10 ^ 16 * s * s ^ 6 ≤ K.mainMargin k y s := by
  have b := two_bounds k h
  have h₁ : 10 ^ 10 * s ≤ K.mainGap k y s := by unfold mainGap; omega
  calc 10 ^ 16 * s * s ^ 6 = 10 ^ 6 * (10 ^ 10 * s * s ^ 6) := by ring
    _ ≤ 10 ^ 6 * (K.mainGap k y s * s ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
    _ = _ := rfl

end Mesh

/-- **The lengths for two rings are a family of lengths with `e = 1`**: `log r` is at most a multiple of
`y² log s`. This gives the exponent `3` in the paper. The constants `K` and the exponent `k` for the number
of marks of a first square are arbitrary. -/
theorem exists_twoRing (ρ₀ : ℕ) (K : LengthConsts) (k : ℕ) : ∃ F : LengthFamily ρ₀ 1,
    ∀ {L : ℕ} (y : ℝ) (G : Scales L ρ₀) (hy : 1 ≤ y) (hs : F.C₀ * y ≤ Real.log G.s) (hM : G.M = 10000)
      (hL : 100 * F.radius y G.s ≤ L), ∃ (hG : K.FirstGood y G.s ρ₀) (hL' : 100 * K.mainRadius k y G.s ≤ L),
        F.lengths y G hy hs hM hL = (K.twoLengths k y G hG hM hL').toDiskLengths := by
  obtain ⟨C₁, hC₁, h₁⟩ := K.exists_firstGood ρ₀
  obtain ⟨C₂, hC₂, h₂⟩ := K.exists_log_mainRadius_le k
  obtain ⟨C₃, hC₃, h₃⟩ := K.exists_mainRadius_small k
  have use : ∀ {C y z : ℝ}, 1 ≤ y → C ≤ C₁ + C₃ + 1 → (C₁ + C₃ + 1) * y ≤ z → C * y ≤ z :=
    fun hy h hz => (mul_le_mul_of_nonneg_right h (by linarith)).trans hz
  have good : ∀ (y : ℝ) (s : ℕ), 1 ≤ y → (C₁ + C₃ + 1) * y ≤ Real.log s → K.FirstGood y s ρ₀ :=
    fun y s hy hs => h₁ hy (use hy (by linarith) hs)
  refine ⟨{
    C₀ := C₁ + C₃ + 1
    one_le_C₀ := by linarith
    Cs := 80000
    radius := K.mainRadius k
    lengths := fun y G hy hs hM hL => (K.twoLengths k y G (good y G.s hy hs) hM hL).toDiskLengths
    lengths_r := fun _ _ _ _ _ _ => rfl
    le_radius := fun y s hy hs => ?_
    log_radius := ⟨C₂, hC₂, fun y s hy hs => by rw [pow_one]; exact (h₂ (good y s hy hs)).2⟩
    scales := fun {L _ b} G hy hs hM hL A hA hm => ?_ },
    fun y G hy hs hM hL => ⟨good y G.s hy hs, hL, rfl⟩⟩
  · have hG := good y s hy hs
    have h4 := le_mainMargin (k := k) hG
    have h5 : 1 ≤ s ^ 6 := Nat.one_le_pow _ _ hG.s_pos
    have h6 : 10 ^ 16 * s * 1 ≤ 10 ^ 16 * s * s ^ 6 := Nat.mul_le_mul_left _ h5
    have h7 : 1 * K.mainMargin k y s ≤ 10 ^ 6 * s * K.mainMargin k y s :=
      Nat.mul_le_mul_right _ (Nat.mul_pos (by norm_num) hG.s_pos)
    unfold mainRadius
    omega
  · have hG := good (1 + b) G.s hy hs
    obtain ⟨h5, h6, h7⟩ := h₃ hG (use hy (by linarith) hs) hm
    have hs1 := G.hs
    obtain ⟨t, ht⟩ := K.exists_seamScales_two hG hM hL hA (by omega)
    have hw : A.w = K.firstWidth (1 + b) G.s := by rw [hA]; rfl
    have hD : A.D = K.mainMargin k (1 + b) G.s := by rw [hA]; rfl
    have hr : A.r = K.mainRadius k (1 + b) G.s := by rw [hA]; rfl
    have h8 := le_mainMargin (k := k) hG
    have h9 : 1 ≤ G.s ^ 6 := Nat.one_le_pow _ _ G.s_pos
    refine ⟨⟨?_, ?_, ?_, ?_⟩, t, ht, use hy (by linarith) hs, by rw [hw]; exact h6, h7⟩
    · rw [hD, hM]
      refine le_trans ?_ h8
      calc 32 * (769 * 10000 ^ 2 * G.s) = 32 * (769 * 10000 ^ 2) * G.s * 1 := by ring
        _ ≤ 10 ^ 16 * G.s * G.s ^ 6 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) h9
    · rw [hD]
      refine le_trans ?_ h8
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) G.s_pos)
    · rw [hD, hr, mainRadius, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    · rw [hr]
      exact h5

end LengthConsts

end GibbsDepth
