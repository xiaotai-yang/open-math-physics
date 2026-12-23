import GibbsDepth.MakingRoomAux

/-!
# Lemma 25 and Section 17.4: making room, and the weak product at the new length

One change of length. The input is the common amplitude `V` through the old length `y`, a list with
`LocalCost`, an exact resolution `BranchSum k₁ y η (V Vᴴ)`, and the thermal corrections `D` up to the
new length `X`. The output is an exact resolution of `T V Vᴴ Tᴴ`, `T = thermalProd p D`, in which every
branch is a unitary frame times a list of weak gates in `PreWeakForm`, applied to a noisy product input.

* `MakingRoom.noisy_resolution` (in `MakingRoomAux`): **Lemma 25**, the noise of Eq. (418).
* `MakingRoom.exists_frame` (in `MakingRoomAux`): the unitaries of a branch are moved to the left.
* `MakingRoom.branch_weakForm`: the bounds of Eq. (422) and of Section 17.4 for one branch.
* `making_room`: the result, with the order of quantifiers of Section 17.2.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

namespace MakingRoom

/-! ### Constants and sums over the thermal lengths -/

/-- The constant `C` of `PreWeakForm`. It depends only on `C₀`. -/
def bigC (C₀ : ℝ) : ℝ := 512 * (C₀ * (C₀ + 6) ^ 2 + 1) * (C₀ + 3) + 4 * C₀ + 4

/-- The constant `c` of `PreWeakForm`. It depends only on `C₀` and `c₀`. -/
def smallc (C₀ c₀ : ℝ) : ℝ := c₀ / (16 * (4 * C₀ + 1))

/-- A geometric sum with ratio at least two is at most twice its last term. -/
theorem geom_sum_le_two_mul {M : ℕ} (hM : 2 ≤ M) (J : ℕ) :
    ∑ j ∈ range (J + 1), M ^ j ≤ 2 * M ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, pow_succ]
    have h2 : 2 * M ^ J ≤ M ^ J * M := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
    calc ∑ j ∈ range (J + 1), M ^ j + M ^ J * M ≤ 2 * M ^ J + M ^ J * M :=
          Nat.add_le_add_right ih _
      _ ≤ M ^ J * M + M ^ J * M := Nat.add_le_add_right h2 _
      _ = 2 * (M ^ J * M) := by ring

/-- The thermal lengths `M^j s` up to `W` sum to at most `2 W`. -/
theorem sum_levels_le {M s p : ℕ} (hM : 2 ≤ M) {W : ℝ} (hW : 0 ≤ W) :
    ∑ j ∈ (range p).filter (fun j => ((M ^ j * s : ℕ) : ℝ) ≤ W), ((M ^ j * s : ℕ) : ℝ) ≤ 2 * W := by
  set F := (range p).filter (fun j => ((M ^ j * s : ℕ) : ℝ) ≤ W) with hFdef
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, sum_empty]; linarith
  · set J := F.max' hF
    have hJ : J ∈ F := F.max'_mem hF
    have h1 : F ⊆ range (J + 1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (F.le_max' j hj))
    have h2 : ∑ j ∈ F, ((M ^ j * s : ℕ) : ℝ) ≤ ∑ j ∈ range (J + 1), ((M ^ j * s : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : ∑ j ∈ range (J + 1), (M ^ j * s) ≤ 2 * (M ^ J * s) := by
      rw [← sum_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (geom_sum_le_two_mul hM J)
    have h4 : ((M ^ J * s : ℕ) : ℝ) ≤ W := (mem_filter.mp hJ).2
    have h5 : ∑ j ∈ range (J + 1), ((M ^ j * s : ℕ) : ℝ) ≤ 2 * ((M ^ J * s : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h3
      push_cast at this ⊢
      exact this
    linarith

/-- Fewer than `τ` thermal lengths are below `τ`. -/
theorem card_levels_lt_le {M s p τ : ℕ} (hM : 2 ≤ M) (hs : 1 ≤ s) :
    #((range p).filter fun j => M ^ j * s < τ) ≤ τ := by
  refine (card_le_card fun j hj => ?_).trans (card_range τ).le
  rw [mem_filter] at hj
  rw [mem_range]
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ M ^ j := Nat.pow_le_pow_left hM j
  have h3 : M ^ j ≤ M ^ j * s := Nat.le_mul_of_pos_right _ hs
  omega

/-- The number of thermal stages is at most `X`. -/
theorem le_of_pow_mul_le {M s p X : ℕ} (hM : 2 ≤ M) (hs : 1 ≤ s) (h : M ^ (p - 1) * s ≤ X) :
    p ≤ X := by
  have h1 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (p - 1) ≤ M ^ (p - 1) := Nat.pow_le_pow_left hM _
  have h3 : M ^ (p - 1) ≤ M ^ (p - 1) * s := Nat.le_mul_of_pos_right _ hs
  have h4 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  omega

/-- A set of diameter `d` has at most `(2 d + 1)²` sites. -/
theorem card_le_of_diamLE {L : ℕ} [NeZero L] {S : Finset (Site L)} {d : ℕ} (hS : DiamLE S d) :
    #S ≤ (2 * d + 1) ^ 2 := by
  have h := card_nbhd_le_of_diamLE hS 0
  rw [add_zero] at h
  exact (card_le_card (subset_nbhd S 0)).trans h

/-- Facts about `X^{1/8}`, the length below which gates are short. -/
theorem rpow_eighth_facts {X : ℕ} (hX : 1 ≤ X) :
    0 < (X : ℝ) ^ (1 / 8 : ℝ) ∧ 1 ≤ (X : ℝ) ^ (1 / 8 : ℝ) ∧ (X : ℝ) ^ (1 / 8 : ℝ) ≤ X ∧
      ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 4 : ℝ) ∧
      Real.log X = 8 * Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  refine ⟨Real.rpow_pos_of_pos hX0 _, Real.one_le_rpow hX1 (by norm_num), ?_, ?_, ?_⟩
  · calc (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one _
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  · rw [Real.log_rpow hX0]
    ring

/-- `r log r` is monotone on `[1, ∞)`. -/
theorem rlogr_mono {s r : ℝ} (hs : 1 ≤ s) (hsr : s ≤ r) : s * Real.log s ≤ r * Real.log r :=
  mul_le_mul hsr (Real.log_le_log (by linarith) hsr) (Real.log_nonneg hs) (by linarith)

/-! ### The choice of the parameters -/

section Numerics

/-- The polynomial in `y` that bounds the radius of the short layers, Section 17.4. -/
theorem cone_poly_le {C k₁ y ρ P : ℕ} (h1 : 1 ≤ P) (hk : k₁ ≤ P) (hy : y ≤ P) (hky : k₁ * y ≤ P)
    (hρ : ρ ≤ P) (hC1 : 1 ≤ C) (hP : 102400 * C ^ 4 + 5778 ≤ P) :
    ((k₁ + 1) * y) * (256 * ((C * (1 + C * ((k₁ + 1) * y) + 2 * (2 * (k₁ * y))) ^ 2 + 1) *
        (C * ((k₁ + 1) * y) + 2 * (k₁ * y)))) +
      ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
      k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
        (y + 2 * (k₁ * y) + 2 * (k₁ * y))) ≤ P ^ 7 := by
  have e : (k₁ + 1) * y = k₁ * y + y := by ring
  rw [e]
  generalize k₁ * y = a at hky ⊢
  have hP1 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ h1
  have hP4 : 1 ≤ P ^ 4 := Nat.one_le_pow _ _ h1
  have hA : 1024 * (C + 1) * (C * (2 * C + 5) ^ 2 + 1) ≤ 102400 * C ^ 4 := by
    have h2 : C + 1 ≤ 2 * C := by omega
    have h3 : 2 * C + 5 ≤ 7 * C := by omega
    have h4 : C * (2 * C + 5) ^ 2 + 1 ≤ 50 * C ^ 3 := by
      have h5 : C * (2 * C + 5) ^ 2 ≤ C * (7 * C) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
      have h6 : 1 ≤ C ^ 3 := Nat.one_le_pow _ _ hC1
      nlinarith only [h5, h6]
    calc 1024 * (C + 1) * (C * (2 * C + 5) ^ 2 + 1) ≤ 1024 * (2 * C) * (50 * C ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4
      _ = 102400 * C ^ 4 := by ring
  have h34 : P ^ 3 ≤ P ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h46 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (a + y) * (256 * ((C * (1 + C * (a + y) + 2 * (2 * a)) ^ 2 + 1) * (C * (a + y) + 2 * a))) +
        ((2 * (2 * (ρ + a)) + 1) ^ 2 + 1) * (2 * (ρ + a)) +
        k₁ * (((2 * (y + 2 * a + 2 * a) + 1) ^ 2 * (2 * a + 1) ^ 2 + 1) * (y + 2 * a + 2 * a))
      ≤ (P + P) * (256 * ((C * (P + C * (P + P) + 2 * (2 * P)) ^ 2 + P ^ 2) * (C * (P + P) + 2 * P))) +
        ((2 * (2 * (P + P)) + P) ^ 2 + P ^ 2) * (2 * (P + P)) +
        P * (((2 * (P + 2 * P + 2 * P) + P) ^ 2 * (2 * P + P) ^ 2 + P ^ 4) * (P + 2 * P + 2 * P)) := by
        gcongr
    _ = 1024 * (C + 1) * (C * (2 * C + 5) ^ 2 + 1) * P ^ 4 + 328 * P ^ 3 + 5450 * P ^ 6 := by ring
    _ ≤ 102400 * C ^ 4 * P ^ 6 + 328 * P ^ 6 + 5450 * P ^ 6 := by
        gcongr
    _ = (102400 * C ^ 4 + 5778) * P ^ 6 := by ring
    _ ≤ P * P ^ 6 := Nat.mul_le_mul_right _ hP
    _ = P ^ 7 := by ring

/-- **The noise level of Lemma 25.** With `t = X^{-102} e^{-2 (2ρ + 1)² K}` the conjugated noise gates
have size at most `X^{-100}`, and the hypothesis of Lemma 24 holds if `δ ≤ e^{-y^{12 m} log X}`. -/
theorem noise_numerics {q : ℕ} [NeZero q] {m k₁ y ρ X : ℕ} {K η δ t : ℝ} (hm : 1 ≤ m)
    (hky : k₁ ≤ y) (hρ : (ρ : ℝ) ≤ (y : ℝ) ^ m) (hK : K ≤ (y : ℝ) ^ m) (hK0 : 0 ≤ K) (hη : η ≤ 1)
    (hX : 3 ≤ X) (hy : 25 * Real.log (stabilityConst q) + 330136 ≤ y)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.exp (-((y : ℝ) ^ (12 * m) * Real.log X)))
    (ht : t = (X : ℝ) ^ (-102 : ℝ) * Real.exp (-(2 * ((((2 * ρ + 1) ^ 2 : ℕ) : ℝ) * K)))) :
    0 < t ∧ t ≤ 1 / 6 ∧ δ < 1 ∧
    9 * t * Real.exp (2 * ((((2 * ρ + 1) ^ 2 : ℕ) : ℝ) * K)) ≤ (X : ℝ) ^ (-100 : ℝ) ∧
    (stabilityConst q / t ^ 2) ^ ((2 * (k₁ * y + ρ) + 1) ^ 2) *
      (2 * Real.exp (4 * ((((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ) * K +
        ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0)) * (δ / (1 - δ))) ≤
        1 / (1000 * ((max 2 ((4 * (k₁ * y + ρ) + 1) ^ 2) : ℕ) : ℝ)) := by
  set S := stabilityConst q with hS
  have hS1 : 1 ≤ S := one_le_stabilityConst q
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hy1 : (1 : ℝ) ≤ y := by linarith
  set P : ℝ := (y : ℝ) ^ (m + 1) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hy1
  have hyP : (y : ℝ) ≤ P := by
    calc (y : ℝ) = (y : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (y : ℝ) ^ (m + 1) := pow_le_pow_right₀ hy1 (by omega)
  have hymP : (y : ℝ) ^ m ≤ P := pow_le_pow_right₀ hy1 (by omega)
  have hky' : (k₁ : ℝ) ≤ y := by exact_mod_cast hky
  have hkP : (k₁ : ℝ) ≤ P := hky'.trans hyP
  have hkyP : (k₁ : ℝ) * y ≤ P := by
    calc (k₁ : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hky' (by positivity)
      _ = (y : ℝ) ^ 2 := (sq _).symm
      _ ≤ (y : ℝ) ^ (m + 1) := pow_le_pow_right₀ hy1 (by omega)
  have hρP : (ρ : ℝ) ≤ P := hρ.trans hymP
  have hKP : K ≤ P := hK.trans hymP
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hXr : (0 : ℝ) < X := by linarith
  set Lx := Real.log X with hLx
  have hLx1 : 1 ≤ Lx := by
    rw [hLx, Real.le_log_iff_exp_le hXr]
    have := Real.exp_one_lt_d9
    linarith
  set B₁ := ((((2 * ρ + 1) ^ 2 : ℕ) : ℝ) * K) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₁P : B₁ ≤ 9 * P ^ 3 := by
    have : (((2 * ρ + 1) ^ 2 : ℕ) : ℝ) ≤ (3 * P) ^ 2 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc B₁ ≤ (3 * P) ^ 2 * P := mul_le_mul this hKP hK0 (by positivity)
      _ = 9 * P ^ 3 := by ring
  -- the parameter `t`
  have ht0 : 0 < t := by rw [ht]; positivity
  have hlogt : Real.log t = -102 * Lx - 2 * B₁ := by
    rw [ht, Real.log_mul (by positivity) (by positivity), Real.log_rpow hXr, Real.log_exp]
    ring
  have hX2 : (X : ℝ) ^ (-102 : ℝ) * (X : ℝ) ^ 2 = (X : ℝ) ^ (-100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hXr]; norm_num
  have hX102 : (X : ℝ) ^ (-102 : ℝ) ≤ 1 / 9 := by
    have h1 : (X : ℝ) ^ (-102 : ℝ) * 9 ≤ (X : ℝ) ^ (-102 : ℝ) * (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hX']) (by positivity)
    have h2 : (X : ℝ) ^ (-100 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith only [h1, h2, hX2]
  have ht1 : t ≤ 1 / 6 := by
    rw [ht]
    have : Real.exp (-(2 * B₁)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc (X : ℝ) ^ (-102 : ℝ) * Real.exp (-(2 * B₁)) ≤ (X : ℝ) ^ (-102 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 / 6 := by linarith only [hX102]
  have hsize : 9 * t * Real.exp (2 * B₁) ≤ (X : ℝ) ^ (-100 : ℝ) := by
    have h1 : 9 * t * Real.exp (2 * B₁) = 9 * (X : ℝ) ^ (-102 : ℝ) := by
      rw [ht, mul_assoc 9, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1, ← hX2, mul_comm 9]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hX']) (by positivity)
  -- the noise level
  have hYL : 1 ≤ (y : ℝ) ^ (12 * m) * Lx := by
    have : 1 ≤ (y : ℝ) ^ (12 * m) := one_le_pow₀ hy1
    nlinarith only [this, hLx1]
  have hδhalf : δ ≤ 1 / 2 := by
    refine hδ.trans ?_
    have h1 : Real.exp (-((y : ℝ) ^ (12 * m) * Lx)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith only [hYL])
    have h2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith only [this]
    have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h4 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [h2]
    linarith only [h1, h3, h4]
  refine ⟨ht0, ht1, by linarith, hsize, ?_⟩
  -- Lemma 24 applies
  set sN : ℕ := (2 * (k₁ * y + ρ) + 1) ^ 2 with hsN
  set E := (((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ) * K + ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0
    with hE
  set dN : ℕ := max 2 ((4 * (k₁ * y + ρ) + 1) ^ 2) with hdN
  set L₁ := Real.log S + 204 * Lx + 4 * B₁ with hL₁
  have hst : (S / t ^ 2) ^ sN = Real.exp (sN * L₁) := by
    rw [← Real.exp_log (pow_pos (div_pos (by linarith) (pow_pos ht0 2)) sN), Real.log_pow,
      Real.log_div (by linarith) (pow_pos ht0 2).ne', Real.log_pow, hlogt]
    congr 1
    rw [hL₁]
    push_cast
    ring
  have e1 : (sN : ℝ) ≤ 25 * P ^ 2 := by
    rw [hsN]
    push_cast
    calc (2 * ((k₁ : ℝ) * y + ρ) + 1) ^ 2 ≤ (5 * P) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 25 * P ^ 2 := by ring
  have e3 : 0 ≤ L₁ := by rw [hL₁]; linarith only [hlogS, hLx1, hB₁0]
  have e4 : (sN : ℝ) * L₁ ≤ 25 * P ^ 2 * (Real.log S + 204 * Lx + 36 * P ^ 3) :=
    mul_le_mul e1 (by rw [hL₁]; linarith only [hB₁P]) e3 (by positivity)
  have e5 : E ≤ 34 * P ^ 3 := by
    rw [hE]
    have h1 : ((((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ)) ≤ 25 * P ^ 2 := e1
    have h2 : ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * P ^ 3 := by
      push_cast
      have : (2 * ((k₁ : ℝ) * y) + 1) ^ 2 ≤ (3 * P) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc (k₁ : ℝ) * (2 * (k₁ * y) + 1) ^ 2 ≤ P * (3 * P) ^ 2 :=
            mul_le_mul hkP this (by positivity) (by positivity)
        _ = 9 * P ^ 3 := by ring
    have h3 : max η 0 ≤ 1 := max_le hη zero_le_one
    have h4 : 0 ≤ max η 0 := le_max_right _ _
    have h5 : ((k₁ * (2 * (k₁ * y) + 1) ^ 2 : ℕ) : ℝ) * max η 0 ≤ 9 * P ^ 3 := by
      calc _ ≤ 9 * P ^ 3 * 1 := mul_le_mul h2 h3 h4 (by positivity)
        _ = 9 * P ^ 3 := mul_one _
    have h6 : ((((2 * (k₁ * y + ρ) + 1) ^ 2 : ℕ) : ℝ)) * K ≤ 25 * P ^ 2 * P :=
      mul_le_mul h1 hKP hK0 (by positivity)
    have h7 : 25 * P ^ 2 * P = 25 * P ^ 3 := by ring
    linarith only [h5, h6, h7]
  have e6 : Real.log (4000 * dN) ≤ 324000 * P ^ 2 := by
    have h1 : (dN : ℝ) ≤ 81 * P ^ 2 := by
      rw [hdN, Nat.cast_max]
      refine max_le (by have := one_le_pow₀ (n := 2) hP1; push_cast; linarith only [this]) ?_
      push_cast
      calc (4 * ((k₁ : ℝ) * y + ρ) + 1) ^ 2 ≤ (9 * P) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 81 * P ^ 2 := by ring
    have h2 : (0 : ℝ) < 4000 * dN := by
      have : 2 ≤ dN := le_max_left _ _
      have : (2 : ℝ) ≤ dN := by exact_mod_cast this
      linarith
    have := Real.log_le_sub_one_of_pos h2
    linarith only [this, h1]
  have hP25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP35 : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP5 : 0 ≤ P ^ 5 := by positivity
  have e7 : 25 * P ^ 2 * (Real.log S + 204 * Lx + 36 * P ^ 3) + 4 * (34 * P ^ 3) + 324000 * P ^ 2 ≤
      P ^ 5 * Lx * (25 * Real.log S + 330136) := by
    have ha : P ^ 2 * Real.log S ≤ P ^ 5 * Lx * Real.log S :=
      mul_le_mul_of_nonneg_right (hP25.trans (le_mul_of_one_le_right hP5 hLx1)) hlogS
    have hb : P ^ 2 * Lx ≤ P ^ 5 * Lx := mul_le_mul_of_nonneg_right hP25 (by linarith)
    have hc : P ^ 5 ≤ P ^ 5 * Lx := le_mul_of_one_le_right hP5 hLx1
    have hd : P ^ 3 ≤ P ^ 5 * Lx := hP35.trans hc
    have he : P ^ 2 ≤ P ^ 5 * Lx := hP25.trans hc
    have hf : P ^ 2 * P ^ 3 = P ^ 5 := by ring
    nlinarith only [ha, hb, hc, hd, he, hf]
  have e8 : P ^ 5 * Lx * (25 * Real.log S + 330136) ≤ (y : ℝ) ^ (12 * m) * Lx := by
    have h1 : P ^ 5 * Lx * (25 * Real.log S + 330136) ≤ P ^ 5 * Lx * P :=
      mul_le_mul_of_nonneg_left (hy.trans hyP) (by positivity)
    have h2 : P ^ 6 ≤ (y : ℝ) ^ (12 * m) := by
      rw [hP, ← pow_mul]; exact pow_le_pow_right₀ hy1 (by omega)
    have h3 : P ^ 5 * Lx * P = P ^ 6 * Lx := by ring
    have h4 : P ^ 6 * Lx ≤ (y : ℝ) ^ (12 * m) * Lx := mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith only [h1, h3, h4]
  have hΛ : (sN : ℝ) * L₁ + 4 * E + Real.log (4000 * dN) ≤ (y : ℝ) ^ (12 * m) * Lx := by
    linarith only [e4, e5, e6, e7, e8]
  -- conclusion
  have hδ2 : δ / (1 - δ) ≤ 2 * Real.exp (-((y : ℝ) ^ (12 * m) * Lx)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hδ, hδhalf, hδ0]
  have hpos : (0 : ℝ) < 4000 * dN := by
    have : 2 ≤ dN := le_max_left _ _
    have : (2 : ℝ) ≤ dN := by exact_mod_cast this
    linarith
  rw [hst]
  calc Real.exp (sN * L₁) * (2 * Real.exp (4 * E) * (δ / (1 - δ)))
      ≤ Real.exp (sN * L₁) * (2 * Real.exp (4 * E) * (2 * Real.exp (-((y : ℝ) ^ (12 * m) * Lx)))) := by
        gcongr
    _ = 4 * Real.exp (sN * L₁ + 4 * E + -((y : ℝ) ^ (12 * m) * Lx)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 4 * Real.exp (-Real.log (4000 * dN)) := by
        gcongr
        linarith only [hΛ]
    _ = 1 / (1000 * dN) := by
        rw [Real.exp_neg, Real.exp_log hpos]
        field_simp
        ring

/-- The noise level can be as large as `e^{-X^{1/20}}`. -/
theorem pow_log_le_rpow {m y X : ℕ} (hy : 1 ≤ y) (hX : y ^ (480 * m) ≤ X)
    (hX' : (80 : ℝ) ^ 80 ≤ X) :
    (y : ℝ) ^ (((12 * m : ℕ) : ℝ)) * Real.log X ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX'
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  rw [Real.rpow_natCast]
  have h1 : (y : ℝ) ^ (12 * m) ≤ (X : ℝ) ^ (1 / 40 : ℝ) := by
    have h2 : ((y : ℝ) ^ (480 * m)) ^ (1 / 40 : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
    have h3 : ((y : ℝ) ^ (480 * m)) ^ (1 / 40 : ℝ) = (y : ℝ) ^ (12 * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [← h3]
    exact h2
  have h4 : Real.log X ≤ (X : ℝ) ^ (1 / 80 : ℝ) / (1 / 80) :=
    Real.log_le_rpow_div hX0.le (by norm_num)
  have h5 : (80 : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) := by
    have h6 := Real.rpow_le_rpow (by positivity) hX' (by norm_num : (0 : ℝ) ≤ 1 / 80)
    have h7 : ((80 : ℝ) ^ 80) ^ (1 / 80 : ℝ) = 80 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h7] at h6
  have h8 : Real.log X ≤ (X : ℝ) ^ (1 / 80 : ℝ) * (X : ℝ) ^ (1 / 80 : ℝ) := by
    have h9 : (X : ℝ) ^ (1 / 80 : ℝ) / (1 / 80) = 80 * (X : ℝ) ^ (1 / 80 : ℝ) := by ring
    rw [h9] at h4
    have h10 : 0 ≤ (X : ℝ) ^ (1 / 80 : ℝ) := by positivity
    nlinarith only [h4, h5, h10]
  have h11 : (X : ℝ) ^ (1 / 20 : ℝ) =
      (X : ℝ) ^ (1 / 40 : ℝ) * ((X : ℝ) ^ (1 / 80 : ℝ) * (X : ℝ) ^ (1 / 80 : ℝ)) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
    norm_num
  rw [h11]
  exact mul_le_mul h1 h8 (Real.log_nonneg (by linarith)) (by positivity)

end Numerics

/-! ### One branch -/

/-- A frame of radius `ρ` is also a frame of any larger radius, e.g. `2 k₁ y`. -/
theorem isFramed_mono {L : ℕ} [NeZero L] {q ρ ρ' : ℕ} (h : ρ ≤ ρ') {e g : Gate (Site L) q}
    (he : IsFramed ρ e g) : IsFramed ρ' e g := by
  obtain ⟨us, hu, hc, h1, h2⟩ := he
  exact ⟨us, hu, fun Z => (hc Z).trans (nbhd_mono Subset.rfl h), h1, h2⟩

section Branch
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- `C ≥ 4 C₀ + 4`. -/
theorem one_le_bigC_aux {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    4 * C₀ + 4 ≤ bigC C₀ ∧ 0 ≤ 512 * (C₀ * (C₀ + 6) ^ 2 + 1) * (C₀ + 3) := by
  have h1 : 0 ≤ C₀ * (C₀ + 6) ^ 2 + 1 := by nlinarith [sq_nonneg (C₀ + 6)]
  have h2 : 0 ≤ 512 * (C₀ * (C₀ + 6) ^ 2 + 1) * (C₀ + 3) := by
    have : 0 ≤ C₀ + 3 := by linarith
    positivity
  exact ⟨by rw [bigC]; linarith, h2⟩

/-- The bounds of `PreWeakForm` for one weak gate, and the alternative of the conclusion: the gate is
short, with at most `X^{1/4}` sites, or a thermal gate at stage `j` in the frame of the unitaries. -/
def GateOK (C c : ℝ) (X M s p k₁ y : ℕ) (D : ℕ → List (List (Gate (Site L) q))) (e : WGate L q) :
    Prop :=
  1 ≤ e.len ∧ (e.len : ℝ) ≤ X ∧ (∀ x ∈ e.gate.supp, (Site.dist e.center x : ℝ) ≤ C * e.len) ∧
    ((e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) → e.gate.size ≤ (X : ℝ) ^ (-100 : ℝ)) ∧
    ((X : ℝ) ^ (1 / 8 : ℝ) ≤ e.len → e.gate.size ≤ Real.exp (-c * e.len * Real.log X)) ∧
    (((e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) ∧ (#e.gate.supp : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ)) ∨
      ∃ j < p, ∃ g ∈ (D j).flatten, IsFramed (k₁ * y) e.gate g ∧ (X : ℝ) ^ (1 / 8 : ℝ) ≤ e.len ∧
        M ^ j * s ≤ e.len ∧ (e.len : ℝ) ≤ C * ((M ^ j * s : ℕ) : ℝ))

/-- A short gate: its length is `⌊X^{1/8} / 2⌋`. -/
theorem gateOK_short {C c : ℝ} (hC : 2 ≤ C) {X M s p k₁ y : ℕ} (hX1 : 1 ≤ X)
    (hY4 : 4 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) {D : ℕ → List (List (Gate (Site L) q))} {e : WGate L q}
    {d : ℕ} (hlen : e.len = ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) (hcen : e.center = centerOf e.gate.supp)
    (hd : DiamLE e.gate.supp d) (hdY : (d : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hcard : (#e.gate.supp : ℝ) ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2)
    (hsz : e.gate.size ≤ (X : ℝ) ^ (-100 : ℝ)) : GateOK C c X M s p k₁ y D e := by
  obtain ⟨hY0, hY1, hYX, hY2, -⟩ := rpow_eighth_facts hX1
  set Y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hYdef
  have hℓs1 : (⌊Y / 2⌋₊ : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith)
  have hℓs2 : Y / 2 < ⌊Y / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have hℓs3 : 1 ≤ ⌊Y / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hℓs3' : (1 : ℝ) ≤ ⌊Y / 2⌋₊ := by exact_mod_cast hℓs3
  have hℓsY : (⌊Y / 2⌋₊ : ℝ) < Y := by linarith
  rw [GateOK, hlen]
  refine ⟨hℓs3, by linarith, fun x hx => ?_, fun _ => hsz, fun h => absurd h (not_le.mpr hℓsY),
    Or.inl ⟨hℓsY, by rw [← hY2]; exact hcard⟩⟩
  rw [hcen]
  have h1 : (Site.dist (centerOf e.gate.supp) x : ℝ) ≤ d := by
    exact_mod_cast dist_centerOf_le hd hx
  have h2 : (0 : ℝ) ≤ ⌊Y / 2⌋₊ := Nat.cast_nonneg _
  nlinarith only [h1, hdY, hℓs2, hℓs3', hC, h2]

/-- A conjugated thermal gate at stage `j`. It is short if `4 C₀ M^j s ≤ X^{1/8}`. -/
theorem gateOK_thermal {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) {X M s p k₁ y : ℕ} (hX1 : 1 ≤ X)
    (hY4 : 4 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) (hY8 : (4 * C₀) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hτ : 4 * C₀ * (((k₁ + 1) * y : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hsh : ((3 + 2 * (k₁ * y) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 4)
    {D : ℕ → List (List (Gate (Site L) q))} {e : WGate L q} {j : ℕ} (hj : j < p)
    {g : Gate (Site L) q} (hg : g ∈ (D j).flatten) (hfr : IsFramed (k₁ * y) e.gate g)
    (hsz : e.gate.size = g.size) (hsupp : e.gate.supp ⊆ nbhd g.supp (k₁ * y))
    (hcen : e.center = centerOf e.gate.supp)
    (hlen : e.len = if (X : ℝ) ^ (1 / 8 : ℝ) < 4 * C₀ * ((M ^ j * s : ℕ) : ℝ) then
      max (M ^ j * s) ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊ else ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊)
    (hr1 : 1 ≤ M ^ j * s) (hrX : M ^ j * s ≤ X)
    (hgd : DiamLE g.supp ⌈C₀ * ((M ^ j * s : ℕ) : ℝ)⌉₊)
    (hgsz : g.size ≤ Real.exp (-c₀ * (((M ^ j * s : ℕ) : ℝ) * Real.log ((M ^ j * s : ℕ) : ℝ))))
    (hgsz' : g.size ≤ (X : ℝ) ^ (-100 : ℝ)) :
    GateOK (bigC C₀) (smallc C₀ c₀) X M s p k₁ y D e := by
  obtain ⟨hY0, hY1, hYX, hY2, hlogX⟩ := rpow_eighth_facts hX1
  obtain ⟨hC1, -⟩ := one_le_bigC_aux hC₀
  set Y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hYdef
  set r : ℕ := M ^ j * s with hrdef
  set C := bigC C₀ with hCdef
  set c := smallc C₀ c₀ with hcdef
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hC₀0 : 0 < C₀ := by linarith
  have hdT1 : (⌈C₀ * (r : ℝ)⌉₊ : ℝ) ≤ C₀ * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hdiam : DiamLE e.gate.supp (⌈C₀ * (r : ℝ)⌉₊ + 2 * (k₁ * y)) :=
    GateCalculus.diamLE_mono (hgd.nbhd _) hsupp le_rfl
  by_cases hlong : Y < 4 * C₀ * (r : ℝ)
  · rw [if_pos hlong] at hlen
    have hτr : (((k₁ + 1) * y : ℕ) : ℝ) < r := by
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 4 * C₀)
      linarith
    have hky : ((k₁ * y : ℕ) : ℝ) ≤ r := by
      have : ((k₁ * y : ℕ) : ℝ) ≤ (((k₁ + 1) * y : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right y (Nat.le_succ k₁)
      linarith
    have hceil : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0.le
    have hlen1 : (r : ℝ) ≤ e.len := by rw [hlen]; exact_mod_cast le_max_left _ _
    have hlen2 : Y ≤ e.len := by
      rw [hlen]; exact (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right _ _)
    have hlen3 : (e.len : ℝ) ≤ (4 * C₀ + 1) * r := by
      rw [hlen]
      push_cast
      refine max_le (by nlinarith) (by nlinarith)
    have hsize : e.gate.size ≤ Real.exp (-c₀ * (r * Real.log r)) := by rw [hsz]; exact hgsz
    rw [GateOK]
    refine ⟨by rw [hlen]; exact le_max_of_le_left hr1, ?_, fun x hx => ?_, fun h => ?_,
      fun _ => ?_, Or.inr ⟨j, hj, g, hg, hfr, hlen2, by exact_mod_cast hlen1, by nlinarith⟩⟩
    · rw [hlen]
      exact_mod_cast max_le hrX (Nat.ceil_le.mpr hYX)
    · rw [hcen]
      have h1 : (Site.dist (centerOf e.gate.supp) x : ℝ) ≤ (⌈C₀ * (r : ℝ)⌉₊ + 2 * (k₁ * y) : ℕ) := by
        exact_mod_cast dist_centerOf_le hdiam hx
      push_cast at h1 hky
      have h3 : 0 ≤ (e.len : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, hky, hdT1, hlen1, hC1, hr1', h3, hC₀]
    · exact absurd h (not_lt.mpr hlen2)
    · refine hsize.trans (Real.exp_le_exp.mpr ?_)
      -- `c len log X ≤ c₀ r log r`
      have hrY : Y ≤ (r : ℝ) ^ 2 := by
        have h1 : Y * Y ≤ (4 * C₀ * r) * (4 * C₀ * r) := mul_self_le_mul_self hY0.le hlong.le
        have h2 : (4 * C₀) ^ 2 * Y ≤ Y * Y := mul_le_mul_of_nonneg_right hY8 hY0.le
        have h3 : (4 * C₀) ^ 2 * Y ≤ (4 * C₀) ^ 2 * r ^ 2 := by linarith only [h1, h2]
        exact le_of_mul_le_mul_left h3 (by positivity)
      have hlogr : Real.log Y ≤ 2 * Real.log r := by
        rw [← Real.log_rpow (by linarith) 2]
        refine Real.log_le_log hY0 ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hrY
      have hc : c * (4 * C₀ + 1) * 16 = c₀ := by
        have h4 : (16 * (4 * C₀ + 1)) ≠ 0 := by positivity
        rw [hcdef, smallc, mul_assoc, mul_comm (4 * C₀ + 1), div_mul_cancel₀ _ h4]
      have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg hr1'
      have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY1
      have hc0 : 0 ≤ c := by rw [hcdef, smallc]; positivity
      have h5 : c * e.len * Real.log X ≤ c * ((4 * C₀ + 1) * r) * (8 * Real.log Y) := by
        rw [hlogX]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlen3 hc0) le_rfl (by positivity)
          (by positivity)
      have h6 : c * ((4 * C₀ + 1) * r) * (8 * Real.log Y) ≤ c₀ * (r * Real.log r) := by
        rw [← hc]
        have h7 : 0 ≤ c * (4 * C₀ + 1) * r := by positivity
        nlinarith only [h7, hlogr]
      nlinarith only [h5, h6]
  · rw [if_neg hlong] at hlen
    push Not at hlong
    refine gateOK_short (by linarith) hX1 hY4 hlen hcen hdiam ?_ ?_ (by rw [hsz]; exact hgsz')
    · push_cast at hsh ⊢
      nlinarith only [hsh, hdT1, hlong, hC₀]
    · have h1 := card_nbhd_le_of_diamLE hgd (k₁ * y)
      have h2 : (#e.gate.supp : ℝ) ≤ ((2 * (⌈C₀ * (r : ℝ)⌉₊ + k₁ * y) + 1) ^ 2 : ℕ) := by
        exact_mod_cast (card_le_card hsupp).trans h1
      push_cast at h2 hsh
      have h4 : 0 ≤ 2 * ((⌈C₀ * (r : ℝ)⌉₊ : ℝ) + k₁ * y) + 1 := by positivity
      have h5 : 2 * ((⌈C₀ * (r : ℝ)⌉₊ : ℝ) + k₁ * y) + 1 ≤ Y := by
        nlinarith only [hsh, hdT1, hlong, hC₀]
      nlinarith only [h2, h4, h5]
/-- **The radius of the thermal layers up to length `w`.** A stage `M^j s ≥ (k₁ + 1) y` has a bounded
number of disjoint layers of diameter `O(M^j s)`, and these sum geometrically. The stages below
`(k₁ + 1) y` contribute a quantity that does not depend on `X`. -/
theorem thermal_cone_sum_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {M s p k₁ y w : ℕ} (hM : 2 ≤ M) (hs1 : 1 ≤ s)
    {Y : ℝ} (hY0 : 0 ≤ Y) {len : ℕ → ℕ} (hlen : ∀ j < p, len j ≤ 256) {lenT dT degT : ℕ → ℕ}
    (hlenT : ∀ j, lenT j = if Y < 4 * C₀ * ((M ^ j * s : ℕ) : ℝ) then
      max (M ^ j * s) ⌈Y⌉₊ else ⌊Y / 2⌋₊)
    (hdT : ∀ j, dT j = ⌈C₀ * ((M ^ j * s : ℕ) : ℝ)⌉₊)
    (hdegT : ∀ j, degT j =
      ⌊C₀ * (1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / ((M ^ j * s : ℕ) : ℝ)) ^ 2⌋₊) :
    ((∑ j ∈ range p, len j * ((degT j + 1) * if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) : ℕ) : ℝ)
      ≤ (((k₁ + 1) * y * (256 * ((⌈C₀⌉₊ * (1 + ⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (2 * (k₁ * y))) ^ 2 + 1) *
        (⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (k₁ * y)))) : ℕ) : ℝ) +
        512 * (C₀ * (C₀ + 6) ^ 2 + 1) * (C₀ + 3) * max Y w := by
  set τ := (k₁ + 1) * y with hτdef
  set C₀' := ⌈C₀⌉₊ with hC₀'
  set qvs : ℕ := 256 * ((C₀' * (1 + C₀' * τ + 2 * (2 * (k₁ * y))) ^ 2 + 1) *
    (C₀' * τ + 2 * (k₁ * y))) with hqvs
  set W := max Y (w : ℝ) with hW
  set Dab := C₀ * (C₀ + 6) ^ 2 + 1 with hDab
  have hW0 : 0 ≤ W := le_max_of_le_left hY0
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hC₀1 : (C₀ : ℝ) ≤ C₀' := Nat.le_ceil C₀
  have hDab0 : 0 ≤ Dab := by positivity
  have hterm : ∀ j ∈ range p,
      ((len j * ((degT j + 1) * if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) : ℕ) : ℝ) ≤
        (if M ^ j * s < τ then (qvs : ℝ) else 0) +
          256 * Dab * (C₀ + 3) * (if ((M ^ j * s : ℕ) : ℝ) ≤ W then ((M ^ j * s : ℕ) : ℝ) else 0) := by
    intro j hj
    have hj' := mem_range.mp hj
    have hr1 : 1 ≤ M ^ j * s :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    set r := M ^ j * s with hr
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hite0 : (0 : ℝ) ≤ (if (r : ℝ) ≤ W then (r : ℝ) else 0) := by
      split_ifs <;> positivity
    have hsecond : 0 ≤ 256 * Dab * (C₀ + 3) * (if (r : ℝ) ≤ W then (r : ℝ) else 0) := by
      have : 0 ≤ C₀ + 3 := by linarith
      positivity
    have hdT1 : (dT j : ℝ) ≤ C₀ * r + 1 := by
      rw [hdT]; exact (Nat.ceil_lt_add_one (by positivity)).le
    by_cases hv : r < τ
    · rw [if_pos hv]
      have h1 : dT j ≤ C₀' * τ := by
        rw [hdT, Nat.ceil_le]
        have e : ((M ^ j * s : ℕ) : ℝ) = (r : ℝ) := rfl
        rw [e]
        calc C₀ * (r : ℝ) ≤ C₀' * r := mul_le_mul_of_nonneg_right hC₀1 (Nat.cast_nonneg _)
          _ ≤ C₀' * τ := mul_le_mul_of_nonneg_left (by exact_mod_cast hv.le) (Nat.cast_nonneg _)
          _ = ((C₀' * τ : ℕ) : ℝ) := by push_cast; ring
      have h2 : degT j ≤ C₀' * (1 + C₀' * τ + 2 * (2 * (k₁ * y))) ^ 2 := by
        have h3 : ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r ≤ ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hr1'
        have h4 : ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) ≤ ((C₀' * τ + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right h1 _
        have h5 : 0 ≤ ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r := by positivity
        have h6 : (degT j : ℝ) ≤ C₀' * (1 + ((C₀' * τ + 2 * (2 * (k₁ * y)) : ℕ) : ℝ)) ^ 2 := by
          rw [hdegT]
          refine (Nat.floor_le (by positivity)).trans ?_
          have h7 : 1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r ≤
              1 + ((C₀' * τ + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) := by linarith
          have h8 : (1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r) ^ 2 ≤
              (1 + ((C₀' * τ + 2 * (2 * (k₁ * y)) : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h7 2
          exact mul_le_mul hC₀1 h8 (by positivity) (Nat.cast_nonneg _)
        have h9 : (degT j : ℝ) ≤ ((C₀' * (1 + C₀' * τ + 2 * (2 * (k₁ * y))) ^ 2 : ℕ) : ℝ) := by
          refine h6.trans (le_of_eq ?_)
          push_cast
          ring
        exact_mod_cast h9
      have h10 : (if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) ≤ C₀' * τ + 2 * (k₁ * y) := by
        split_ifs
        · exact Nat.add_le_add_right h1 _
        · exact Nat.zero_le _
      have h11 : len j * ((degT j + 1) * if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) ≤ qvs :=
        Nat.mul_le_mul (hlen j hj') (Nat.mul_le_mul (Nat.add_le_add_right h2 1) h10)
      have h12 := (Nat.cast_le (α := ℝ)).mpr h11
      linarith
    · rw [if_neg hv]
      push Not at hv
      have hkyr : ((k₁ * y : ℕ) : ℝ) ≤ r := by
        have : k₁ * y ≤ τ := Nat.mul_le_mul_right y (Nat.le_succ k₁)
        exact_mod_cast this.trans hv
      push_cast at hkyr
      have h1 : (degT j : ℝ) + 1 ≤ Dab := by
        have h2 : ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r ≤ C₀ + 5 := by
          rw [div_le_iff₀ (by linarith)]
          push_cast
          nlinarith only [hdT1, hkyr, hr1']
        have h3 : (degT j : ℝ) ≤ C₀ * (C₀ + 6) ^ 2 := by
          rw [hdegT]
          refine (Nat.floor_le (by positivity)).trans ?_
          have h4 : (1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / r) ^ 2 ≤ (C₀ + 6) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          exact mul_le_mul_of_nonneg_left h4 hC₀0
        rw [hDab]; linarith
      have h2 : ((if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0 : ℕ) : ℝ) ≤
          (C₀ + 3) * (if (r : ℝ) ≤ W then (r : ℝ) else 0) := by
        by_cases hle : lenT j ≤ w
        · have hrW : (r : ℝ) ≤ W := by
            rw [hlenT] at hle
            split_ifs at hle with hlong
            · have : r ≤ w := le_trans (le_max_left _ _) hle
              exact (Nat.cast_le.mpr this).trans (le_max_right _ _)
            · push Not at hlong
              have : (r : ℝ) ≤ 4 * C₀ * r := by nlinarith only [hC₀, hr1']
              exact (this.trans hlong).trans (le_max_left _ _)
          rw [if_pos hle, if_pos hrW]
          push_cast
          nlinarith only [hdT1, hkyr, hr1']
        · rw [if_neg hle, Nat.cast_zero]
          have : 0 ≤ C₀ + 3 := by linarith
          positivity
      have h3 : (len j : ℝ) ≤ 256 := by exact_mod_cast hlen j hj'
      have h4 : (0 : ℝ) ≤ ((if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0 : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have h5 : ((len j * ((degT j + 1) * if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) : ℕ) : ℝ) ≤
          256 * (Dab * ((C₀ + 3) * (if (r : ℝ) ≤ W then (r : ℝ) else 0))) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul h3 (mul_le_mul h1 h2 h4 hDab0) (by positivity) (by norm_num)
      linarith
  rw [Nat.cast_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter]
  have h1 : (#((range p).filter fun j => M ^ j * s < τ) : ℝ) ≤ τ := by
    exact_mod_cast card_levels_lt_le hM hs1
  have h2 := sum_levels_le (M := M) (s := s) (p := p) hM hW0
  have h3 : 0 ≤ 256 * Dab * (C₀ + 3) := by
    have : 0 ≤ C₀ + 3 := by linarith
    positivity
  have h4 : (#((range p).filter fun j => M ^ j * s < τ) : ℝ) * qvs ≤ (τ : ℝ) * qvs :=
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h2 h3
  rw [Nat.cast_mul τ qvs]
  linarith only [h4, h5]

/-- **At most `X⁴` gates near a set of diameter `1000 ⌈C⌉² X`**: `O(X³)` thermal gates, `O(X²)` noise
gates and weak changes of the branch. -/
theorem count_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {Cc X k₁ y ρ p : ℕ} (hX1 : 1 ≤ X) (hp : p ≤ X)
    (hky : k₁ * y ≤ X) (hρ : ρ + k₁ * y ≤ X) (hk2 : k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ X)
    (hcnt : (C₀ + 2) * ((2000 * Cc ^ 2 + 3 : ℕ) : ℝ) ^ 2 ≤ X) {f : ℕ → ℕ}
    (hf : ∀ j < p, (f j : ℝ) ≤ C₀ * (1 + ((1000 * Cc ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ)) ^ 2)
    {A1 A2 N : ℕ} (hA1 : A1 ≤ (2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1) ^ 2)
    (hA2 : A2 ≤ (2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1) ^ 2)
    (hN : N ≤ ∑ j ∈ range p, f j + A1 + k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2)) : N ≤ X ^ 4 := by
  set K2 : ℕ := 2000 * Cc ^ 2 + 3 with hK2
  have hc1 : 1000 * Cc ^ 2 + 3 ≤ K2 := by rw [hK2]; nlinarith only [Nat.zero_le (Cc ^ 2)]
  have hb1 : 1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y)) ≤ K2 * X := by
    calc 1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y)) ≤ X + (1000 * Cc ^ 2 * X + 2 * X) :=
          Nat.add_le_add hX1 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hky) _)
      _ = (1000 * Cc ^ 2 + 3) * X := by ring
      _ ≤ K2 * X := Nat.mul_le_mul_right _ hc1
  have hb2 : 2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1 ≤ K2 * X := by
    calc 2 * (1000 * Cc ^ 2 * X + (ρ + k₁ * y)) + 1 ≤ 2 * (1000 * Cc ^ 2 * X + X) + X :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hρ _)) hX1
      _ = (2000 * Cc ^ 2 + 3) * X := by ring
  have hb3 : 2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1 ≤ K2 * X := by
    calc 2 * (1000 * Cc ^ 2 * X + k₁ * y) + 1 ≤ 2 * (1000 * Cc ^ 2 * X + X) + X :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hky _)) hX1
      _ = (2000 * Cc ^ 2 + 3) * X := by ring
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hK0 : (0 : ℝ) ≤ K2 := Nat.cast_nonneg _
  -- the three groups of gates
  have h1 : ((∑ j ∈ range p, f j : ℕ) : ℝ) ≤ X * (C₀ * ((K2 : ℝ) * X) ^ 2) := by
    rw [Nat.cast_sum]
    have h2 : ∀ j ∈ range p, (f j : ℝ) ≤ C₀ * ((K2 : ℝ) * X) ^ 2 := fun j hj => by
      refine (hf j (mem_range.mp hj)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : (((1 + (1000 * Cc ^ 2 * X + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ ((K2 * X : ℕ) : ℝ) :=
        Nat.cast_le.mpr hb1
      push_cast at this ⊢
      exact pow_le_pow_left₀ (by positivity) this 2
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have h3 : (A1 : ℝ) ≤ ((K2 : ℝ) * X) ^ 2 := by
    have : A1 ≤ (K2 * X) ^ 2 := hA1.trans (Nat.pow_le_pow_left hb2 2)
    exact_mod_cast this
  have h4 : ((k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) : ℕ) : ℝ) ≤ X * ((K2 : ℝ) * X) ^ 2 := by
    have : k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) ≤ X * (K2 * X) ^ 2 := by
      calc k₁ * (A2 * (2 * (k₁ * y) + 1) ^ 2) = (k₁ * (2 * (k₁ * y) + 1) ^ 2) * A2 := by ring
        _ ≤ X * (K2 * X) ^ 2 := Nat.mul_le_mul hk2 (hA2.trans (Nat.pow_le_pow_left hb3 2))
    exact_mod_cast this
  have h5 : (N : ℝ) ≤ X * (C₀ * ((K2 : ℝ) * X) ^ 2) + ((K2 : ℝ) * X) ^ 2 + X * ((K2 : ℝ) * X) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hN
    rw [Nat.cast_add, Nat.cast_add] at this
    linarith
  have h6 : ((K2 : ℝ) * X) ^ 2 ≤ X * ((K2 : ℝ) * X) ^ 2 :=
    le_mul_of_one_le_left (by positivity) hX1'
  have h7 : (C₀ + 2) * (K2 : ℝ) ^ 2 * (X : ℝ) ^ 3 ≤ (X : ℝ) * (X : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hcnt (by positivity)
  have h8 : (N : ℝ) ≤ (X : ℝ) ^ 4 := by nlinarith only [h5, h6, h7]
  exact_mod_cast h8

/-- **Section 17.4 for one branch.** Put the thermal corrections `T` and the noise gates at the output
and move the unitaries of the branch to the left. The remaining weak gates satisfy the bounds of
`PreWeakForm`: Eq. (422) for the sizes, cones of radius `C max (X^{1/8}, w)` for the gates up to length
`w`, and at most `X⁴` gates near any set of diameter `100 ⌈C⌉ X`. Short gates have at most `X^{1/4}`
sites, and the others are thermal gates in the frame of the unitaries. -/
theorem branch_weakForm {C₀ c₀ : ℝ} {M : ℕ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) (hM : 2 ≤ M)
    {k₁ y ρ s p X : ℕ} {η : ℝ} {G : List (List (Gate (Site L) q))} (hG : IsBranch k₁ y η G)
    {n : Site L → Gate (Site L) q} (hn : ∀ x, (n x).supp ⊆ nbhd {x} ρ)
    (hnc : ∀ x x', x ≠ x' → Commute (n x).op (n x').op)
    (hns : ∀ x, (n x).size ≤ (X : ℝ) ^ (-100 : ℝ))
    {D : ℕ → List (List (Gate (Site L) q))} (hD : ThermalLayers C₀ c₀ M s p D)
    (hs1 : 1 ≤ s) (hpX : M ^ (p - 1) * s ≤ X) (hη : η ≤ (X : ℝ) ^ (-110 : ℝ))
    (hsX : Real.exp (-c₀ * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ))
    (hY4 : 4 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) (hY8 : (4 * C₀) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hτ : 4 * C₀ * (((k₁ + 1) * y : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hsh : ((3 + 2 * (k₁ * y) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 4)
    (hnz : ((2 * (ρ + k₁ * y) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hbr : ((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) / 2)
    (hcone : ((((k₁ + 1) * y) * (256 * ((⌈C₀⌉₊ * (1 + ⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (2 * (k₁ * y))) ^ 2
        + 1) * (⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (k₁ * y)))) +
        ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
        k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
          (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hcnt : (C₀ + 2) * ((2000 * ⌈bigC C₀⌉₊ ^ 2 + 3 : ℕ) : ℝ) ^ 2 ≤ X)
    (hcnt2 : k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ X) :
    ∃ (us : List (List (Gate (Site L) q))) (l : List (WGate L q)),
      Layered k₁ y us ∧ (∀ g ∈ us.flatten, g.IsUnitary) ∧
      thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map n) * gprod G.flatten) =
        gprod us.flatten * wprod l ∧
      PreWeakForm (bigC C₀) (smallc C₀ c₀) X l ∧
      ∀ e ∈ l, ((e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) ∧ (#e.gate.supp : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ)) ∨
        ∃ j < p, ∃ g ∈ (D j).flatten, IsFramed (k₁ * y) e.gate g ∧
          (X : ℝ) ^ (1 / 8 : ℝ) ≤ e.len ∧ M ^ j * s ≤ e.len ∧
          (e.len : ℝ) ≤ bigC C₀ * ((M ^ j * s : ℕ) : ℝ) := by
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))) hpX
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX110 : (X : ℝ) ^ (-110 : ℝ) ≤ (X : ℝ) ^ (-100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1' (by norm_num)
  obtain ⟨hC1, hC2⟩ := one_le_bigC_aux hC₀
  -- the lengths, diameters and overlaps at the thermal stages
  obtain ⟨lenT, hlenT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j =
      if (X : ℝ) ^ (1 / 8 : ℝ) < 4 * C₀ * ((M ^ j * s : ℕ) : ℝ) then
        max (M ^ j * s) ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊ else ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j = ⌈C₀ * ((M ^ j * s : ℕ) : ℝ)⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨degT, hdegT⟩ : ∃ f : ℕ → ℕ, ∀ j, f j =
      ⌊C₀ * (1 + ((dT j + 2 * (2 * (k₁ * y)) : ℕ) : ℝ) / ((M ^ j * s : ℕ) : ℝ)) ^ 2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hDdiam : ∀ j < p, ∀ g ∈ (D j).flatten, DiamLE g.supp (dT j) := fun j hj g hg => by
    rw [hdT]; exact (hD.layered j hj).diamLE hg
  have hDdeg : ∀ j < p, ∀ g ∈ (D j).flatten,
      (D j).flatten.countP (fun g' => ¬ Disjoint g'.supp (nbhd g.supp (2 * (k₁ * y)))) ≤ degT j :=
    fun j hj g hg => by
      rw [hdegT, List.countP_eq_length_filter]
      exact Nat.le_floor (hD.count j hj _ _ ((hDdiam j hj g hg).nbhd _))
  obtain ⟨us, lss, hus, husu, hprod, horig, hcnt', hcone'⟩ :=
    exists_frame (ℓs := ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) (lenT := lenT) hG hn hnc
      (fun j hj m hm => ((hD.layered j hj).2 m hm).1) hDdiam hDdeg
  have hr : ∀ j < p, 1 ≤ M ^ j * s ∧ M ^ j * s ≤ X := fun j hj => by
    refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)),
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))) hpX⟩
  have hsizeT : ∀ j < p, ∀ g ∈ (D j).flatten, g.size ≤ (X : ℝ) ^ (-100 : ℝ) := fun j hj g hg => by
    refine ((hD.size j hj g hg).trans ?_).trans (hsX.trans hX110)
    refine Real.exp_le_exp.mpr ?_
    have h0 : s ≤ M ^ j * s := Nat.le_mul_of_pos_left s (pow_pos (by omega) j)
    have h1 : (s : ℝ) * Real.log s ≤ ((M ^ j * s : ℕ) : ℝ) * Real.log ((M ^ j * s : ℕ) : ℝ) :=
      rlogr_mono (by exact_mod_cast hs1) (by exact_mod_cast h0)
    nlinarith only [h1, hc₀]
  -- the bounds for each gate
  have key : ∀ e ∈ lss.flatten, GateOK (bigC C₀) (smallc C₀ c₀) X M s p k₁ y D e := by
    intro e he
    obtain ⟨hcen, horig'⟩ := horig e he
    rcases horig' with ⟨j, hj, g, hg, hfr, hsz, hsupp, hlen⟩ | ⟨x, hsz, hsupp, hlen⟩ |
      ⟨hsz, hdiam, hlen⟩
    · rw [hlenT] at hlen
      exact gateOK_thermal hC₀ hc₀ hX1 hY4 hY8 hτ hsh hj hg hfr hsz hsupp hcen hlen (hr j hj).1
        (hr j hj).2 (by rw [← hdT]; exact hDdiam j hj g hg) (hD.size j hj g hg) (hsizeT j hj g hg)
    · refine gateOK_short (by linarith) hX1 hY4 hlen hcen
        (GateCalculus.diamLE_mono (diamLE_nbhd_singleton x _) hsupp le_rfl) ?_ ?_
        (by rw [hsz]; exact hns x)
      · push_cast at hnz ⊢; linarith only [hnz]
      · have h2 : (#e.gate.supp : ℝ) ≤ ((2 * (ρ + k₁ * y) + 1) ^ 2 : ℕ) := by
          exact_mod_cast (card_le_card hsupp).trans (card_nbhd_singleton_le x _)
        push_cast at h2 hnz
        have h4 : 0 ≤ 2 * ((ρ : ℝ) + k₁ * y) + 1 := by positivity
        have h5 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
        nlinarith only [h2, h4, hnz, h5]
    · refine gateOK_short (by linarith) hX1 hY4 hlen hcen hdiam ?_ ?_ (hsz.trans (hη.trans hX110))
      · push_cast at hbr ⊢
        have h4 : 0 ≤ (y : ℝ) + 2 * (k₁ * y) + 2 * (k₁ * y) := by positivity
        linarith only [hbr, h4]
      · have h2 : (#e.gate.supp : ℝ) ≤ ((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 : ℕ) := by
          exact_mod_cast card_le_of_diamLE hdiam
        push_cast at h2 hbr
        have h4 : 0 ≤ 2 * ((y : ℝ) + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1 := by positivity
        have h5 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
        nlinarith only [h2, h4, hbr, h5]
  have hY0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by positivity
  obtain ⟨-, -, hYX, -, -⟩ := rpow_eighth_facts hX1
  refine ⟨us, lss.flatten, hus, husu, hprod, ⟨fun e he => (key e he).1,
    fun e he => (key e he).2.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)),
    fun e he => (key e he).2.2.1, fun e he => (key e he).2.2.2.1, fun e he => (key e he).2.2.2.2.1,
    ?_, ?_, ?_⟩, fun e he => (key e he).2.2.2.2.2⟩
  rotate_right
  · -- counting
    intro A hA
    have hky : k₁ * y ≤ X := by
      have : ((k₁ * y : ℕ) : ℝ) ≤ X := by push_cast at hsh ⊢; linarith only [hsh, hYX]
      exact_mod_cast this
    have hρ : ρ + k₁ * y ≤ X := by
      have : ((ρ + k₁ * y : ℕ) : ℝ) ≤ X := by
        push_cast at hnz ⊢
        have : (0 : ℝ) ≤ ρ + k₁ * y := by positivity
        linarith only [hnz, hYX, this]
      exact_mod_cast this
    refine count_le hC₀ hX1 (le_of_pow_mul_le hM hs1 hpX) hky hρ hcnt2 hcnt (fun j hj => ?_)
      (card_nbhd_le_of_diamLE hA _) (card_nbhd_le_of_diamLE hA _) (hcnt' A)
    have h1 := hD.count j hj (nbhd A (k₁ * y)) _ (hA.nbhd (k₁ * y))
    rw [List.countP_eq_length_filter]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have hr1 : (1 : ℝ) ≤ ((M ^ j * s : ℕ) : ℝ) := by exact_mod_cast (hr j hj).1
    have h2 : ((1000 * ⌈bigC C₀⌉₊ ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ) / ((M ^ j * s : ℕ) : ℝ) ≤
        ((1000 * ⌈bigC C₀⌉₊ ^ 2 * X + 2 * (k₁ * y) : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) hr1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  all_goals
    -- the cones of sublists
    intro w hw l' hl' hlw Z
    have hsub : l'.Sublist (lss.map (List.filter fun e => decide (e.len ≤ w))).flatten := by
      rw [← List.filter_flatten]
      have h1 := hl'.filter (fun e => decide (e.len ≤ w))
      rwa [List.filter_eq_self.mpr (fun e he => by simpa using hlw e he)] at h1
    have hR : ((∑ j ∈ range p, (D j).length * ((degT j + 1) *
            if lenT j ≤ w then dT j + 2 * (k₁ * y) else 0) +
          ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
          k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
            (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤
        bigC C₀ * max ((X : ℝ) ^ (1 / 8 : ℝ)) w := by
      have hth := thermal_cone_sum_le (len := fun j => (D j).length) (w := w) hC₀ hM hs1 hY0
        (fun j hj => (hD.layered j hj).1) hlenT hdT hdegT
      have hc := hcone
      rw [Nat.cast_add, Nat.cast_add] at hc ⊢
      have hm : (X : ℝ) ^ (1 / 8 : ℝ) ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := le_max_left _ _
      have hm0 : 0 ≤ max ((X : ℝ) ^ (1 / 8 : ℝ)) w := hY0.trans hm
      rw [bigC]
      nlinarith only [hth, hc, hm, hm0, hC₀]
    first
    | refine ((hcone' w).cone_map_subset_of_sublist (G := WGate.gate) (fun _ _ => Subset.rfl)
        hsub Z).trans fun x hx => ?_
      obtain ⟨z, hz, hd⟩ := mem_nbhd.mp hx
      exact Transport.mem_near.mpr ⟨z, hz, (Nat.cast_le.mpr hd).trans hR⟩
    | refine ((hcone' w).cone_map_reverse_subset_of_sublist (G := WGate.gate)
        (fun _ _ => Subset.rfl) hsub Z).trans fun x hx => ?_
      obtain ⟨z, hz, hd⟩ := mem_nbhd.mp hx
      exact Transport.mem_near.mpr ⟨z, hz, (Nat.cast_le.mpr hd).trans hR⟩

end Branch

end MakingRoom

open MakingRoom in
/-- **Lemma 25 and Section 17.4: one change of length.** Let `V = gprod lV` have `LocalCost ρ K` and an
exact resolution `BranchSum k₁ y η (V Vᴴ)` at the old length `y`, and let `D` be thermal corrections
up to the new length `X`. Then `T V Vᴴ Tᴴ`, `T = thermalProd p D`, has an exact positive resolution in
which every branch is a unitary frame `U_z` (at most `k₁` disjoint layers of diameter `y`) times a list
of weak gates in `PreWeakForm C c X`, applied to the input `w_z` with the noise of Eq. (418) and one
maximally mixed spin in every ball of radius `y`. Every weak gate is short, with at most `X^{1/4}` sites,
or a thermal gate of stage `j` in the frame of `U_z`, with length between `M^j s` and `C M^j s`.

The constants `C` and `c` depend only on `C₀`, `c₀`; the power `A` only on `a`; `p₁` only on `a`;
`y₀` on everything but `y`, `X` and the torus. The noise level may be any `δ ≤ e^{-y^A log X}`, for
instance `δ = e^{-X^{1/20}}`, by the first conclusion. -/
theorem making_room (C₀ c₀ : ℝ) (M : ℕ) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) (hM : 2 ≤ M) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ a : ℝ, 1 ≤ a → ∃ A : ℝ, 0 < A ∧ ∃ p₁ : ℕ,
      ∀ (q : ℕ) [NeZero q] (k₁ : ℕ), ∃ y₀ : ℕ, ∀ y X : ℕ, y₀ ≤ y → y ^ p₁ ≤ X →
        (y : ℝ) ^ A * Real.log X ≤ (X : ℝ) ^ (1 / 20 : ℝ) ∧
        ∀ (L : ℕ) [NeZero L] (s p ρ : ℕ) (K η δ : ℝ) (lV : List (Gate (Site L) q))
          (D : ℕ → List (List (Gate (Site L) q))),
          1 ≤ s → M ^ (p - 1) * s ≤ X → (ρ : ℝ) ≤ (y : ℝ) ^ a → K ≤ (y : ℝ) ^ a →
          η ≤ (X : ℝ) ^ (-110 : ℝ) → Real.exp (-c₀ * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ) →
          0 ≤ δ → δ ≤ Real.exp (-((y : ℝ) ^ A * Real.log X)) →
          LocalCost ρ K lV → BranchSum k₁ y η (gprod lV * (gprod lV)ᴴ) →
          ThermalLayers C₀ c₀ M s p D →
          ∃ (Z : Type) (_ : Fintype Z) (γ : Z → ℝ) (w : Z → Word (Site L) q)
            (R : Z → Finset (Site L)) (us : Z → List (List (Gate (Site L) q)))
            (l : Z → List (WGate L q)),
            (∀ z, 0 ≤ γ z) ∧ (∀ z x, ∃ r ∈ R z, Site.dist x r ≤ y) ∧
            (∀ z, Layered k₁ y (us z)) ∧ (∀ z, ∀ g ∈ (us z).flatten, g.IsUnitary) ∧
            thermalProd p D * (gprod lV * (gprod lV)ᴴ) * (thermalProd p D)ᴴ =
              ∑ z, (γ z : ℂ) • (gprod (us z).flatten * wprod (l z) *
                productOp (noisyDens δ (w z) (R z)) * (wprod (l z))ᴴ * (gprod (us z).flatten)ᴴ) ∧
            (∀ z, PreWeakForm C c X (l z)) ∧
            ∀ z, ∀ e ∈ l z,
              ((e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) ∧ (#e.gate.supp : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ)) ∨
              ∃ j < p, ∃ g ∈ (D j).flatten, IsFramed (k₁ * y) e.gate g ∧
                (X : ℝ) ^ (1 / 8 : ℝ) ≤ e.len ∧ M ^ j * s ≤ e.len ∧
                (e.len : ℝ) ≤ C * ((M ^ j * s : ℕ) : ℝ) := by
  obtain ⟨hC1, -⟩ := one_le_bigC_aux hC₀
  refine ⟨bigC C₀, smallc C₀ c₀, by linarith, by rw [smallc]; positivity, fun a ha => ?_⟩
  set m := ⌈a⌉₊ with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
    (by linarith)))
  refine ⟨((12 * m : ℕ) : ℝ), by positivity, 480 * m, fun q _ k₁ => ?_⟩
  set C₀' := ⌈C₀⌉₊ with hC₀'
  set Cc := ⌈bigC C₀⌉₊ with hCc
  have hC₀'1 : 1 ≤ C₀' := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
    (by linarith)))
  -- the thresholds for `y`
  set T₁ : ℝ := 16 * C₀ ^ 2 + 8 * C₀ + 100 with hT₁
  set T₂ : ℝ := (C₀ + 2) * ((2000 * Cc ^ 2 + 3 : ℕ) : ℝ) ^ 2 with hT₂
  set T₃ : ℝ := ((102400 * C₀' ^ 4 + 5778 : ℕ) : ℝ) with hT₃
  set T₄ : ℝ := 25 * Real.log (stabilityConst q) + 330136 with hT₄
  set T₅ : ℝ := (80 : ℝ) ^ 80 with hT₅
  have hT₁0 : 0 ≤ T₁ := by positivity
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; have : 0 ≤ C₀ + 2 := by linarith
                           positivity
  have hT₃0 : 0 ≤ T₃ := Nat.cast_nonneg _
  have hT₄0 : 0 ≤ T₄ := by
    rw [hT₄]; have := Real.log_nonneg (one_le_stabilityConst q); linarith
  have hT₅0 : 0 ≤ T₅ := by positivity
  refine ⟨max k₁ ⌈T₁ + T₂ + T₃ + T₄ + T₅⌉₊, fun y X hy hX => ?_⟩
  have hky : k₁ ≤ y := le_trans (le_max_left _ _) hy
  have hyT : T₁ + T₂ + T₃ + T₄ + T₅ ≤ y :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hy)
  have hyT₁ : T₁ ≤ y := by linarith
  have hyT₂ : T₂ ≤ y := by linarith
  have hyT₃ : T₃ ≤ y := by linarith
  have hyT₄ : T₄ ≤ y := by linarith
  have hyT₅ : T₅ ≤ y := by linarith
  have hy1' : (100 : ℝ) ≤ y := by rw [hT₁] at hyT₁; nlinarith only [hyT₁, hC₀]
  have hy1 : 1 ≤ y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ y)
  have hyX : y ≤ X := le_trans (Nat.le_self_pow (by omega) y) hX
  have hyX' : (y : ℝ) ≤ X := by exact_mod_cast hyX
  refine ⟨pow_log_le_rpow hy1 hX (hyT₅.trans hyX'), ?_⟩
  intro L _ s p ρ K η δ lV D hs1 hpX hρa hKa hη hsX hδ0 hδ hV hB hD
  -- consequences of the hypotheses
  have hyr1 : (1 : ℝ) ≤ y := by linarith
  have hyam : (y : ℝ) ^ a ≤ (y : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hyr1 (Nat.le_ceil a)
  have hρm : (ρ : ℝ) ≤ (y : ℝ) ^ m := hρa.trans hyam
  have hKm : K ≤ (y : ℝ) ^ m := hKa.trans hyam
  obtain ⟨-, -, hK0, -⟩ := LocalCost.exists_cost hV
  have hX3 : 3 ≤ X := by
    have : (3 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hX1' : (1 : ℝ) ≤ X := by linarith
  have hη1 : η ≤ 1 := hη.trans (Real.rpow_le_one_of_one_le_of_nonpos hX1' (by norm_num))
  have hδ' : δ ≤ Real.exp (-((y : ℝ) ^ (12 * m) * Real.log X)) := by
    rwa [Real.rpow_natCast] at hδ
  -- Lemma 25
  obtain ⟨ht0, ht1, hδ1, hnsize, hsmall⟩ := noise_numerics (q := q) hm1 hky hρm hKm hK0 hη1 hX3
    (hyT₄.trans le_rfl) hδ0 hδ' rfl
  obtain ⟨Z, _, c, G, w, R, n, hc, hG, hR, hn, hns, hnc, heq⟩ :=
    noisy_resolution hV hB ht0 ht1 hδ0 hδ1 hsmall
  -- the bounds for each branch
  obtain ⟨hY0, hY1, hYX, -, -⟩ := rpow_eighth_facts (by omega : 1 ≤ X)
  set Y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hYdef
  set Pn : ℕ := y ^ (m + 1) with hPn
  have hPy : y ≤ Pn := Nat.le_self_pow (by omega) y
  have hPy' : (y : ℝ) ≤ Pn := by exact_mod_cast hPy
  have hYP : ((Pn : ℝ)) ^ 7 ≤ Y := by
    have h1 : ((y : ℝ) ^ (480 * m)) ^ (1 / 8 : ℝ) ≤ Y :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
    have h2 : ((y : ℝ) ^ (480 * m)) ^ (1 / 8 : ℝ) = (y : ℝ) ^ (60 * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h3 : ((Pn : ℝ)) ^ 7 ≤ (y : ℝ) ^ (60 * m) := by
      rw [hPn]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_right₀ hyr1 (by omega)
    linarith
  have hP1 : (1 : ℝ) ≤ Pn := by linarith
  have hP2Y : ((Pn : ℝ)) ^ 2 ≤ Y := (pow_le_pow_right₀ hP1 (by norm_num)).trans hYP
  have hkyP : k₁ * y ≤ Pn := by
    calc k₁ * y ≤ y * y := Nat.mul_le_mul_right _ hky
      _ = y ^ 2 := (sq y).symm
      _ ≤ y ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hkyP' : ((k₁ * y : ℕ) : ℝ) ≤ Pn := by exact_mod_cast hkyP
  have hρP : ρ ≤ Pn := by
    have : (ρ : ℝ) ≤ ((y ^ m : ℕ) : ℝ) := by push_cast; exact hρm
    exact (by exact_mod_cast this : ρ ≤ y ^ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hρP' : (ρ : ℝ) ≤ Pn := by exact_mod_cast hρP
  have hPbig : (100 : ℝ) ≤ Pn := by linarith
  have hY4 : 4 ≤ Y := by nlinarith only [hP2Y, hPbig]
  have hY8 : (4 * C₀) ^ 2 ≤ Y := by
    have : (4 * C₀) ^ 2 ≤ (Pn : ℝ) := by rw [hT₁] at hyT₁; nlinarith only [hyT₁, hPy', hC₀]
    nlinarith only [this, hP2Y, hP1]
  have hτ : 4 * C₀ * (((k₁ + 1) * y : ℕ) : ℝ) ≤ Y := by
    have h1 : (((k₁ + 1) * y : ℕ) : ℝ) ≤ 2 * Pn := by
      have : (k₁ + 1) * y = k₁ * y + y := by ring
      rw [this]; push_cast; push_cast at hkyP'; linarith
    have h2 : 8 * C₀ ≤ (Pn : ℝ) := by rw [hT₁] at hyT₁; nlinarith only [hyT₁, hPy', hC₀]
    have h3 : 0 ≤ (((k₁ + 1) * y : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, h3, hP2Y, hC₀, hP1]
  have hsh : ((3 + 2 * (k₁ * y) : ℕ) : ℝ) ≤ Y / 4 := by
    push_cast; push_cast at hkyP'
    nlinarith only [hkyP', hP2Y, hPbig]
  have hnz : ((2 * (ρ + k₁ * y) + 1 : ℕ) : ℝ) ≤ Y / 2 := by
    push_cast; push_cast at hkyP'
    nlinarith only [hkyP', hρP', hP2Y, hPbig]
  have hbr : ((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1 : ℕ) : ℝ) ≤ Y / 2 := by
    push_cast; push_cast at hkyP'
    nlinarith only [hkyP', hPy', hP2Y, hPbig]
  have hcone : ((((k₁ + 1) * y) * (256 * ((⌈C₀⌉₊ * (1 + ⌈C₀⌉₊ * ((k₁ + 1) * y) +
      2 * (2 * (k₁ * y))) ^ 2 + 1) * (⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (k₁ * y)))) +
      ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
      k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
        (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ Y := by
    have hT₃P : 102400 * C₀' ^ 4 + 5778 ≤ Pn := by
      have : ((102400 * C₀' ^ 4 + 5778 : ℕ) : ℝ) ≤ Pn := by linarith
      exact_mod_cast this
    have h1 := cone_poly_le (by omega : 1 ≤ Pn) (hky.trans hPy) hPy hkyP hρP hC₀'1 hT₃P
    have h2 : ((((k₁ + 1) * y) * (256 * ((⌈C₀⌉₊ * (1 + ⌈C₀⌉₊ * ((k₁ + 1) * y) +
        2 * (2 * (k₁ * y))) ^ 2 + 1) * (⌈C₀⌉₊ * ((k₁ + 1) * y) + 2 * (k₁ * y)))) +
        ((2 * (2 * (ρ + k₁ * y)) + 1) ^ 2 + 1) * (2 * (ρ + k₁ * y)) +
        k₁ * (((2 * (y + 2 * (k₁ * y) + 2 * (k₁ * y)) + 1) ^ 2 * (2 * (k₁ * y) + 1) ^ 2 + 1) *
          (y + 2 * (k₁ * y) + 2 * (k₁ * y))) : ℕ) : ℝ) ≤ ((Pn ^ 7 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_pow] at h2
    exact h2.trans hYP
  have hcnt : (C₀ + 2) * ((2000 * ⌈bigC C₀⌉₊ ^ 2 + 3 : ℕ) : ℝ) ^ 2 ≤ X := hyT₂.trans hyX'
  have hcnt2 : k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ X := by
    have h1 : 9 ≤ y := by exact_mod_cast (by linarith : (9 : ℝ) ≤ y)
    calc k₁ * (2 * (k₁ * y) + 1) ^ 2 ≤ y * (2 * (y * y) + y * y) ^ 2 := by
          gcongr
          nlinarith only [hy1]
      _ = 9 * y ^ 5 := by ring
      _ ≤ y * y ^ 5 := Nat.mul_le_mul_right _ h1
      _ = y ^ 6 := by ring
      _ ≤ y ^ (480 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ X := hX
  have hns' : ∀ z x, (n z x).size ≤ (X : ℝ) ^ (-100 : ℝ) := fun z x => (hns z x).trans hnsize
  choose us l hus husu hprod hpwf hiii using fun z => branch_weakForm hC₀ hc₀ hM (hG z) (hn z)
    (hnc z) (hns' z) hD hs1 hpX hη hsX hY4 hY8 hτ hsh hnz hbr hcone hcnt hcnt2
  refine ⟨Z, inferInstance, c, w, R, us, l, hc, hR, hus, husu, ?_, hpwf, hiii⟩
  -- the resolution
  rw [heq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map (n z)) * gprod (G z).flatten *
        productOp (noisyDens δ (w z) (R z)) *
        (gprod ((univ : Finset (Site L)).toList.map (n z)) * gprod (G z).flatten)ᴴ) *
        (thermalProd p D)ᴴ =
      (thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map (n z)) *
        gprod (G z).flatten)) * productOp (noisyDens δ (w z) (R z)) *
        (thermalProd p D * (gprod ((univ : Finset (Site L)).toList.map (n z)) *
          gprod (G z).flatten))ᴴ := by
        rw [conjTranspose_mul (thermalProd p D)]
        simp only [Matrix.mul_assoc]
    _ = (gprod (us z).flatten * wprod (l z)) * productOp (noisyDens δ (w z) (R z)) *
        (gprod (us z).flatten * wprod (l z))ᴴ := by rw [hprod z]
    _ = _ := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]

end GibbsDepth
