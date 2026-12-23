import LocalExpectations.Exponents
import LocalExpectations.InputFamily
import LocalExpectations.NormalizeFamilies
import LocalExpectations.TableCircuits
import LocalExpectations.ThermalFamilies

/-!
# The numbers of the final assembly

All lengths in the local computations are powers of one number `t`. The accuracy is `t^K` on a logarithmic
scale, with a fixed large number `K`, see Exponents.lean. This file chooses all other numbers and checks the
conditions of the theorems that use them. Every statement holds for all `t` from a constant on, and the
exponents are generous.

* `exists_localSizes`: the sizes of the circuits. The number of gates is at most `e^(C t^(K-1) (1 + log t))`.
* `exists_power_le`: this is smaller than every power of the number `Q = 2^p 2 L² / η` (`inputNumber`).
* `exists_normal_numbers`: the conditions of `exists_branchMean` on the short gates and on the grid. The balls
  of Lemma 9 have the radius `t³`, the letters have diameters `t^13` and digit norms `e^(t^46)`, and the grid
  has the pitch `t^40`.
* `exists_digit_numbers`, `exists_input_sizes`: the numbers of digits. The offset for the weights of the low
  digits is `p₂ = t + 2 t^12`, and the digits up to `p₁ = p₂ + t^46` are read from tables.
* `InputShape.lowLE_ham`, `InputShape.R_le_weightsAt`: the low digits with larger weights, for the families of
  short gates.
-/

noncomputable section
open Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations
namespace AssemblyNumbers

/-! ### Elementary estimates -/

theorem one_add_log_le {T : ℝ} (hT : 1 ≤ T) : 1 + Real.log T ≤ T := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]

theorem one_le_one_add_log {T : ℝ} (hT : 1 ≤ T) : 1 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]

/-- A constant is absorbed by one more power of `T`. -/
theorem mul_pow_le {C T : ℝ} {e e' : ℕ} (hT : 1 ≤ T) (hC : C ≤ T) (h : e < e') : C * T ^ e ≤ T ^ e' := by
  calc C * T ^ e ≤ T * T ^ e := by gcongr
    _ = T ^ (e + 1) := by ring
    _ ≤ T ^ e' := pow_le_pow_right₀ hT h

/-- A monomial as an exponential. -/
theorem mul_pow_le_exp {C T : ℝ} {e : ℕ} (hC : 0 ≤ C) (hT : 1 ≤ T) :
    C * T ^ e ≤ Real.exp ((C + e) * (1 + Real.log T)) := by
  have hT0 : 0 < T := by linarith
  have h1 : T ^ e = Real.exp (e * Real.log T) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hT0, Real.rpow_natCast]
  have h2 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have h3 : 0 ≤ Real.log T := Real.log_nonneg hT
  calc C * T ^ e ≤ Real.exp C * Real.exp (e * Real.log T) := by rw [h1]; gcongr
    _ = Real.exp (C + e * Real.log T) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])

/-- Powers of two are larger than exponentials. -/
theorem exp_le_two_pow {x : ℝ} {l : ℕ} (h : 2 * x ≤ l) : Real.exp x ≤ 2 ^ l := by
  have h1 : (2 : ℝ) ^ l = Real.exp (l * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have h2 := Real.log_two_gt_d9
  rw [h1]
  refine Real.exp_le_exp.mpr ?_
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

theorem two_pow_le_exp (a : ℕ) : (2 : ℝ) ^ a ≤ Real.exp a := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ a ≤ Real.exp 1 ^ a := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- The number of gates on a logarithmic scale. -/
theorem localCost_le_exp {m N a b D l q : ℕ} {M Y A' B Z : ℝ} (hm : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hN : (N : ℝ) + 1 ≤ Real.exp Y) (ha : (a : ℝ) ≤ A') (hb : (b : ℝ) + 1 ≤ Real.exp B)
    (hZ : ((q + 2 * 2 + l + 5 : ℕ) : ℝ) * ((D + 4 : ℕ) : ℝ) ≤ Real.exp Z) :
    (localCost m N a b D l 2 q : ℝ) ≤ Real.exp (12 + M + Y + A' + D * B + 2 * Z) := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (1 + M) := by
    push_cast
    have h1 : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp hM
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (m : ℝ) + 1 ≤ 2 * Real.exp M := by linarith
      _ ≤ Real.exp 1 * Real.exp M := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  have h26 : (26000 : ℝ) ≤ Real.exp 11 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (26000 : ℝ) ≤ 2.7 ^ 11 := by norm_num
      _ ≤ Real.exp 1 ^ 11 := by gcongr
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
  have ha1 : (2 : ℝ) ^ a ≤ Real.exp A' := (two_pow_le_exp a).trans (Real.exp_le_exp.mpr ha)
  have hbD : ((b : ℝ) + 1) ^ D ≤ Real.exp (D * B) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hb D
  have hcost : (localCost m N a b D l 2 q : ℝ) = 26000 * (((m + 1 : ℕ) : ℝ) * ((N : ℝ) + 1) *
      (2 ^ a * ((b : ℝ) + 1) ^ D) * (((q + 2 * 2 + l + 5 : ℕ) : ℝ) * ((D + 4 : ℕ) : ℝ)) ^ 2) := by
    rw [localCost]; push_cast; ring
  rw [hcost]
  calc _ ≤ Real.exp 11 * (Real.exp (1 + M) * Real.exp Y * (Real.exp A' * Real.exp (D * B)) *
        Real.exp Z ^ 2) := by
        gcongr
    _ = Real.exp (11 + (1 + M + Y + (A' + D * B) + 2 * Z)) := by
        rw [← Real.exp_nat_mul]
        simp only [← Real.exp_add]
        norm_num
    _ = _ := by congr 1; ring

/-- The choice of the numbers `l` and `D`. -/
theorem exists_order {K : ℕ} (hK : 1 ≤ K) (e₁ : ℕ) {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) {t q ϱ : ℕ}
    (ht : 1 ≤ t)
    (hq : (q : ℝ) ≤ C * (t : ℝ) ^ K) (hϱ : t ^ (e₁ + 1) ≤ ϱ) : ∃ l D : ℕ,
      (∀ x, x ≤ C₁ * (t : ℝ) ^ (K + e₁) → Real.exp x ≤ 2 ^ l) ∧ (l : ℝ) ≤ (2 * C₁ + 1) * (t : ℝ) ^ (K + e₁) ∧
        q + 7 + 4 * l + 3 ≤ ϱ * (D + 1) ∧ (D : ℝ) ≤ (C + 14 + 8 * C₁) * (t : ℝ) ^ (K - 1) := by
  have hT1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hbig : (t : ℝ) ^ K ≤ (t : ℝ) ^ (K + e₁) := pow_le_pow_right₀ hT1 (Nat.le_add_right _ _)
  have hbig1 : (1 : ℝ) ≤ (t : ℝ) ^ (K + e₁) := one_le_pow₀ hT1
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, 2 * (C₁ * (t : ℝ) ^ (K + e₁)) ≤ l ∧
      (l : ℝ) ≤ (2 * C₁ + 1) * (t : ℝ) ^ (K + e₁) := by
    refine ⟨⌈2 * (C₁ * (t : ℝ) ^ (K + e₁))⌉₊, Nat.le_ceil _, ?_⟩
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (C₁ * (t : ℝ) ^ (K + e₁)))).le
    linarith
  have hϱ0 : 0 < ϱ := (Nat.pow_pos (by omega)).trans_le hϱ
  refine ⟨l, (q + 7 + 4 * l + 3) / ϱ, fun x hx => exp_le_two_pow (by linarith), hl2,
    (Nat.lt_mul_div_succ _ hϱ0).le, ?_⟩
  have h1 : (t : ℝ) ^ (e₁ + 1) ≤ ϱ := by exact_mod_cast hϱ
  have h2 : (((q + 7 + 4 * l + 3) / ϱ : ℕ) : ℝ) * ϱ ≤ q + 7 + 4 * l + 3 := by
    exact_mod_cast Nat.div_mul_le_self (q + 7 + 4 * l + 3) ϱ
  have h4 : (t : ℝ) ^ (K - 1) * (t : ℝ) ^ (e₁ + 1) = (t : ℝ) ^ (K + e₁) := by
    rw [← pow_add]; congr 1; omega
  have h5 : C * (t : ℝ) ^ K ≤ C * (t : ℝ) ^ (K + e₁) := by gcongr
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (t : ℝ) ^ (e₁ + 1))
  calc (((q + 7 + 4 * l + 3) / ϱ : ℕ) : ℝ) * (t : ℝ) ^ (e₁ + 1)
      ≤ (((q + 7 + 4 * l + 3) / ϱ : ℕ) : ℝ) * ϱ := by gcongr
    _ ≤ q + 7 + 4 * l + 3 := h2
    _ ≤ (C + 14 + 8 * C₁) * (t : ℝ) ^ (K + e₁) := by linarith
    _ = _ := by rw [← h4]; ring

/-- **The sizes of the circuits.** Let `t` be the length scale and let `t ^ K` be the accuracy on a
logarithmic scale. The norms `A` of the letters are at most `e^(C t^(K + e₁))`, there are
`e^(C t^(K-1) (1 + log t))` words with at most `C t^(K-1)` letters, and a patch contains at most `C t^(K-1)`
table bits and `C t^e₂` low digits. The low digits have weights of at least `2 ^ ϱ` with `ϱ ≥ t^(e₁+1)`. Then
the numbers `l` and `D` in `LocalSizes` can be chosen such that a local computation needs at most
`e^(C' t^(K-1) (1 + log t))` gates. -/
theorem exists_localSizes {K : ℕ} (hK : 1 ≤ K) (e₁ e₂ : ℕ) {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ {t m N a b ϱ q : ℕ} {A P : ℝ}, 1 ≤ t →
      A ≤ Real.exp (C * (t : ℝ) ^ (K + e₁)) → P ≤ Real.exp (C * (t : ℝ) ^ (K + e₁)) →
      (m : ℝ) ≤ Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) → (N : ℝ) ≤ C * (t : ℝ) ^ (K - 1) →
      (a : ℝ) ≤ C * (t : ℝ) ^ (K - 1) → (b : ℝ) ≤ C * (t : ℝ) ^ e₂ → (q : ℝ) ≤ C * (t : ℝ) ^ K →
      t ^ (e₁ + 1) ≤ ϱ →
      ∃ l D : ℕ, A ≤ 2 ^ l ∧ P ≤ 2 ^ l ∧ m ≤ 2 ^ l ∧ N + 1 ≤ 2 ^ l ∧ b + 1 ≤ 2 ^ l ∧
        q + 7 + 4 * l + 3 ≤ ϱ * (D + 1) ∧
        (localCost m N a b D l 2 q : ℝ) ≤ Real.exp (C' * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C + 1 + e₂ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = C + 14 + 8 * C₁ := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = (C + 10 + 2 * C₁) * (C₂ + 4) := ⟨_, rfl⟩
  have he₂ : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; exact mul_nonneg (by linarith) (by linarith)
  refine ⟨12 + 3 * C + C₂ * C₁ + 2 * (C₃ + (2 * K + e₁ : ℕ)), by positivity, ?_⟩
  intro t m N a b ϱ q A P ht hA hP hm hN ha hb hq hϱ
  obtain ⟨l, D, hle, hl2, hD1, hD2⟩ := exists_order hK e₁ (C := C) (C₁ := C₁) (by linarith) (by linarith) ht
    hq hϱ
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
  have hC0 : 0 ≤ C := by linarith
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

/-! ### The number `Q` -/

/-- The number `Q = 2^p · 2 L² / η` for a torus of side `L`, the precision `p` of the input and the accuracy
`η`. -/
def inputNumber (L p : ℕ) (η : ℝ) : ℝ := 2 ^ p * (2 * (L : ℝ) ^ 2) / η

section Input
variable {L p : ℕ} {η : ℝ}

theorem inputNumber_bounds (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    8 ≤ inputNumber L p η ∧ (L : ℝ) ≤ inputNumber L p η ∧ 2 ^ p ≤ inputNumber L p η ∧
      1 / η ≤ inputNumber L p η := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ one_le_two
  have h3 : (L : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
  have h4 : (2 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
  have h5 : 4 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have h6 : (0 : ℝ) ≤ 1 / η := by positivity
  have e : inputNumber L p η = 2 ^ p * (2 * (L : ℝ) ^ 2) * (1 / η) := by rw [inputNumber]; ring
  rw [e]
  have h7 : (2 : ℝ) ≤ 2 ^ p * (2 * (L : ℝ) ^ 2) := by nlinarith
  have h8 : (L : ℝ) ≤ 2 ^ p * (2 * (L : ℝ) ^ 2) := by nlinarith
  have h9 : (2 : ℝ) ^ p ≤ 2 ^ p * (2 * (L : ℝ) ^ 2) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **All logarithms are at most `log Q`.** -/
theorem log_inputNumber_bounds (hL : 1 ≤ L) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    0 ≤ Real.log (inputNumber L p η) ∧ Real.log L ≤ Real.log (inputNumber L p η) ∧
      (p : ℝ) ≤ 2 * Real.log (inputNumber L p η) ∧ Real.log (1 / η) ≤ Real.log (inputNumber L p η) := by
  obtain ⟨h1, h2, h3, h4⟩ := inputNumber_bounds (p := p) hL hη hη'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) h2, ?_,
    Real.log_le_log (by positivity) h4⟩
  have h5 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h5
  have h6 := Real.log_two_gt_d9
  have h7 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith

end Input

/-- **The cost is smaller than every power of `Q`.** Here `t` is the length scale for the accuracy
`C_E (log Q + 1)`. -/
theorem exists_power_le {K : ℕ} (hK : 1 ≤ K) (C : ℝ) {CE ξ : ℝ} (hCE : 0 < CE) (hξ : 0 < ξ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ^ K ≤ 2 ^ K * (CE * (Real.log Q + 1) + 1) →
      Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) ≤ C' * Q ^ ξ := by
  obtain ⟨C₁, hC₁, h⟩ := exists_cost_le hK C (div_pos hξ hCE)
  refine ⟨C₁ * Real.exp ξ, by positivity, fun Q hQ t ht htK => ?_⟩
  have hl := Real.log_nonneg hQ
  refine (h _ (by positivity) t ht htK).trans_eq ?_
  have e : ξ / CE * (CE * (Real.log Q + 1)) = ξ + Real.log Q * ξ := by field_simp; ring
  rw [e, Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_assoc]

/-! ### The numbers of the normal form -/

/-- The numbers of classes and patches. The short gates have diameter `d ≤ C t` and `ns ≤ C t` layers, and at
most `Nc ≤ C t^6` later gates of a layer come near a given gate. The balls of Lemma 9 have the radius `t^3`.
-/
theorem classes_le {C t d ns Nc ρ₀ : ℕ} (ht : 1 ≤ t) (h1 : 2 * C ^ 2 ≤ t) (h2 : 2 * C + 4 ≤ t)
    (hd : d ≤ C * t) (hns : ns ≤ C * t) (hNc : Nc ≤ C * t ^ 6) (hρ₀ : ρ₀ ≤ C * t) :
    ns * (Nc + 1) ≤ t ^ 8 ∧ patchDiam (t ^ 3) d ≤ t ^ 4 ∧
      ρ₀ + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 ∧
      patchDiam (t ^ 3) d + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 := by
  have hC : C ≤ C * C := Nat.le_mul_self C
  have e1 : ns * (Nc + 1) ≤ t ^ 8 := by
    rcases Nat.eq_zero_or_pos C with rfl | hC0
    · have : ns = 0 := by omega
      rw [this, Nat.zero_mul]; exact Nat.zero_le _
    · calc ns * (Nc + 1) ≤ C * t * (C * t ^ 6 + C * t ^ 6) := by
            refine Nat.mul_le_mul hns (Nat.add_le_add hNc ?_)
            exact Nat.mul_pos hC0 (Nat.pow_pos (by omega))
        _ = 2 * C ^ 2 * t ^ 7 := by ring
        _ ≤ t * t ^ 7 := Nat.mul_le_mul_right _ h1
        _ = t ^ 8 := by ring
  have e2 : patchDiam (t ^ 3) d ≤ t ^ 4 := by
    have h3 : C * t ≤ C * t ^ 3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t)
    calc patchDiam (t ^ 3) d = 4 * t ^ 3 + 2 * d := by rw [patchDiam]; ring
      _ ≤ 4 * t ^ 3 + 2 * (C * t ^ 3) := by omega
      _ = (2 * C + 4) * t ^ 3 := by ring
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ h2
      _ = t ^ 4 := by ring
  have e3 : ns * (Nc + 1) * patchDiam (t ^ 3) d ≤ t ^ 12 := by
    calc _ ≤ t ^ 8 * t ^ 4 := Nat.mul_le_mul e1 e2
      _ = t ^ 12 := by ring
  have h12 : ∀ j, j ≤ 12 → t ^ j ≤ t ^ 12 := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have e4 : (C + 2) * t ^ 12 ≤ t ^ 13 := by
    calc (C + 2) * t ^ 12 ≤ t * t ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ 13 := by ring
  refine ⟨e1, e2, ?_, ?_⟩
  · have h3 : C * t ≤ C * t ^ 12 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t)
    calc _ ≤ C * t ^ 12 + 2 * t ^ 12 := by omega
      _ = (C + 2) * t ^ 12 := by ring
      _ ≤ _ := e4
  · have h3 := h12 4 (by norm_num)
    have h4 : 3 * t ^ 12 ≤ t ^ 13 := by
      calc 3 * t ^ 12 ≤ t * t ^ 12 := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ 13 := by ring
    omega

/-- The exponent in the conjugation with all classes. -/
theorem conjExp_le {k t ρ₀ pd ℓ d : ℕ} (h1 : 3600 ≤ t) (hk : k ≤ t ^ 8) (hpd : patchDiam ℓ d = pd)
    (hpd' : k * pd ≤ t ^ 12) (hρ₀ : ρ₀ ≤ t ^ 12) : conjExp k ℓ d ρ₀ ≤ t ^ 41 := by
  have h8 : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h12 : 1 ≤ t ^ 12 := Nat.one_le_pow _ _ (by omega)
  calc conjExp k ℓ d ρ₀ = 36 * k * (3 * k + 1) * (2 * (ρ₀ + k * pd) + 1) ^ 2 := by rw [conjExp, hpd]
    _ ≤ 36 * t ^ 8 * (4 * t ^ 8) * (5 * t ^ 12) ^ 2 := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (by omega))
          (Nat.pow_le_pow_left (by omega) 2)
    _ = 3600 * t ^ 40 := by ring
    _ ≤ t * t ^ 40 := Nat.mul_le_mul_right _ h1
    _ = t ^ 41 := by ring

theorem pow_le_exp {A a : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ Real.exp a) (ha : 0 ≤ a) {n : ℕ} {x : ℝ}
    (hn : (n : ℝ) ≤ x) :
    A ^ n ≤ Real.exp (x * a) := by
  calc A ^ n ≤ Real.exp a ^ n := pow_le_pow_left₀ hA0 hA n
    _ = Real.exp (n * a) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn ha)

/-- The bound `A'` for the letters after the conjugation. -/
theorem letters_le {C T ξ : ℝ} (hC : 1 ≤ C) (hξ : 0 < ξ) (hT : 1 ≤ T) (h1 : 61 * C + 1 / (3 * ξ) + 1 ≤ T)
    {A A₀ : ℝ}
    (hA : 2 ≤ A) (hA' : A ≤ Real.exp (C * T ^ 3)) (hA₀' : A₀ ≤ Real.exp (T ^ 45)) {k n₁ n₂ N₀ d ℓ : ℕ}
    (hk : (k : ℝ) ≤ T ^ 8) (hn₁ : (n₁ : ℝ) ≤ T ^ 41) (hn₂ : (n₂ : ℝ) ≤ T ^ 41) (hℓ : (ℓ : ℝ) = T ^ 3) :
    A₀ * A ^ n₁ ≤ Real.exp (T ^ 46) ∧
      A ^ (45 * k + 15 + n₂) / corrBound N₀ d ℓ ξ ≤ Real.exp (T ^ 46) := by
  have hA0 : 0 ≤ A := by linarith
  have ha : 0 ≤ C * T ^ 3 := by positivity
  have hξ' : 0 < 1 / (3 * ξ) := by positivity
  have p44 : T ^ 44 ≤ T ^ 45 := pow_le_pow_right₀ hT (by norm_num)
  have p44' : 1 ≤ T ^ 44 := one_le_pow₀ hT
  have h46 : (61 * C + 1 / (3 * ξ) + 1) * T ^ 45 ≤ T ^ 46 := by
    calc _ ≤ T * T ^ 45 := by gcongr
      _ = T ^ 46 := by ring
  have hC44 : C * T ^ 44 ≤ C * T ^ 45 := by gcongr
  constructor
  · have h2 := pow_le_exp hA0 hA' ha hn₁
    calc A₀ * A ^ n₁ ≤ Real.exp (T ^ 45) * Real.exp (T ^ 41 * (C * T ^ 3)) := by gcongr
      _ = Real.exp (T ^ 45 + C * T ^ 44) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [one_le_pow₀ hT (n := 45)])
  · have hn : ((45 * k + 15 + n₂ : ℕ) : ℝ) ≤ 61 * T ^ 41 := by
      push_cast
      have h3 : T ^ 8 ≤ T ^ 41 := pow_le_pow_right₀ hT (by norm_num)
      have h4 : 1 ≤ T ^ 41 := one_le_pow₀ hT
      linarith
    have h2 := pow_le_exp hA0 hA' ha hn
    have h5 : Real.exp (-(T ^ 3 / (3 * ξ))) ≤ corrBound N₀ d ℓ ξ := by
      rw [corrBound, hℓ]
      refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
      have : (0 : ℝ) ≤ 3 * (N₀ * (2 * d + 1) ^ 2) := by positivity
      linarith
    rw [div_le_iff₀ (corrBound_pos N₀ d ℓ ξ)]
    refine h2.trans ?_
    calc Real.exp (61 * T ^ 41 * (C * T ^ 3)) ≤ Real.exp (T ^ 46) * Real.exp (-(T ^ 3 / (3 * ξ))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h6 : T ^ 3 / (3 * ξ) = 1 / (3 * ξ) * T ^ 3 := by ring
          have h7 : 1 / (3 * ξ) * T ^ 3 ≤ 1 / (3 * ξ) * T ^ 45 := by
            have : T ^ 3 ≤ T ^ 45 := pow_le_pow_right₀ hT (by norm_num)
            gcongr
          have h8 : 61 * T ^ 41 * (C * T ^ 3) = 61 * (C * T ^ 44) := by ring
          have h9 : 0 ≤ T ^ 45 := by positivity
          rw [h6, h8]
          linarith
      _ ≤ _ := by gcongr

/-- The low digits are so weak that the normal form does not feel them. -/
theorem low_digits_le {C T ξ : ℝ} (hC : 1 ≤ C) (hξ : 0 < ξ) (hT : 1 ≤ T) (h1 : 145 * C + 1 / (3 * ξ) + 3 ≤ T)
    {A θ : ℝ}
    (hA : 2 ≤ A) (hA' : A ≤ Real.exp (C * T ^ 3)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.exp (-T ^ 12)) {k ℓ : ℕ}
    (hk : (k : ℝ) ≤ T ^ 8) (hℓ : (ℓ : ℝ) = T ^ 3) :
    A ^ (108 * k + 36) * (θ * A) ≤ Real.exp (-(ℓ / (3 * ξ))) / 20 := by
  have hA0 : 0 ≤ A := by linarith
  have ha : 0 ≤ C * T ^ 3 := by positivity
  have hn : ((108 * k + 37 : ℕ) : ℝ) ≤ 145 * T ^ 8 := by
    push_cast
    have : 1 ≤ T ^ 8 := one_le_pow₀ hT
    linarith
  have h2 := pow_le_exp hA0 hA' ha hn
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [le_div_iff₀ (by norm_num), hℓ]
  calc A ^ (108 * k + 36) * (θ * A) * 20 = A ^ (108 * k + 37) * θ * 20 := by ring
    _ ≤ Real.exp (145 * T ^ 8 * (C * T ^ 3)) * Real.exp (-T ^ 12) * Real.exp 3 := by gcongr
    _ = Real.exp (145 * T ^ 8 * (C * T ^ 3) + -T ^ 12 + 3) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : (145 * C + 1 / (3 * ξ) + 3) * T ^ 11 ≤ T ^ 12 := by
          calc _ ≤ T * T ^ 11 := by gcongr
            _ = T ^ 12 := by ring
        have h4 : T ^ 3 / (3 * ξ) = 1 / (3 * ξ) * T ^ 3 := by ring
        have h5 : 1 / (3 * ξ) * T ^ 3 ≤ 1 / (3 * ξ) * T ^ 11 := by
          have : T ^ 3 ≤ T ^ 11 := pow_le_pow_right₀ hT (by norm_num)
          gcongr
        have h6 : 1 ≤ T ^ 11 := one_le_pow₀ hT
        have h7 : 145 * T ^ 8 * (C * T ^ 3) = 145 * (C * T ^ 11) := by ring
        rw [h4, h7]
        linarith

/-- The corrections are small also after the multiplication with `Λ`. -/
theorem corrBound_mul_le {C T ξ : ℝ} (hC : 1 ≤ C) (hξ : 0 < ξ) (hT : 1 ≤ T) {N₀ d ℓ : ℕ}
    (h1 : 3 * ξ * (4 + 6 * N₀ * (2 * C + 1) ^ 2 + C + 3) ≤ T) (hd : (d : ℝ) ≤ C * T) (hℓ : (ℓ : ℝ) = T ^ 3)
    {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.exp (C * T)) : corrBound N₀ d ℓ ξ * Λ ≤ Real.exp (-T ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 + 6 * N₀ * (2 * C + 1) ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h2 : 2 * (2 + 3 * (N₀ * (2 * (d : ℝ) + 1) ^ 2)) ≤ c * T ^ 2 := by
    have h3 : 2 * (d : ℝ) + 1 ≤ (2 * C + 1) * T := by linarith
    have h4 : (2 * (d : ℝ) + 1) ^ 2 ≤ ((2 * C + 1) * T) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    calc 2 * (2 + 3 * (N₀ * (2 * (d : ℝ) + 1) ^ 2)) ≤ 2 * (2 * T ^ 2 + 3 * (N₀ * ((2 * C + 1) * T) ^ 2)) := by
          gcongr
          linarith
      _ = c * T ^ 2 := by rw [hc]; ring
  have h3 : c * T ^ 2 ≤ Real.exp ((c + 2) * T) := by
    refine (mul_pow_le_exp hc0 hT).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    exact mul_le_mul_of_nonneg_left (one_add_log_le hT) (by linarith)
  rw [corrBound, hℓ]
  calc _ ≤ Real.exp ((c + 2) * T) * Real.exp (-(T ^ 3 / (3 * ξ))) * Real.exp (C * T) := by
        gcongr
        exact h2.trans h3
    _ = Real.exp ((c + 2) * T + -(T ^ 3 / (3 * ξ)) + C * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h4 : (c + C + 3) * T ^ 2 ≤ T ^ 3 / (3 * ξ) := by
          rw [le_div_iff₀ (by positivity)]
          have h5 : 3 * ξ * (c + C + 3) * T ^ 2 ≤ T * T ^ 2 := by
            rw [hc]; gcongr
          calc (c + C + 3) * T ^ 2 * (3 * ξ) = 3 * ξ * (c + C + 3) * T ^ 2 := by ring
            _ ≤ T * T ^ 2 := h5
            _ = T ^ 3 := by ring
        have h6 : T ≤ T ^ 2 := by nlinarith
        have h7 : (c + 2 + C) * T ≤ (c + 2 + C) * T ^ 2 := by gcongr
        linarith

/-- The grid cuts few patches. -/
theorem crossing_le {t N₀ Nw : ℕ} (ht : 1 ≤ t) (h : 72 * N₀ ≤ t) :
    2 * (N₀ * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * Nw / t ^ 40) ≤ Nw := by
  have h1 : 1 ≤ t ^ 13 := Nat.one_le_pow _ _ (by omega)
  have h2 : 0 < t ^ 40 := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ h2
  calc 2 * (N₀ * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * Nw / t ^ 40) * t ^ 40
      = 2 * (N₀ * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * Nw / t ^ 40 * t ^ 40) := by ring
    _ ≤ 2 * (N₀ * (3 * t ^ 13) ^ 2) * (4 * t ^ 13 * Nw) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
          (Nat.div_mul_le_self _ _)
    _ = 72 * N₀ * t ^ 39 * Nw := by ring
    _ ≤ t * t ^ 39 * Nw := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = Nw * t ^ 40 := by ring

/-- **The numbers of the normal form.** All lengths are powers of a number `t`, which is larger than a
constant. The short gates have diameters `d ≤ C t`, cones of radius `r ≤ C t²`, at most `C t` layers, and
digit norms `A ≤ e^(C t³)`. At most `C t⁶` gates of a layer come near a given gate. The low digits have the
influence `θ A` with `θ ≤ e^(-t^12)`. The letters of the long gates have diameters `ρ₀ ≤ C t` and digit norms
`A₀ ≤ e^(t^45)`, and `Λ ≤ e^(C t)`. Then all conditions of `exists_branchMean` on the normal form hold with
the radius `ℓ = t³`, the diameter `ρ' = t^13` of the letters, their digit norms `A' = e^(t^46)`, the weight
`P ≥ e^(-t²)`, and the pitch `t^40` of the grid. -/
theorem exists_normal_numbers {C : ℕ} (hC : 1 ≤ C) {ξ : ℝ} (hξ : 0 < ξ) (N₀ : ℕ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ {d r ns Nc ρ₀ : ℕ} {A A₀ θ Λ : ℝ},
      d ≤ C * t → r ≤ C * t ^ 2 → ns ≤ C * t → Nc ≤ C * t ^ 6 → ρ₀ ≤ C * t →
      2 ≤ A → A ≤ Real.exp (C * (t : ℝ) ^ 3) → A₀ ≤ Real.exp ((t : ℝ) ^ 45) →
      0 ≤ θ → θ ≤ Real.exp (-(t : ℝ) ^ 12) → 0 ≤ Λ → Λ ≤ Real.exp (C * t) →
      1 ≤ t ^ 3 ∧ 4 * d + 2 * r ≤ t ^ 3 ∧
      A ^ (108 * (ns * (Nc + 1)) + 36) * (θ * A) ≤ Real.exp (-((t ^ 3 : ℕ) / (3 * ξ))) / 20 ∧
      ρ₀ + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 ∧
      patchDiam (t ^ 3) d + 2 * (ns * (Nc + 1) * patchDiam (t ^ 3) d) ≤ t ^ 13 ∧
      A₀ * A ^ conjExp (ns * (Nc + 1)) (t ^ 3) d ρ₀ ≤ Real.exp ((t : ℝ) ^ 46) ∧
      A ^ (45 * (ns * (Nc + 1)) + 15 + conjExp (ns * (Nc + 1)) (t ^ 3) d (patchDiam (t ^ 3) d)) /
        corrBound N₀ d (t ^ 3) ξ ≤ Real.exp ((t : ℝ) ^ 46) ∧
      1 ≤ Real.exp ((t : ℝ) ^ 46) ∧ corrBound N₀ d (t ^ 3) ξ * Λ ≤ Real.exp (-(t : ℝ) ^ 2) ∧
      1 ≤ t ^ 40 ∧ t ^ 13 ≤ 4 * t ^ 40 ∧
      ∀ Nw : ℕ, 2 * (N₀ * (2 * t ^ 13 + 1) ^ 2) * (4 * t ^ 13 * Nw / t ^ 40) ≤ Nw := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hξ' : 0 < 1 / (3 * ξ) := by positivity
  -- the constant
  obtain ⟨x, hx⟩ : ∃ x : ℝ,
    x = 145 * C + 1 / (3 * ξ) + 3 + 3 * ξ * (4 + 6 * N₀ * (2 * C + 1) ^ 2 + C + 3) := ⟨_, rfl⟩
  refine ⟨3600 + 2 * C ^ 2 + 6 * C + 72 * N₀ + ⌈x⌉₊, by omega, fun t ht => ?_⟩
  intro d r ns Nc ρ₀ A A₀ θ Λ hd hr hns hNc hρ₀ hA hA' hA₀ hθ0 hθ hΛ0 hΛ
  have ht1 : 1 ≤ t := by omega
  have hT1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hxt : x ≤ t := (Nat.le_ceil x).trans (by exact_mod_cast (by omega : ⌈x⌉₊ ≤ t))
  have hpos : 0 ≤ 3 * ξ * (4 + 6 * N₀ * (2 * (C : ℝ) + 1) ^ 2 + C + 3) := by positivity
  have hx1 : 145 * (C : ℝ) + 1 / (3 * ξ) + 3 ≤ t := by linarith
  have hx2 : 3 * ξ * (4 + 6 * N₀ * (2 * (C : ℝ) + 1) ^ 2 + C + 3) ≤ t := by linarith
  have hx3 : 61 * (C : ℝ) + 1 / (3 * ξ) + 1 ≤ t := by linarith
  have hℓ : ((t ^ 3 : ℕ) : ℝ) = (t : ℝ) ^ 3 := by push_cast; rfl
  obtain ⟨c1, c2, c3, c4⟩ := classes_le ht1 (by omega) (by omega) hd hns hNc hρ₀
  have hk : ((ns * (Nc + 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 8 := by exact_mod_cast c1
  have hkpd : ns * (Nc + 1) * patchDiam (t ^ 3) d ≤ t ^ 12 := by
    calc _ ≤ t ^ 8 * t ^ 4 := Nat.mul_le_mul c1 c2
      _ = t ^ 12 := by ring
  have h12 : t ^ 2 ≤ t ^ 12 := Nat.pow_le_pow_right ht1 (by norm_num)
  have hρ₀' : ρ₀ ≤ t ^ 12 := by
    refine hρ₀.trans (le_trans ?_ h12)
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have n1 := conjExp_le (d := d) (ℓ := t ^ 3) (by omega) c1 rfl hkpd hρ₀'
  have n2 := conjExp_le (d := d) (ℓ := t ^ 3) (by omega) c1 rfl hkpd
    (c2.trans (Nat.pow_le_pow_right ht1 (by norm_num)))
  obtain ⟨l1, l2⟩ := letters_le hC1 hξ hT1 hx3 hA hA' hA₀ (N₀ := N₀) (d := d) hk
    (by exact_mod_cast n1) (by exact_mod_cast n2) hℓ
  refine ⟨Nat.one_le_pow _ _ ht1, ?_, low_digits_le hC1 hξ hT1 hx1 hA hA' hθ0 hθ hk hℓ, c3, c4, l1, l2,
    Real.one_le_exp (by positivity), corrBound_mul_le hC1 hξ hT1 hx2 (by exact_mod_cast hd) hℓ hΛ0 hΛ,
    Nat.one_le_pow _ _ ht1, ?_, fun Nw => crossing_le ht1 (by omega)⟩
  · have h1 : C * t ≤ C * t ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) t)
    calc 4 * d + 2 * r ≤ 6 * C * t ^ 2 := by
          have : 6 * C * t ^ 2 = 4 * (C * t ^ 2) + 2 * (C * t ^ 2) := by ring
          omega
      _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ 3 := by ring
  · exact (Nat.pow_le_pow_right ht1 (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by norm_num))

end AssemblyNumbers

/-! ### The weights of the low digits -/

namespace InputShape
variable {L R : ℕ} [NeZero L] {b : ℝ} {p : ℕ} (𝒮 : InputShape L R b p)

/-- The weights of the low digits for another offset `p'`: the digit of weight `2^{-j}` has the weight
`2^{j - p'}`. -/
def weightsAt (p' : ℕ) (j : 𝒮.bits.J) : ℝ := 2 ^ (p - j.1.2 - p')

variable {𝒮}

/-- The low digits change the Hamiltonian little also for the larger weights with the offset `p' ≤ p₂`. -/
theorem lowLE_ham {p' : ℕ} (h : p' ≤ 𝒮.p₂) : 𝒮.ham.LowLE (𝒮.weightsAt p') (lowBound R p p') := fun Z u =>
  digitNorm_low_le { 𝒮 with p₂ := p', p₂_le := h.trans 𝒮.p₂_le } Z u

/-- The comparison of the two weights. -/
theorem R_le_weightsAt {p' : ℕ} (h : p' ≤ 𝒮.p₂) (j : 𝒮.bits.J) :
    𝒮.bits.R j ≤ (1 / 2) ^ (𝒮.p₂ - p') * 𝒮.weightsAt p' j := by
  have h1 := j.2
  have h2 := 𝒮.p₂_le
  have e : p - (j.1.2 : ℕ) - p' = (p - j.1.2 - 𝒮.p₂) + (𝒮.p₂ - p') := by omega
  change (2 : ℝ) ^ (p - (j.1.2 : ℕ) - 𝒮.p₂) ≤ _
  rw [weightsAt, e, pow_add, mul_left_comm, ← mul_pow]
  norm_num

end InputShape

namespace AssemblyNumbers

/-! ### The numbers of digits -/

/-- Powers of two are larger than all powers. -/
theorem exists_pow_le_two_pow (C : ℝ) (e : ℕ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → C * (t : ℝ) ^ e ≤ 2 ^ t := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt e (one_lt_two (α := ℝ))
  have h2 := (h1.const_mul C).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  obtain ⟨t₀, h3⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max 1 t₀, le_max_left _ _, fun t ht => ?_⟩
  have h4 := h3 t ((le_max_right _ _).trans ht)
  have h5 : (0 : ℝ) < 2 ^ t := by positivity
  rw [← mul_div_assoc, div_lt_one h5] at h4
  exact h4.le

/-- **The numbers of digits.** The offset for the large weights is `t`, the offset `p₂` of the weights in
`digitNorm` is `t + 2 t^12`, and `p₁ = p₂ + t^46` digits are read from tables. Then the low digits have a
small influence for the large weights, and the comparison of the weights gives the factor `e^(-t^12)`. -/
theorem exists_digit_numbers (R p₀ K : ℕ) (C : ℝ) (hC : 0 ≤ C) : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ p : ℕ,
    (p : ℝ) ≤ C * (t : ℝ) ^ K → p₀ ≤ t + 2 * t ^ 12 + t ^ 46 ∧
      InputShape.lowBound R p t * (C * (t : ℝ) ^ 2) ≤ 1 ∧
      ((1 / 2 : ℝ)) ^ (t + 2 * t ^ 12 - t) ≤ Real.exp (-(t : ℝ) ^ 12) := by
  obtain ⟨t₀, h1, h2⟩ := exists_pow_le_two_pow (2 ^ (3 * ballCard R + 2) * C * C) (K + 2)
  refine ⟨t₀ + p₀, by omega, fun t ht p hp => ⟨by omega, ?_, ?_⟩⟩
  · have h3 := h2 t (by omega)
    have h4 : (0 : ℝ) < 2 ^ t := by positivity
    rw [InputShape.lowBound, div_mul_eq_mul_div, div_le_one h4]
    refine le_trans ?_ h3
    calc (2 : ℝ) ^ (3 * ballCard R + 2) * p * (C * (t : ℝ) ^ 2) ≤
          2 ^ (3 * ballCard R + 2) * (C * (t : ℝ) ^ K) * (C * (t : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  · rw [Nat.add_sub_cancel_left, one_div, inv_pow, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (exp_le_two_pow ?_)
    push_cast
    exact le_rfl

/-- **The sizes of the circuits for the input digits.** The local functions depend on the bits in sets of
diameter `4 t^40`. Their norms `A` and the coefficients `P` are at most `e^(C t^(K+45))`, and there are at
most `e^(C t^(K-1) (1 + log t))` words with at most `C t^(K-1)` letters. Then all numbers in `LocalSizes` can
be chosen, and the number of gates is at most `e^(C' t^(K-1) (1 + log t))`. -/
theorem exists_input_sizes (R c : ℕ) (b : ℝ) {K : ℕ} (hK : 127 ≤ K) {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ {L : ℕ} [NeZero L] {p : ℕ} (𝒮 : InputShape L R b p) {t m N q : ℕ} {A P : ℝ}, 1 ≤ t →
      𝒮.p₂ = t + 2 * t ^ 12 → 𝒮.p₁ = t + 2 * t ^ 12 + t ^ 46 → (p : ℝ) ≤ C * (t : ℝ) ^ K →
      (∀ y, #{f | 𝒮.posLabel f = y} ≤ c) →
      A ≤ Real.exp (C * (t : ℝ) ^ (K + 45)) → P ≤ Real.exp (C * (t : ℝ) ^ (K + 45)) →
      (m : ℝ) ≤ Real.exp (C * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) → (N : ℝ) ≤ C * (t : ℝ) ^ (K - 1) →
      (q : ℝ) ≤ C * (t : ℝ) ^ K →
      ∃ a b' l D ϱ : ℕ, LocalSizes 𝒮.bits (4 * t ^ 40) A P m N a b' D l ϱ (q + 7) ∧
        (localCost m N a b' D l 2 q : ℝ) ≤ Real.exp (C' * (t : ℝ) ^ (K - 1) * (1 + Real.log t)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ (3 * ballCard R + 1) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C + 81 * (c + B * (6 + ⌈b⌉₊) : ℕ) + 81 * B * C := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ≤ 81 * (c + B * (6 + ⌈b⌉₊) : ℕ) := by positivity
  have h0' : (0 : ℝ) ≤ 81 * B * C := by positivity
  have hCC : C ≤ C₁ := by linarith
  obtain ⟨C', hC', h⟩ := exists_localSizes (K := K) (by omega) 45 (K + 80) (hC.trans hCC)
  refine ⟨C', hC', fun {L} _ {p} 𝒮 {t m N q A P} ht hp₂ hp₁ hp hc hA hP hm hN hq => ?_⟩
  have hT1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg hT1]
  have hmono : ∀ j : ℕ, C * (t : ℝ) ^ j ≤ C₁ * (t : ℝ) ^ j := fun j => by gcongr
  have hbox : (2 * (4 * t ^ 40) + 1) ^ 2 ≤ 81 * t ^ 80 := by
    have h1 : 1 ≤ t ^ 40 := Nat.one_le_pow _ _ ht
    calc _ ≤ (9 * t ^ 40) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 81 * t ^ 80 := by ring
  obtain ⟨a, ha⟩ : ∃ a, a = (2 * (4 * t ^ 40) + 1) ^ 2 * (c + B * (𝒮.p₁ + ⌈b⌉₊ + 2)) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = (2 * (4 * t ^ 40) + 1) ^ 2 * (B * p) := ⟨_, rfl⟩
  have ha1 : (a : ℝ) ≤ C₁ * (t : ℝ) ^ (K - 1) := by
    have h1 : a ≤ 81 * (c + B * (6 + ⌈b⌉₊)) * t ^ (K - 1) := by
      have h2 : 1 ≤ t ^ 46 := Nat.one_le_pow _ _ ht
      have h3 : t ≤ t ^ 46 := Nat.le_self_pow (by norm_num) t
      have h4 : t ^ 12 ≤ t ^ 46 := Nat.pow_le_pow_right ht (by norm_num)
      have h5 : 𝒮.p₁ + ⌈b⌉₊ + 2 ≤ (6 + ⌈b⌉₊) * t ^ 46 := by
        rw [hp₁]
        have : ⌈b⌉₊ ≤ ⌈b⌉₊ * t ^ 46 := Nat.le_mul_of_pos_right _ h2
        rw [Nat.add_mul]
        omega
      have h6 : c + B * (𝒮.p₁ + ⌈b⌉₊ + 2) ≤ (c + B * (6 + ⌈b⌉₊)) * t ^ 46 := by
        calc _ ≤ c * t ^ 46 + B * ((6 + ⌈b⌉₊) * t ^ 46) :=
              Nat.add_le_add (Nat.le_mul_of_pos_right _ h2) (Nat.mul_le_mul_left _ h5)
          _ = _ := by ring
      calc a ≤ 81 * t ^ 80 * ((c + B * (6 + ⌈b⌉₊)) * t ^ 46) := by rw [ha]; exact Nat.mul_le_mul hbox h6
        _ = 81 * (c + B * (6 + ⌈b⌉₊)) * t ^ 126 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega))
    calc (a : ℝ) ≤ ((81 * (c + B * (6 + ⌈b⌉₊)) * t ^ (K - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 81 * (c + B * (6 + ⌈b⌉₊) : ℕ) * (t : ℝ) ^ (K - 1) := by push_cast; ring
      _ ≤ _ := by gcongr; linarith
  have hb1 : (b' : ℝ) ≤ C₁ * (t : ℝ) ^ (K + 80) := by
    have h1 : b' ≤ 81 * t ^ 80 * (B * p) := by rw [hb']; exact Nat.mul_le_mul_right _ hbox
    calc (b' : ℝ) ≤ ((81 * t ^ 80 * (B * p) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 81 * (t : ℝ) ^ 80 * (B * p) := by push_cast; ring
      _ ≤ 81 * (t : ℝ) ^ 80 * (B * (C * (t : ℝ) ^ K)) := by gcongr
      _ = 81 * B * C * (t : ℝ) ^ (K + 80) := by ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨l, D, h1, h2, h3, h4, h5, h6, h7⟩ := h (ϱ := t ^ 46) ht
    (hA.trans (Real.exp_le_exp.mpr (hmono _))) (hP.trans (Real.exp_le_exp.mpr (hmono _)))
    (hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmono _) hlog))) (hN.trans (hmono _)) ha1 hb1
    (hq.trans (hmono _)) le_rfl
  refine ⟨a, b', l, D, t ^ 46, ⟨fun Q hQ => ?_, fun Q hQ => ?_, h1, h2, h3, h4, h5, fun j => ?_, by omega⟩,
    h7⟩
  · rw [ha, hB]
    exact (InputShape.card_bitsAt_le hc Q).trans (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE hQ))
  · rw [hb', hB]
    exact (InputShape.card_digitsAt_le Q).trans (Nat.mul_le_mul_right _ (GateBlocks.card_le_of_diamLE hQ))
  · refine le_trans ?_ (InputShape.two_pow_le_weight j)
    exact pow_le_pow_right₀ one_le_two (by omega)

end AssemblyNumbers
end LocalExpectations
