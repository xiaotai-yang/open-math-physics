import LocalExpectations.LabelInfluence

/-!
# The influence of a label with three constants

`LocalInfluence pos Λ π` (Eq. (41)) uses one number `Λ` for three different quantities: the change of
`log π` under a change of one label, the prefactor of the mixed differences, and the length of their decay.
For the labels of a local instrument the first and the last are powers of the given numbers, while the
prefactor is exponential in them. This file keeps them apart.

* `LocalInfluence₃ pos T C₁ C π`: single differences at most `T`, mixed differences at most
  `C₁ e^{-dist/C}`.
* `influenceT`, `influenceC₁`: the explicit constants of Lemma 5 for an instrument with at most `k` rounds of
  steps of diameter at most `r`, at most `N₀` registers at a site, weights at least `κ`, and clusters with the
  length `C`.
* `Instrument.localInfluence₃`: Lemma 5 with these constants (the proof of `exists_localInfluence`).
  `Instrument.abs_log_weight_update_le` is its part on single labels, which needs no clusters.
* `influenceT_le`, `log_influenceC₁_le`: if `κ ≥ e^{-m^e}` and `k, r, N₀, C ≤ m^e` for some `m ≥ 2`, then
  `T ≤ m^{7e+5}` and `log C₁ ≤ m^{11e+10}`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### Three constants -/

section Three
variable {L : ℕ} {I 𝒜 : Type*} [DecidableEq I]

/-- **Eq. (41) with three constants.** A change of one label changes `log π` by at most `T`, and the mixed
difference for changes of two different labels is at most `C₁ e^{-dist / C}`. -/
structure LocalInfluence₃ (pos : I → Site L) (T C₁ C : ℝ) (π : (I → 𝒜) → ℝ) : Prop where
  weight_pos : ∀ z, 0 < π z
  single : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T
  mixed : ∀ i j, i ≠ j → ∀ z a b, |Real.log (π (Function.update (Function.update z i a) j b)) -
    Real.log (π (Function.update z i a)) - Real.log (π (Function.update z j b)) + Real.log (π z)| ≤
      C₁ * Real.exp (-(Site.dist (pos i) (pos j) / C))

variable {pos : I → Site L} {T C₁ C : ℝ} {π : (I → 𝒜) → ℝ}

/-- The single differences are at least zero, so `T ≥ 0` as soon as there is a label. -/
theorem LocalInfluence₃.T_nonneg [Nonempty I] [Nonempty 𝒜] (h : LocalInfluence₃ pos T C₁ C π) : 0 ≤ T := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty 𝒜›
  exact (abs_nonneg _).trans (h.single i (fun _ => a) a)

/-- **Eq. (41) from three constants**, with the one constant `T + C₁ + C`. -/
theorem LocalInfluence₃.localInfluence [NeZero L] (h : LocalInfluence₃ pos T C₁ C π) (hT : 0 ≤ T)
    (hC₁ : 0 ≤ C₁) (hC : 0 < C) : LocalInfluence pos (T + C₁ + C) π := by
  refine LocalInfluence.of_exp (C := T + C₁) (c := 1 / C) (by positivity) h.weight_pos
    (fun i z a => (h.single i z a).trans (by linarith)) (fun i j hij z a b => ?_) (by linarith)
    (by rw [one_div_one_div]; linarith)
  refine (h.mixed i j hij z a b).trans ?_
  have e : -(Site.dist (pos i) (pos j) / C) = -(1 / C * Site.dist (pos i) (pos j)) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Three

/-! ### The constants of Lemma 5 -/

namespace InfluenceSized

/-- The reach `(k + 1) r` of the steps near a site. -/
def reach (k r : ℕ) : ℕ := (k + 1) * r

/-- The number of registers within the reach of a site. -/
def nearCount (N₀ k r : ℕ) : ℕ := N₀ * (2 * reach k r + 1) ^ 2

/-- A bound for the number of steps near a site. -/
def stepCount (N₀ k r : ℕ) : ℕ := k * nearCount N₀ k r

end InfluenceSized

open InfluenceSized

/-- **The bound of the single differences**: `K log (1 / κ)`, where `K` bounds the number of steps near a
site. -/
def influenceT (κ : ℝ) (N₀ k r : ℕ) : ℝ := stepCount N₀ k r * Real.log (1 / κ)

/-- **The prefactor of the mixed differences**: `(2 T + (8 + 4 T) U) e^{2 R / C}` with
`U = C N² κ^{-2K}`. -/
def influenceC₁ (κ C : ℝ) (N₀ k r : ℕ) : ℝ :=
  (2 * influenceT κ N₀ k r + (8 + 4 * influenceT κ N₀ k r) *
    (C * nearCount N₀ k r * nearCount N₀ k r / (κ ^ stepCount N₀ k r) ^ 2)) * Real.exp (2 * reach k r / C)

/-! ### Lemma 5 with three constants -/

section Lemma
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {L : ℕ} [NeZero L] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ} {Ph : Type*} [Fintype Ph]

/-- The number of steps near a site is at most `stepCount N₀ k r`. -/
theorem Instrument.length_near_le_stepCount (𝒮 : Instrument W q pos Fl κ r) {k N₀ : ℕ}
    (hk : 𝒮.rounds.length ≤ k) (hreg : ∀ x, #{w | pos w = x} ≤ N₀) (x : Site L) :
    (nearPart pos r {x} 𝒮.rounds).length ≤ stepCount N₀ k r := by
  have hkr : (𝒮.rounds.length + 1) * r ≤ reach k r := Nat.mul_le_mul_right r (by omega)
  exact (𝒮.goodRounds.length_near_le (R := reach k r) ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans hkr)
    (card_near_le hreg x (reach k r))).trans (Nat.mul_le_mul_right _ hk)

/-- **The influence of one label**, without any condition on correlations. -/
theorem Instrument.abs_log_weight_update_le (𝒮 : Instrument W q pos Fl κ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {k N₀ : ℕ} (hk : 𝒮.rounds.length ≤ k) (hreg : ∀ x, #{w | pos w = x} ≤ N₀) {M : Matrix (Word W q) Ph ℂ}
    (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (hM0 : M ≠ 0) (i : Fl) (z : Fl → Fin q)
    (a : Fin q) :
    |Real.log (𝒮.weight M (Function.update z i a)) - Real.log (𝒮.weight M z)| ≤ influenceT κ N₀ k r :=
  𝒮.abs_log_weight_sub_le hκ hκ1 hM hM0 (𝒮.length_near_le_stepCount hk hreg) i z a

/-- **Lemma 5 with three constants.** If the vectors in which the steps near at most two sites are left out
have correlations that decay with the length `C`, then the weights of the labels satisfy Eq. (41) with the
single bound `influenceT`, the prefactor `influenceC₁` and the length `C`. -/
theorem Instrument.localInfluence₃ (𝒮 : Instrument W q pos Fl κ r) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {C : ℝ}
    (hC : 0 < C) {k N₀ : ℕ} (hk : 𝒮.rounds.length ≤ k) (hreg : ∀ x, #{w | pos w = x} ≤ N₀)
    {M : Matrix (Word W q) Ph ℂ} (hM : ∀ p ∈ 𝒮.rounds.flatten, blankProj p.blank * M = M) (hM0 : M ≠ 0)
    (hcl : ∀ X₀ : Finset (Site L), #X₀ ≤ 2 → ∀ z, Clusters pos C (𝒮.partialOut M X₀ z)) :
    LocalInfluence₃ (fun i : Fl => pos i) (influenceT κ N₀ k r) (influenceC₁ κ C N₀ k r) C (𝒮.weight M) := by
  obtain ⟨R, hR⟩ : ∃ R, R = reach k r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = nearCount N₀ k r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = stepCount N₀ k r := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = influenceT κ N₀ k r := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = C * N * N / (κ ^ K) ^ 2 := ⟨_, rfl⟩
  have hC₁ : influenceC₁ κ C N₀ k r = (2 * T + (8 + 4 * T) * U) * Real.exp (2 * R / C) := by
    rw [influenceC₁, hT, hU, hN, hK, hR]
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hκ).mpr hκ1)
  have hT0 : 0 ≤ T := by rw [hT, influenceT]; exact mul_nonneg (Nat.cast_nonneg _) hlog
  have hκK : 0 < κ ^ K := pow_pos hκ K
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hkr : (𝒮.rounds.length + 1) * r ≤ R := hR ▸ Nat.mul_le_mul_right r (by omega)
  have hlen : ∀ x, (nearPart pos r {x} 𝒮.rounds).length ≤ K := fun x =>
    hK ▸ 𝒮.length_near_le_stepCount hk hreg x
  have hcard : ∀ x, #(univ.filter fun w => ∃ y ∈ ({x} : Finset (Site L)), Site.dist (pos w) y ≤ R) ≤ N :=
    fun x => by rw [hN, nearCount, ← hR]; exact card_near_le hreg x R
  have hreg' : ∀ x, #(stepRegion (nearPart pos r {x} 𝒮.rounds)) ≤ N := fun x =>
    (card_le_card fun w hw => by
      obtain ⟨p, hp, hwp⟩ := mem_stepRegion.mp hw
      obtain ⟨y, hy, hd⟩ := 𝒮.goodRounds.near_region p hp w hwp
      exact mem_filter.mpr ⟨mem_univ w, y, hy, hd.trans hkr⟩).trans (hcard x)
  have hsingle : ∀ (i : Fl) (z : Fl → Fin q) (a : Fin q),
      |Real.log (𝒮.weight M (Function.update z i a)) - Real.log (𝒮.weight M z)| ≤ T := fun i z a =>
    hT ▸ 𝒮.abs_log_weight_update_le hκ hκ1 hk hreg hM hM0 i z a
  rw [hC₁, ← hT]
  refine ⟨𝒮.weight_pos hκ hM hM0, hsingle, fun i j hij z a b => ?_⟩
  show _ ≤ _ * Real.exp (-(Site.dist (pos i) (pos j) / C))
  have htriv := abs_sub_le_of_two (hsingle j (Function.update z i a) b) (hsingle j z b)
  have hC₁e : (2 * T + (8 + 4 * T) * U) * Real.exp (2 * R / C) * Real.exp (-(Site.dist (pos i) (pos j) / C)) =
      (2 * T + (8 + 4 * T) * U) * Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hC₁e]
  by_cases hnear : Site.dist (pos i) (pos j) ≤ 2 * R
  · have h1 : (1 : ℝ) ≤ Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) :=
      Real.one_le_exp (div_nonneg (by
        have : (Site.dist (pos i) (pos j) : ℝ) ≤ 2 * R := by exact_mod_cast hnear
        linarith) hC.le)
    have h2 : 0 ≤ (8 + 4 * T) * U := by positivity
    calc _ ≤ 2 * T := htriv
      _ ≤ (2 * T + (8 + 4 * T) * U) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · obtain ⟨e, he⟩ : ∃ e, e = Real.exp ((2 * R - Site.dist (pos i) (pos j)) / C) := ⟨_, rfl⟩
    have he0 : 0 < e := he ▸ Real.exp_pos _
    rw [← he]
    have hTe : 0 ≤ T * e := by positivity
    have hUe : 0 ≤ U * e := by positivity
    have hTU : 0 ≤ T * (U * e) := by positivity
    by_cases hsmall : U * e ≤ 1 / 2
    · have h3 := 𝒮.abs_mixed_le hκ hκ1 hC hM hM0 hkr hlen hreg' hcl hij (not_le.mp hnear) z a b
        (by rw [← hU, ← he]; exact hsmall)
      rw [← hU, ← he] at h3
      refine h3.trans ?_
      nlinarith
    · have h4 := not_le.mp hsmall
      refine htriv.trans ?_
      nlinarith

end Lemma

/-! ### The sizes of the constants -/

namespace InfluenceSized

theorem pow_mul_eq (m : ℝ) (e j : ℕ) : m ^ (j * e) = (m ^ e) ^ j := by rw [← pow_mul, mul_comm]

/-- A crude bound: `x ≤ e^x`. -/
theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- The numbers of Lemma 5 are powers of `X = m^e`. -/
theorem counts_le {X : ℝ} {N₀ k r : ℕ} (hX : 1 ≤ X) (hk : (k : ℝ) ≤ X) (hr : (r : ℝ) ≤ X)
    (hN₀ : (N₀ : ℝ) ≤ X) : (reach k r : ℝ) ≤ 2 * X ^ 2 ∧ (nearCount N₀ k r : ℝ) ≤ 25 * X ^ 5 ∧
      (stepCount N₀ k r : ℝ) ≤ 25 * X ^ 6 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hR : (reach k r : ℝ) ≤ 2 * X ^ 2 := by
    rw [reach]
    push_cast
    calc ((k : ℝ) + 1) * r ≤ (X + 1) * X := mul_le_mul (by linarith) hr hr0 (by linarith)
      _ ≤ 2 * X ^ 2 := by nlinarith
  have hR0 : (0 : ℝ) ≤ reach k r := Nat.cast_nonneg _
  have hN : (nearCount N₀ k r : ℝ) ≤ 25 * X ^ 5 := by
    rw [nearCount]
    push_cast
    have h1 : 2 * (reach k r : ℝ) + 1 ≤ 5 * X ^ 2 := by nlinarith
    have h2 : (2 * (reach k r : ℝ) + 1) ^ 2 ≤ (5 * X ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc (N₀ : ℝ) * (2 * (reach k r : ℝ) + 1) ^ 2 ≤ X * (5 * X ^ 2) ^ 2 :=
          mul_le_mul hN₀ h2 (by positivity) (by linarith)
      _ = 25 * X ^ 5 := by ring
  refine ⟨hR, hN, ?_⟩
  rw [stepCount]
  push_cast
  calc (k : ℝ) * (nearCount N₀ k r : ℝ) ≤ X * (25 * X ^ 5) :=
        mul_le_mul hk hN (Nat.cast_nonneg _) (by linarith)
    _ = 25 * X ^ 6 := by ring

/-- `log (1 / κ) ≤ X` if `κ ≥ e^{-X}`. -/
theorem log_inv_le {κ X : ℝ} (hκ : Real.exp (-X) ≤ κ) : Real.log (1 / κ) ≤ X := by
  rw [one_div, Real.log_inv, neg_le]
  have := Real.log_le_log (Real.exp_pos _) hκ
  rwa [Real.log_exp] at this

theorem single_le {κ X : ℝ} {N₀ k r : ℕ} (hX : 1 ≤ X) (hκ : Real.exp (-X) ≤ κ) (hκ1 : κ ≤ 1)
    (hk : (k : ℝ) ≤ X) (hr : (r : ℝ) ≤ X) (hN₀ : (N₀ : ℝ) ≤ X) : influenceT κ N₀ k r ≤ 25 * X ^ 7 := by
  obtain ⟨-, -, hK⟩ := counts_le hX hk hr hN₀
  have hκ0 : 0 < κ := (Real.exp_pos _).trans_le hκ
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hκ0).mpr hκ1)
  calc influenceT κ N₀ k r = (stepCount N₀ k r : ℝ) * Real.log (1 / κ) := rfl
    _ ≤ 25 * X ^ 6 * X := mul_le_mul hK (log_inv_le hκ) hlog (by positivity)
    _ = 25 * X ^ 7 := by ring

end InfluenceSized

open InfluenceSized

/-- **The single bound is a power of `m`**: `T ≤ m^{7e+5}` if `κ ≥ e^{-m^e}` and `k, r, N₀ ≤ m^e`. -/
theorem influenceT_le {κ : ℝ} {m e N₀ k r : ℕ} (hm : 2 ≤ m) (hκ : Real.exp (-(m : ℝ) ^ e) ≤ κ) (hκ1 : κ ≤ 1)
    (hk : k ≤ m ^ e) (hr : r ≤ m ^ e) (hN₀ : N₀ ≤ m ^ e) : influenceT κ N₀ k r ≤ (m : ℝ) ^ (7 * e + 5) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hX : (1 : ℝ) ≤ (m : ℝ) ^ e := one_le_pow₀ (by linarith)
  have h := single_le hX hκ hκ1 (by exact_mod_cast hk) (by exact_mod_cast hr) (by exact_mod_cast hN₀)
  have h25 : (25 : ℝ) ≤ (m : ℝ) ^ 5 := by
    calc (25 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hm2 5
  refine h.trans ?_
  rw [show 7 * e + 5 = 5 + 7 * e by ring, pow_add, pow_mul_eq]
  exact mul_le_mul_of_nonneg_right h25 (by positivity)

/-- **The prefactor of the mixed differences is exponential in a power of `m`**: `log C₁ ≤ m^{11e+10}` if
`κ ≥ e^{-m^e}`, `1 ≤ C ≤ m^e` and `k, r, N₀ ≤ m^e`. -/
theorem log_influenceC₁_le {κ C : ℝ} {m e N₀ k r : ℕ} (hm : 2 ≤ m) (hκ : Real.exp (-(m : ℝ) ^ e) ≤ κ)
    (hκ1 : κ ≤ 1) (hC : 1 ≤ C) (hCm : C ≤ (m : ℝ) ^ e) (hk : k ≤ m ^ e) (hr : r ≤ m ^ e) (hN₀ : N₀ ≤ m ^ e) :
    Real.log (influenceC₁ κ C N₀ k r) ≤ (m : ℝ) ^ (11 * e + 10) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ (m : ℝ) ^ e := by exact_mod_cast hk
  have hr' : (r : ℝ) ≤ (m : ℝ) ^ e := by exact_mod_cast hr
  have hN₀' : (N₀ : ℝ) ≤ (m : ℝ) ^ e := by exact_mod_cast hN₀
  set X := (m : ℝ) ^ e with hXdef
  have hX : 1 ≤ X := one_le_pow₀ (by linarith)
  obtain ⟨hR, hN, hK⟩ := counts_le hX hk' hr' hN₀'
  have hκ0 : 0 < κ := (Real.exp_pos _).trans_le hκ
  have hlog : 0 ≤ Real.log (1 / κ) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hκ0).mpr hκ1)
  have hlog' := log_inv_le hκ
  set T := influenceT κ N₀ k r with hTdef
  have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hlog
  have hT := single_le hX hκ hκ1 hk' hr' hN₀'
  set N := (nearCount N₀ k r : ℝ) with hNdef
  set K := stepCount N₀ k r with hKdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the factor `U = C N² κ^{-2K}`
  have hκK : ((κ ^ K) ^ 2)⁻¹ = Real.exp (2 * K * Real.log (1 / κ)) := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hκ0 (K * 2)), ← Real.exp_neg, Real.log_pow, one_div, Real.log_inv]
    congr 1
    push_cast
    ring
  set U := C * N * N / (κ ^ K) ^ 2 with hUdef
  have hU0 : 0 ≤ U := by rw [hUdef]; positivity
  have hU : U ≤ Real.exp (625 * X ^ 11 + 50 * X ^ 7) := by
    rw [hUdef, div_eq_mul_inv, hκK, Real.exp_add]
    have h1 : C * N * N ≤ Real.exp (625 * X ^ 11) := by
      refine le_trans ?_ (le_exp_self _)
      calc C * N * N ≤ X * (25 * X ^ 5) * (25 * X ^ 5) := by
            gcongr
        _ = 625 * X ^ 11 := by ring
    have h2 : Real.exp (2 * K * Real.log (1 / κ)) ≤ Real.exp (50 * X ^ 7) := by
      refine Real.exp_le_exp.mpr ?_
      calc 2 * (K : ℝ) * Real.log (1 / κ) ≤ 2 * (25 * X ^ 6) * X := by gcongr
        _ = 50 * X ^ 7 := by ring
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  -- the bracket
  have hA : 2 * T + (8 + 4 * T) * U ≤ Real.exp (9 + 6 * T + (625 * X ^ 11 + 50 * X ^ 7)) := by
    have h1 : 2 * T + (8 + 4 * T) * U ≤ (8 + 6 * T) * (1 + U) := by nlinarith
    have h2 : 8 + 6 * T ≤ Real.exp (8 + 6 * T) := le_exp_self _
    have h3 : 1 + U ≤ Real.exp (1 + (625 * X ^ 11 + 50 * X ^ 7)) := by
      have h4 := Real.one_le_exp (show 0 ≤ 625 * X ^ 11 + 50 * X ^ 7 by positivity)
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_add]
      nlinarith
    calc 2 * T + (8 + 4 * T) * U ≤ (8 + 6 * T) * (1 + U) := h1
      _ ≤ Real.exp (8 + 6 * T) * Real.exp (1 + (625 * X ^ 11 + 50 * X ^ 7)) :=
          mul_le_mul h2 h3 (by linarith) (Real.exp_pos _).le
      _ = Real.exp (9 + 6 * T + (625 * X ^ 11 + 50 * X ^ 7)) := by rw [← Real.exp_add]; ring_nf
  have hE : Real.exp (2 * reach k r / C) ≤ Real.exp (4 * X ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hR0 : (0 : ℝ) ≤ reach k r := Nat.cast_nonneg _
    calc 2 * (reach k r : ℝ) / C ≤ 2 * (reach k r : ℝ) := div_le_self (by linarith) hC
      _ ≤ 4 * X ^ 2 := by linarith
  have hC₁ : influenceC₁ κ C N₀ k r ≤ Real.exp (9 + 6 * T + (625 * X ^ 11 + 50 * X ^ 7) + 4 * X ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul hA hE (Real.exp_pos _).le (Real.exp_pos _).le
  have hfin : 9 + 6 * T + (625 * X ^ 11 + 50 * X ^ 7) + 4 * X ^ 2 ≤ (m : ℝ) ^ (11 * e + 10) := by
    have h7 : X ^ 7 ≤ X ^ 11 := pow_le_pow_right₀ hX (by norm_num)
    have h2 : X ^ 2 ≤ X ^ 11 := pow_le_pow_right₀ hX (by norm_num)
    have h0 : 1 ≤ X ^ 11 := one_le_pow₀ hX
    have h10 : (838 : ℝ) ≤ (m : ℝ) ^ 10 := by
      calc (838 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hm2 10
    rw [show 11 * e + 10 = 10 + 11 * e by ring, pow_add, pow_mul_eq]
    nlinarith
  have hC₁0 : 0 ≤ influenceC₁ κ C N₀ k r := by
    unfold influenceC₁
    have : 0 ≤ (8 + 4 * T) * U := mul_nonneg (by linarith) hU0
    positivity
  rcases hC₁0.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp h0]
    exact hC₁.trans (Real.exp_le_exp.mpr hfin)

end LocalExpectations
