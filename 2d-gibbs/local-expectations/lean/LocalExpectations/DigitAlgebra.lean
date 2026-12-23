import LocalExpectations.LocalWords
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The digit norm is an algebra norm

A function of low digits `y : J → Bool` with values in a normed algebra is a polynomial of degree one in every
digit, `f y = ∑ T ⊆ supp y, digitCoeff f T`. The norm `digitNorm R f` is the sum of the norms of the coefficients
with weights `∏ j ∈ T, R j`. For `R ≥ 1` it is submultiplicative. So the functions of the digits form a Banach
algebra `DigitFun`, and power series can be used in it:
* `digitNorm_exp_le`: exponentials;
* `digitNorm_inv_le`: inverses, if the digits change the function little;
* `exists_digitNorm_sqrt`: square roots of positive elements.

The conclusions are stated for functions, so that the type `DigitFun` does not appear in other files.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Finset

namespace LocalExpectations

/-! ### Coefficients -/

section Mobius
variable {J E : Type*} [DecidableEq J] [AddCommGroup E]

/-- The coefficients of a function of finite sets. -/
def mob (g : Finset J → E) (T : Finset J) : E := ∑ T' ∈ T.powerset, (-1 : ℤ) ^ (#T - #T') • g T'

theorem digitCoeff_eq_mob (f : (J → Bool) → E) (T : Finset J) :
    digitCoeff f T = mob (fun U => f fun j => decide (j ∈ U)) T := rfl

theorem mob_empty (g : Finset J → E) : mob g ∅ = g ∅ := by simp [mob]

theorem mob_insert (g : Finset J → E) {a : J} {T : Finset J} (ha : a ∉ T) :
    mob g (insert a T) = mob (fun U => g (insert a U)) T - mob g T := by
  rw [mob, sum_powerset_insert ha, add_comm, mob, mob, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    rw [card_insert_of_notMem ha, card_insert_of_notMem fun h => ha (mem_powerset.mp hU h), Nat.add_sub_add_right]
  · refine sum_congr rfl fun U hU => ?_
    have h := card_le_card (mem_powerset.mp hU)
    rw [card_insert_of_notMem ha, Nat.succ_sub h, pow_succ, mul_neg_one, neg_smul]

/-- **The expansion**: a function is the sum of its coefficients over the subsets. -/
theorem sum_mob (S : Finset J) (g : Finset J → E) : ∑ T ∈ S.powerset, mob g T = g S := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [mob_empty]
  | insert a S ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib, ← ih fun U => g (insert a U)]
    refine sum_congr rfl fun U hU => ?_
    rw [mob_insert g fun h => ha (mem_powerset.mp hU h), add_sub_cancel]

/-- The coefficients are determined by the expansion. -/
theorem mob_unique {g c : Finset J → E} (h : ∀ S, g S = ∑ T ∈ S.powerset, c T) (S : Finset J) : mob g S = c S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 := sum_mob S g
    rw [h S, ← add_sum_erase _ _ (mem_powerset_self S), ← add_sum_erase _ c (mem_powerset_self S),
      sum_congr rfl fun T hT => ih T ?_] at h1
    · exact add_right_cancel h1
    · obtain ⟨h2, h3⟩ := mem_erase.mp hT
      exact (mem_powerset.mp h3).ssubset_of_ne h2

theorem ind_supp [Fintype J] (y : J → Bool) : (fun j => decide (j ∈ univ.filter fun i => y i = true)) = y := by
  funext j; simp

/-- **A function of digits is the sum of its coefficients** over the sets of digits that are one. -/
theorem sum_digitCoeff [Fintype J] (f : (J → Bool) → E) (y : J → Bool) :
    ∑ T ∈ (univ.filter fun j => y j = true).powerset, digitCoeff f T = f y := by
  have h := sum_mob (univ.filter fun j => y j = true) fun U => f fun j => decide (j ∈ U)
  rwa [ind_supp y] at h

end Mobius

/-! ### Products -/

section Products
variable {J 𝔸 : Type*} [Fintype J] [DecidableEq J] [NormedRing 𝔸] {R : J → ℝ}

theorem digitCoeff_mul (f g : (J → Bool) → 𝔸) (T : Finset J) : digitCoeff (fun y => f y * g y) T =
    ∑ p : Finset J × Finset J with p.1 ∪ p.2 = T, digitCoeff f p.1 * digitCoeff g p.2 := by
  refine mob_unique (g := fun U => f (fun j => decide (j ∈ U)) * g fun j => decide (j ∈ U))
    (c := fun T => ∑ p : Finset J × Finset J with p.1 ∪ p.2 = T, digitCoeff f p.1 * digitCoeff g p.2)
    (fun S => ?_) T
  have h1 := sum_mob S fun U => f fun j => decide (j ∈ U)
  have h2 := sum_mob S fun U => g fun j => decide (j ∈ U)
  beta_reduce at h1 h2 ⊢
  rw [← h1, ← h2, sum_mul_sum, ← sum_product']
  have h3 : ∀ T ∈ S.powerset, ∑ p : Finset J × Finset J with p.1 ∪ p.2 = T, digitCoeff f p.1 * digitCoeff g p.2 =
      ∑ p ∈ S.powerset ×ˢ S.powerset with p.1 ∪ p.2 = T, digitCoeff f p.1 * digitCoeff g p.2 := fun T hT => by
    refine sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_powerset]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rw [← h] at hT
    exact ⟨subset_union_left.trans (mem_powerset.mp hT), subset_union_right.trans (mem_powerset.mp hT)⟩
  rw [sum_congr rfl h3, sum_fiberwise_of_maps_to (g := fun p : Finset J × Finset J => p.1 ∪ p.2)
    (f := fun p => digitCoeff f p.1 * digitCoeff g p.2)]
  · rfl
  · intro p hp
    obtain ⟨h4, h5⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset (mem_powerset.mp h4) (mem_powerset.mp h5))

/-- **The digit norm is submultiplicative.** -/
theorem digitNorm_mul_le (hR : ∀ j, 1 ≤ R j) (f g : (J → Bool) → 𝔸) :
    digitNorm R (fun y => f y * g y) ≤ digitNorm R f * digitNorm R g := by
  have h0 : ∀ T : Finset J, 0 ≤ ∏ j ∈ T, R j := fun T => prod_nonneg fun j _ => zero_le_one.trans (hR j)
  calc digitNorm R (fun y => f y * g y)
      ≤ ∑ T, ∑ p : Finset J × Finset J with p.1 ∪ p.2 = T,
          ((∏ j ∈ p.1, R j) * ‖digitCoeff f p.1‖) * ((∏ j ∈ p.2, R j) * ‖digitCoeff g p.2‖) := by
        refine sum_le_sum fun T _ => ?_
        rw [digitCoeff_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (h0 T)).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have h1 : ∏ j ∈ T, R j ≤ (∏ j ∈ p.1, R j) * ∏ j ∈ p.2, R j := by
          rw [← (mem_filter.mp hp).2, ← prod_union_inter]
          exact le_mul_of_one_le_right (h0 _) (Finset.one_le_prod fun j _ => hR j)
        calc (∏ j ∈ T, R j) * ‖digitCoeff f p.1 * digitCoeff g p.2‖
            ≤ ((∏ j ∈ p.1, R j) * ∏ j ∈ p.2, R j) * (‖digitCoeff f p.1‖ * ‖digitCoeff g p.2‖) :=
              mul_le_mul h1 (norm_mul_le _ _) (norm_nonneg _) (mul_nonneg (h0 _) (h0 _))
          _ = _ := by ring
    _ = ∑ p : Finset J × Finset J,
          ((∏ j ∈ p.1, R j) * ‖digitCoeff f p.1‖) * ((∏ j ∈ p.2, R j) * ‖digitCoeff g p.2‖) :=
        sum_fiberwise _ _ _
    _ = digitNorm R f * digitNorm R g := by
        rw [Fintype.sum_prod_type, digitNorm, digitNorm, sum_mul_sum]

theorem norm_le_digitNorm (hR : ∀ j, 1 ≤ R j) (f : (J → Bool) → 𝔸) (y : J → Bool) : ‖f y‖ ≤ digitNorm R f := by
  rw [← sum_digitCoeff f y]
  refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => norm_nonneg _).trans
    (sum_le_sum fun T _ => ?_))
  exact le_mul_of_one_le_left (norm_nonneg _) (Finset.one_le_prod fun j _ => hR j)

theorem digitCoeff_neg (f : (J → Bool) → 𝔸) (T : Finset J) : digitCoeff (fun y => -f y) T = -digitCoeff f T := by
  simp only [digitCoeff, smul_neg, sum_neg_distrib]

theorem digitNorm_neg (f : (J → Bool) → 𝔸) : digitNorm R (fun y => -f y) = digitNorm R f := by
  simp only [digitNorm, digitCoeff_neg, norm_neg]

theorem digitNorm_sub_le (hR : ∀ j, 1 ≤ R j) (f g : (J → Bool) → 𝔸) :
    digitNorm R (fun y => f y - g y) ≤ digitNorm R f + digitNorm R g := by
  have h := digitNorm_add_le hR f fun y => -g y
  rw [digitNorm_neg] at h
  simpa only [sub_eq_add_neg] using h

theorem digitNorm_eq_zero (hR : ∀ j, 1 ≤ R j) {f : (J → Bool) → 𝔸} (h : digitNorm R f = 0) (y : J → Bool) :
    f y = 0 := norm_le_zero_iff.mp ((norm_le_digitNorm hR f y).trans h.le)

theorem digitNorm_smul [NormedAlgebra ℂ 𝔸] (c : ℂ) (f : (J → Bool) → 𝔸) :
    digitNorm R (fun y => c • f y) = ‖c‖ * digitNorm R f := by
  rw [digitNorm, digitNorm, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  have h : digitCoeff (fun y => c • f y) T = c • digitCoeff f T := by
    simp only [digitCoeff, smul_sum]
    exact sum_congr rfl fun U _ => smul_comm _ _ _
  rw [h, norm_smul]; ring

end Products

/-! ### The Banach algebra of functions of digits -/

/-- The functions of the digits with the norm `digitNorm R`. -/
def DigitFun {J : Type*} (_ : J → ℝ) (𝔸 : Type*) := (J → Bool) → 𝔸

namespace DigitFun
variable {J 𝔸 : Type*} [Fintype J] [DecidableEq J] [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {R : J → ℝ}
  [hR : Fact (∀ j, 1 ≤ R j)]

instance : Ring (DigitFun R 𝔸) := inferInstanceAs (Ring ((J → Bool) → 𝔸))
instance : Algebra ℂ (DigitFun R 𝔸) := inferInstanceAs (Algebra ℂ ((J → Bool) → 𝔸))

/-- The digit norm as a norm of rings. -/
def ringNorm : RingNorm (DigitFun R 𝔸) where
  toFun f := digitNorm R f
  map_zero' := by
    change digitNorm R (fun _ => (0 : 𝔸)) = 0
    rw [digitNorm_const, norm_zero]
  add_le' := digitNorm_add_le hR.out
  neg' := digitNorm_neg
  mul_le' := digitNorm_mul_le hR.out
  eq_zero_of_map_eq_zero' _ h := funext fun y => digitNorm_eq_zero hR.out h y

instance : NormedRing (DigitFun R 𝔸) := (ringNorm (R := R) (𝔸 := 𝔸)).toNormedRing

theorem norm_def (f : DigitFun R 𝔸) : ‖f‖ = digitNorm R f := rfl

instance : NormedAlgebra ℂ (DigitFun R 𝔸) where
  norm_smul_le c f := (digitNorm_smul c f).le

instance [FiniteDimensional ℂ 𝔸] : FiniteDimensional ℂ (DigitFun R 𝔸) :=
  FiniteDimensional.of_injective (V := DigitFun R 𝔸) (V₂ := (J → Bool) → 𝔸)
    { toFun := fun f => f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } fun _ _ h => h

instance [FiniteDimensional ℂ 𝔸] : CompleteSpace (DigitFun R 𝔸) := FiniteDimensional.complete ℂ _

/-- The value at fixed digits. -/
def eval (y : J → Bool) : DigitFun R 𝔸 →ₐ[ℂ] 𝔸 := Pi.evalAlgHom ℂ (fun _ : J → Bool => 𝔸) y

theorem eval_apply (y : J → Bool) (f : DigitFun R 𝔸) : eval y f = f y := rfl

theorem continuous_eval (y : J → Bool) : Continuous (eval y : DigitFun R 𝔸 →ₐ[ℂ] 𝔸) :=
  AddMonoidHomClass.continuous_of_bound (eval y : DigitFun R 𝔸 →ₐ[ℂ] 𝔸) 1 fun f => by
    rw [one_mul]; exact norm_le_digitNorm hR.out f y

/-- The function that does not depend on the digits. -/
def const (c : 𝔸) : DigitFun R 𝔸 := fun _ => c

theorem norm_const (c : 𝔸) : ‖(const c : DigitFun R 𝔸)‖ = ‖c‖ := digitNorm_const c

end DigitFun

/-! ### Exponentials and inverses -/

section Series
variable {J 𝔸 : Type*} [Fintype J] [DecidableEq J] [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [FiniteDimensional ℂ 𝔸]
  [NormOneClass 𝔸] {R : J → ℝ}

instance [Fact (∀ j, 1 ≤ R j)] : NormOneClass (DigitFun R 𝔸) := ⟨by
  change digitNorm R (fun _ => (1 : 𝔸)) = 1
  rw [digitNorm_const, norm_one]⟩

/-- The norm of an exponential in a Banach algebra. -/
theorem norm_exp_le_of_banach {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹] [NormOneClass 𝔹]
    (x : 𝔹) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have h : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • x ^ n‖ ≤ ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := fun n => by
    rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)
  have hs : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := by
    simpa only [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖
  exact tsum_of_norm_bounded hs.hasSum h

/-- **Exponentials.** -/
theorem digitNorm_exp_le (hR : ∀ j, 1 ≤ R j) (f : (J → Bool) → 𝔸) :
    digitNorm R (fun y => NormedSpace.exp (f y)) ≤ Real.exp (digitNorm R f) := by
  haveI : Fact (∀ j, 1 ≤ R j) := ⟨hR⟩
  haveI : CompleteSpace 𝔸 := FiniteDimensional.complete ℂ 𝔸
  letI : NormedAlgebra ℚ (DigitFun R 𝔸) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ _
  let F : DigitFun R 𝔸 := f
  have h : (NormedSpace.exp F : DigitFun R 𝔸) = fun y => NormedSpace.exp (f y) := funext fun y => by
    have h1 := NormedSpace.map_exp (DigitFun.eval y : DigitFun R 𝔸 →ₐ[ℂ] 𝔸) (DigitFun.continuous_eval y) F
    exact h1
  have h2 := norm_exp_le_of_banach F
  rwa [h] at h2

/-- **Inverses near one.** -/
theorem digitNorm_inv_one_sub (hR : ∀ j, 1 ≤ R j) {g : (J → Bool) → 𝔸} {θ : ℝ} (hg : digitNorm R g ≤ θ)
    (hθ : θ < 1) : ∃ h : (J → Bool) → 𝔸, (∀ y, (1 - g y) * h y = 1 ∧ h y * (1 - g y) = 1) ∧
      digitNorm R h ≤ (1 - θ)⁻¹ := by
  haveI : Fact (∀ j, 1 ≤ R j) := ⟨hR⟩
  let G : DigitFun R 𝔸 := g
  have hG : ‖G‖ < 1 := lt_of_le_of_lt hg hθ
  refine ⟨(∑' n : ℕ, G ^ n : DigitFun R 𝔸), fun y => ?_, ?_⟩
  · have h1 := geom_series_mul_neg G hG
    have h2 := mul_neg_geom_series G hG
    exact ⟨congrFun h2 y, congrFun h1 y⟩
  · have h3 := tsum_geometric_le_of_norm_lt_one G hG
    rw [norm_one, sub_self, zero_add] at h3
    exact h3.trans (inv_anti₀ (by linarith) (by linarith [show ‖G‖ ≤ θ from hg]))

/-- **Inverses.** If the digits change `f` by at most `ε`, and `ε` is small against the inverse at the digits
zero, then all values are invertible. -/
theorem digitNorm_inv_le (hR : ∀ j, 1 ≤ R j) {f : (J → Bool) → 𝔸} {a : 𝔸} {B ε : ℝ}
    (ha : f (fun _ => false) * a = 1 ∧ a * f (fun _ => false) = 1) (hB : ‖a‖ ≤ B)
    (hf : digitNorm R (fun y => f y - f fun _ => false) ≤ ε) (hε : B * ε ≤ 1 / 2) :
    ∃ h : (J → Bool) → 𝔸, (∀ y, f y * h y = 1 ∧ h y * f y = 1) ∧ digitNorm R h ≤ 2 * B := by
  have hε0 : 0 ≤ ε := (digitNorm_nonneg hR).trans hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h1 : digitNorm R (fun y => a * -(f y - f fun _ => false)) ≤ 1 / 2 := by
    refine (digitNorm_mul_le hR (fun _ => a) _).trans ?_
    rw [digitNorm_const, digitNorm_neg]
    exact (mul_le_mul hB hf (digitNorm_nonneg hR) hB0).trans hε
  obtain ⟨h, h2, h3⟩ := digitNorm_inv_one_sub hR h1 (by norm_num)
  have e : ∀ y, 1 - a * -(f y - f fun _ => false) = a * f y := fun y => by
    rw [mul_neg, sub_neg_eq_add, mul_sub, ha.2]; abel
  have e' : ∀ y, f y = f (fun _ => false) * (a * f y) := fun y => by rw [← mul_assoc, ha.1, one_mul]
  refine ⟨fun y => h y * a, fun y => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨h4, h5⟩ := h2 y
    rw [e y] at h4
    calc f y * (h y * a) = f (fun _ => false) * (a * f y) * (h y * a) := by rw [← e' y]
      _ = f (fun _ => false) * (a * f y * h y) * a := by simp only [mul_assoc]
      _ = 1 := by rw [h4, mul_one, ha.1]
  · obtain ⟨h4, h5⟩ := h2 y
    rw [e y] at h5
    rw [mul_assoc]; exact h5
  · refine (digitNorm_mul_le hR _ fun _ => a).trans ?_
    rw [digitNorm_const]
    have h6 : digitNorm R h ≤ 2 := h3.trans (by norm_num)
    exact mul_le_mul h6 hB (norm_nonneg _) (by norm_num)

end Series

/-! ### Square roots -/

section Roots

/-- **Square roots near one in a Banach algebra.** The equation `2 Y = X + Y ^ 2` has exactly one small solution,
and then `(1 - Y) ^ 2 = 1 - X`. -/
theorem existsUnique_small_root {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹] {X : 𝔹} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s < 1) (hX : ‖X‖ ≤ 1 - (1 - s) ^ 2) :
    ∃! Y : 𝔹, ‖Y‖ ≤ s ∧ (1 / 2 : ℂ) • (X + Y * Y) = Y := by
  set φ : 𝔹 → 𝔹 := fun Y => (1 / 2 : ℂ) • (X + Y * Y) with hφ
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hmaps : Set.MapsTo φ (Metric.closedBall 0 s) (Metric.closedBall 0 s) := fun Y hY => by
    rw [mem_closedBall_zero_iff] at hY ⊢
    rw [hφ, norm_smul, h12]
    have h1 := (norm_add_le X (Y * Y)).trans (add_le_add hX (norm_mul_le Y Y))
    have h2 : ‖Y‖ * ‖Y‖ ≤ s * s := mul_le_mul hY hY (norm_nonneg _) hs
    nlinarith
  have hlip : ∀ Y ∈ Metric.closedBall (0 : 𝔹) s, ∀ Z ∈ Metric.closedBall (0 : 𝔹) s,
      ‖φ Y - φ Z‖ ≤ s * ‖Y - Z‖ := fun Y hY Z hZ => by
    rw [mem_closedBall_zero_iff] at hY hZ
    have e : φ Y - φ Z = (1 / 2 : ℂ) • (Y * (Y - Z) + (Y - Z) * Z) := by
      rw [hφ, ← smul_sub]; congr 1; noncomm_ring
    rw [e, norm_smul, h12]
    have h1 := (norm_add_le (Y * (Y - Z)) ((Y - Z) * Z)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h2 : ‖Y‖ * ‖Y - Z‖ ≤ s * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hY (norm_nonneg _)
    have h3 : ‖Y - Z‖ * ‖Z‖ ≤ ‖Y - Z‖ * s := mul_le_mul_of_nonneg_left hZ (norm_nonneg _)
    linarith
  have hcon : ContractingWith ⟨s, hs⟩ (hmaps.restrict φ _ _) := by
    refine ⟨by exact_mod_cast hs1, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip Y Y.2 Z Z.2
  obtain ⟨Y, hY, hfix, -, -⟩ := hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps
    (Metric.mem_closedBall_self hs) (edist_ne_top _ _)
  refine ⟨Y, ⟨mem_closedBall_zero_iff.mp hY, hfix⟩, fun Z hZ => ?_⟩
  have h1 := hlip Z (mem_closedBall_zero_iff.mpr hZ.1) Y hY
  rw [show φ Z = Z from hZ.2, show φ Y = Y from hfix] at h1
  have h2 : ‖Z - Y‖ = 0 := by nlinarith [norm_nonneg (Z - Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem one_sub_sq_of_root {𝔹 : Type*} [Ring 𝔹] [Algebra ℂ 𝔹] {X Y : 𝔹} (h : (1 / 2 : ℂ) • (X + Y * Y) = Y) :
    (1 - Y) * (1 - Y) = 1 - X := by
  have h1 : (2 : ℂ) • Y = X + Y * Y := by
    have h3 := congrArg (fun Z => (2 : ℂ) • Z) h
    beta_reduce at h3
    rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h3
    exact h3.symm
  have h2 : (1 - Y) * (1 - Y) = 1 - (2 : ℂ) • Y + Y * Y := by rw [two_smul]; noncomm_ring
  rw [h2, h1]; abel

open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder in
/-- **Square roots of positive matrices.** If `G / c` differs from one by at most `1 - (1 - s) ^ 2` in the digit
norm, then the positive square root of `G` and its inverse have bounded digit norms. -/
theorem exists_digitNorm_sqrt {J n : Type*} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n]
    {R : J → ℝ} (hR : ∀ j, 1 ≤ R j) {G : (J → Bool) → Matrix n n ℂ} (hG : ∀ y, (G y).IsHermitian) {c s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hs1 : s < 1)
    (h : digitNorm R (fun y => 1 - ((c⁻¹ : ℝ) : ℂ) • G y) ≤ 1 - (1 - s) ^ 2) :
    ∃ S T : (J → Bool) → Matrix n n ℂ, (∀ y, (S y).IsHermitian ∧ S y * S y = G y ∧
        ((((1 - s) * √c : ℝ) : ℂ)) • (1 : Matrix n n ℂ) ≤ S y ∧ S y * T y = 1 ∧ T y * S y = 1) ∧
      digitNorm R S ≤ 2 * √c ∧ digitNorm R T ≤ (√c * (1 - s))⁻¹ := by
  haveI : Fact (∀ j, 1 ≤ R j) := ⟨hR⟩
  have hc' : 0 < √c := Real.sqrt_pos.mpr hc
  let X : DigitFun R (Matrix n n ℂ) := fun y => 1 - ((c⁻¹ : ℝ) : ℂ) • G y
  obtain ⟨Y, ⟨hY, hfix⟩, huniq⟩ := existsUnique_small_root (X := X) hs hs1 h
  -- the solution is self-adjoint
  have hstar : ∀ y, (Y y).IsHermitian := by
    let Y' : DigitFun R (Matrix n n ℂ) := fun y => (Y y)ᴴ
    have h1 : Y' = Y := by
      refine huniq Y' ⟨?_, funext fun y => ?_⟩
      · have h2 : digitNorm R (fun y => (Y y)ᴴ) = digitNorm R Y := by
          refine sum_congr rfl fun T _ => ?_
          have h3 : digitCoeff (fun y => (Y y)ᴴ) T = (digitCoeff Y T)ᴴ := by
            rw [digitCoeff, digitCoeff, conjTranspose_sum]
            exact sum_congr rfl fun T' _ => (conjTranspose_zsmul _ _).symm
          rw [h3, l2_opNorm_conjTranspose]
        exact h2.le.trans hY
      · have h4 := congrArg conjTranspose (congrFun hfix y)
        have h5 : (X y)ᴴ = X y := by
          change (1 - ((c⁻¹ : ℝ) : ℂ) • G y)ᴴ = _
          rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hG y, Complex.star_def, Complex.conj_ofReal]
        change ((1 / 2 : ℂ) • (X y + Y y * Y y))ᴴ = (Y y)ᴴ at h4
        change (1 / 2 : ℂ) • (X y + (Y y)ᴴ * (Y y)ᴴ) = (Y y)ᴴ
        refine Eq.trans ?_ h4
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, h5]
        congr 1
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
    exact fun y => congrFun h1 y
  have hYy : ∀ y, ‖Y y‖ ≤ s := fun y => (norm_le_digitNorm hR Y y).trans hY
  have hsq : ∀ y, (1 - Y y) * (1 - Y y) = 1 - X y := fun y =>
    congrFun (one_sub_sq_of_root (𝔹 := DigitFun R (Matrix n n ℂ)) hfix) y
  obtain ⟨T₀, hT₀, hT₀n⟩ := digitNorm_inv_one_sub hR (g := Y) hY hs1
  refine ⟨fun y => ((√c : ℝ) : ℂ) • (1 - Y y), fun y => (((√c)⁻¹ : ℝ) : ℂ) • T₀ y, fun y => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change (((√c : ℝ) : ℂ) • (1 - Y y))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hstar y, Complex.star_def, Complex.conj_ofReal]
  · beta_reduce
    rw [smul_mul_smul_comm, hsq y, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
    change (c : ℂ) • (1 - (1 - ((c⁻¹ : ℝ) : ℂ) • G y)) = G y
    rw [sub_sub_cancel, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  · have h1 : Y y ≤ ((s : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      letI : CStarAlgebra (Matrix n n ℂ) := {}
      have h₁ := IsSelfAdjoint.le_algebraMap_norm_self (a := Y y) (ha := hstar y)
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h₁
      refine h₁.trans ?_
      rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      exact PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr (hYy y))
    have h3 : (((√c : ℝ) : ℂ) • (1 - Y y)) - (((1 - s) * √c : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        ((√c : ℝ) : ℂ) • (((s : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Y y) := by
      rw [smul_sub, smul_sub, smul_smul]
      push_cast
      module
    rw [Matrix.le_iff, h3]
    exact (Matrix.le_iff.mp h1).smul (by exact_mod_cast hc'.le)
  · beta_reduce
    rw [smul_mul_smul_comm, (hT₀ y).1, ← Complex.ofReal_mul, mul_inv_cancel₀ hc'.ne', Complex.ofReal_one, one_smul]
  · beta_reduce
    rw [smul_mul_smul_comm, (hT₀ y).2, ← Complex.ofReal_mul, inv_mul_cancel₀ hc'.ne', Complex.ofReal_one, one_smul]
  · rw [digitNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hc'.le
    refine (digitNorm_sub_le hR (fun _ => 1) Y).trans ?_
    rw [digitNorm_const, norm_one]
    linarith [show digitNorm R Y ≤ s from hY]
  · rw [digitNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le), mul_inv]
    exact mul_le_mul_of_nonneg_left hT₀n (inv_nonneg.mpr hc'.le)

end Roots

end LocalExpectations
