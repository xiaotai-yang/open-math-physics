import D3

noncomputable section
open Matrix Finset intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace GibbsDepth

namespace IntervalDyson

/-! ### Sums over all words -/

section Words
variable {α : Type*} {F : Type*} [NormedAddCommGroup F] {deg : α → ℕ} {ℓ : α → ℝ}

/-- A sum over all lists from the sums over the lists of a fixed length. -/
theorem hasSum_list [CompleteSpace F] {f : List α → F} {g : ℕ → F} {x : F}
    (h₁ : ∀ k, HasSum (fun a : Fin k → α => f (List.ofFn a)) (g k)) (h₂ : HasSum g x)
    (h₃ : Summable fun l => ‖f l‖) : HasSum f x := by
  have h₄ : Summable (f ∘ (List.equivSigmaTuple (α := α)).symm) :=
    (List.equivSigmaTuple (α := α)).symm.summable_iff.mpr h₃.of_norm
  refine (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mp (HasSum.sigma_of_hasSum h₂ (fun k => ?_) h₄)
  exact h₁ k

/-- Summability over all lists from bounds for the lists of a fixed length. -/
theorem summable_list {f : List α → ℝ} (hf : ∀ l, 0 ≤ f l) {B : ℕ → ℝ} (hB : Summable B)
    (h₁ : ∀ k, Summable fun a : Fin k → α => f (List.ofFn a)) (h₂ : ∀ k, ∑' a : Fin k → α, f (List.ofFn a) ≤ B k) :
    Summable f ∧ ∑' l, f l ≤ ∑' k, B k := by
  have h₃ : Summable (f ∘ (List.equivSigmaTuple (α := α)).symm) := by
    refine (summable_sigma_of_nonneg fun p => hf _).mpr ⟨h₁, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun a => hf _) h₂ hB
  have h₄ : Summable f := (List.equivSigmaTuple (α := α)).symm.summable_iff.mp h₃
  refine ⟨h₄, ?_⟩
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq f]
  change ∑' p, (f ∘ (List.equivSigmaTuple (α := α)).symm) p ≤ _
  rw [h₃.tsum_sigma]
  exact Summable.tsum_le_tsum h₂ (Summable.of_nonneg_of_le (fun k => tsum_nonneg fun a => hf _) h₂ hB) hB

variable [NormedSpace ℝ F] [Countable α]

/-- **Bounds for sums over words.** If the vector `v l` of a word is at most the product of the numbers `ℓ a` of its
letters times `C`, the words of length `k` contribute at most `C (∫ ∑ ℓ a s ^ deg a)^k / k!`. -/
theorem norm_words (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) {v : List α → F} {C : ℝ}
    (hv : ∀ l, ‖v l‖ ≤ (l.map ℓ).prod * C) (k : ℕ) (t : ℝ) :
    Summable (fun a : Fin k → α => ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖) ∧
      ∑' a : Fin k → α, ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖ ≤ mass deg ℓ |t| ^ k / k.factorial * C := by
  have h₁ := (hasSum_coef_mul_prod hℓ h k |t|).mul_right C
  have h₂ : ∀ a : Fin k → α, ‖coef deg t (List.ofFn a) • v (List.ofFn a)‖ ≤
      coef deg |t| (List.ofFn a) * ((List.ofFn a).map ℓ).prod * C := fun a => by
    rw [norm_smul, Real.norm_eq_abs, abs_coef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv _) (coef_nonneg (abs_nonneg t) _)
  have h₃ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h₂ h₁.summable
  exact ⟨h₃, (h₃.tsum_le_tsum h₂ h₁.summable).trans_eq h₁.tsum_eq⟩

theorem norm_all_words (hℓ : ∀ a, 0 ≤ ℓ a) (h : ∀ ρ : ℝ, Summable fun a => ℓ a * ρ ^ deg a) {v : List α → F} {C : ℝ}
    (hv : ∀ l, ‖v l‖ ≤ (l.map ℓ).prod * C) (t : ℝ) :
    Summable (fun l : List α => ‖coef deg t l • v l‖) ∧
      ∑' l : List α, ‖coef deg t l • v l‖ ≤ Real.exp (mass deg ℓ |t|) * C := by
  have h₁ := (Real.summable_pow_div_factorial (mass deg ℓ |t|)).mul_right C
  obtain ⟨h₂, h₃⟩ := summable_list (f := fun l : List α => ‖coef deg t l • v l‖) (fun l => norm_nonneg _) h₁
    (fun k => (norm_words hℓ h hv k t).1) fun k => (norm_words hℓ h hv k t).2
  refine ⟨h₂, h₃.trans_eq ?_⟩
  rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end Words

section Solution
variable {α : Type*} [Countable α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {deg : α → ℕ} {L : α → E →L[ℝ] E}

/-- **The expansion of a solution in words.** If `X' = Λ X` with the generator `Λ s = ∑ s ^ deg a L a`, then `X t` is the
sum over all words. -/
theorem hasSum_words (hL : ∀ ρ : ℝ, Summable fun a => ‖L a‖ * ρ ^ deg a) {X : ℝ → E}
    (hX : ∀ s, HasDerivAt X (gen deg L s (X s)) s) (t : ℝ) :
    HasSum (fun l : List α => coef deg t l • act L l (X 0)) (X t) :=
  hasSum_list (fun k => hasSum_iter_gen hL (X 0) k t) (hasSum_iter (continuous_gen hL) hX t)
    (norm_all_words (fun a => norm_nonneg (L a)) hL (fun l => norm_act_le l (X 0)) t).1

end Solution

/-- A continuous linear map can be applied to the coefficients of a generator. -/
theorem map_gen {α F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {deg : α → ℕ} {G : α → F} (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (R : F →L[ℝ] F')
    (s : ℝ) : gen deg (fun a => R (G a)) s = R (gen deg G s) := by
  refine HasSum.tsum_eq ((R.hasSum (hasSum_gen h s)).congr_fun fun a => ?_)
  rw [map_smul]

theorem summable_map {α F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {deg : α → ℕ} {G : α → F} (h : ∀ ρ : ℝ, Summable fun a => ‖G a‖ * ρ ^ deg a) (R : F →L[ℝ] F')
    (ρ : ℝ) : Summable fun a => ‖R (G a)‖ * ρ ^ deg a := by
  refine Summable.of_norm_bounded ((h |ρ|).mul_left ‖R‖) fun a => ?_
  rw [norm_mul, norm_norm, norm_pow, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (R.le_opNorm _) (by positivity)

end IntervalDyson

end GibbsDepth
