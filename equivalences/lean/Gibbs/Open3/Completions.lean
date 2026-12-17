import Gibbs.Dilute.Factor
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two completions without a Fourier expansion

Average over a fiber with both possible relative cap orientations. In the
even channel the path polynomial is unchanged. In the odd channel complement
all selected path edges and use the reciprocal fugacity. The amplitude can
be an arbitrary complex function of the input, including a diagonal entry of
a quantum mask that itself depends on the fugacity.
-/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Open3.Tube
variable {α ι : Type} [DecidableEq α] {P Y : Finset α}
  {I : Finset ι} {σ : ι → α → ℂ} {w tag : ι → ℂ} {μ b : ℂ}

def word (Y : Finset α) (s : α → ℂ) : ℂ := ∏ e ∈ Y, s e
def product (P : Finset α) (μ : ℂ) (s : α → ℂ) : ℂ := ∏ e ∈ P, (1 + μ * s e)

omit [DecidableEq α] in
lemma complement (l : μ ≠ 0) (s : α → ℂ) (h : ∀ e ∈ P, s e ^ 2 = 1) :
    product P μ s = μ ^ P.card * word P s * product P μ⁻¹ s := by
  rw [product,word,product,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e i => ?_
  calc
    1 + μ * s e = s e ^ 2 + μ * s e := by rw [h _ i]
    _ = μ * s e * (1 + μ⁻¹ * s e) := by field_simp; ring

def moment (I : Finset ι) (w : ι → ℂ) (σ : ι → α → ℂ) (Y : Finset α) :=
  ∑ i ∈ I, w i * word Y (σ i)

def channel (P : Finset α) (I : Finset ι) (w : ι → ℂ) (σ : ι → α → ℂ) (μ : ℂ) :=
  Z (fun Y => μ ^ Y.card * moment I w σ Y) P

def oriented (P : Finset α) (I : Finset ι) (w tag : ι → ℂ)
    (σ : ι → α → ℂ) (μ r : ℂ) :=
  ∑ i ∈ I, (1 + r * tag i) * (w i * product P μ (σ i))

omit [DecidableEq α] in
lemma channel_sum (P : Finset α) (I : Finset ι) (w : ι → ℂ)
    (σ : ι → α → ℂ) (μ : ℂ) :
    channel P I w σ μ = ∑ i ∈ I, w i * product P μ (σ i) := by
  unfold channel Z moment word product
  simp_rw [mul_sum,prod_one_add,prod_mul_distrib,prod_const,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] in
/-- On a fixed fiber, b is the reference path parity and tag is the cap
orientation. The choices r = 1 and r = -1 pick the two orientations. -/
theorem two_completions (l : μ ≠ 0) (h : ∀ i ∈ I, ∀ e ∈ P, σ i e ^ 2 = 1)
    (t : ∀ i ∈ I, tag i = b * word P (σ i)) (r : ℂ) :
    oriented P I w tag σ μ r =
      channel P I w σ μ + r * μ ^ P.card * (b * channel P I w σ μ⁻¹) := by
  rw [oriented,channel_sum,channel_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i u => ?_
  have k : word P (σ i) ^ 2 = 1 := by
    rw [word,← prod_pow]
    exact prod_eq_one fun _ j => h i u _ j
  rw [t i u,complement l _ (h i u)]
  linear_combination r * μ ^ P.card * b * w i * product P μ⁻¹ (σ i) * k

omit [DecidableEq α] in
/-- All backgrounds may be summed after applying the identity on each fiber.
The mask amplitudes in the two channels are the very same functions. -/
theorem sum_completions {β : Type} (F : Finset β) (P : Finset α)
    (I : β → Finset ι) (w tag : β → ι → ℂ) (σ : β → ι → α → ℂ) (b : β → ℂ)
    (l : μ ≠ 0) (h : ∀ u ∈ F, ∀ i ∈ I u, ∀ e ∈ P, σ u i e ^ 2 = 1)
    (t : ∀ u ∈ F, ∀ i ∈ I u, tag u i = b u * word P (σ u i)) (r : ℂ) :
    (∑ u ∈ F, oriented P (I u) (w u) (tag u) (σ u) μ r) =
      (∑ u ∈ F, channel P (I u) (w u) (σ u) μ) +
      r * μ ^ P.card * ∑ u ∈ F, b u * channel P (I u) (w u) (σ u) μ⁻¹ := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun u i => two_completions l (h u i) (t u i) r

end Gibbs.Open3.Tube
