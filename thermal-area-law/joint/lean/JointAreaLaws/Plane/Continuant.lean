import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Trigonometric

/-! A continuant for the scaled tridiagonal problem. Multiplying the
resolvent column by the site scales removes all off-diagonal weights. -/
noncomputable section
namespace JointAreaLaws.Plane
open Finset Real

def continuant (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => u 0
  | j+2 => u (j+1)*continuant u (j+1)+continuant u j

theorem cont_pos {u : ℕ → ℝ} (h : ∀ j, 0 < u j) : ∀ k, 0 < continuant u k
  | 0 => by rw [continuant];norm_num
  | 1 => h 0
  | j+2 => by
    rw [continuant]
    exact add_pos (mul_pos (h _) (cont_pos h (j+1))) (cont_pos h j)

theorem cont_upper {u : ℕ → ℝ} (h : ∀ j, 0 < u j) :
    ∀ k, continuant u k ≤ exp (∑ j ∈ range k, u j)
  | 0 => by simp [continuant]
  | 1 => by simp only [continuant,sum_range_one]; linarith [add_one_le_exp (u 0)]
  | j+2 => by
    have hm : exp (∑ i ∈ range j,u i) ≤ exp (∑ i ∈ range (j+1),u i) := by
      rw [exp_le_exp,sum_range_succ]; exact le_add_of_nonneg_right (h _).le
    rw [continuant, sum_range_succ, exp_add]
    apply (add_le_add (mul_le_mul_of_nonneg_left (cont_upper h (j+1)) (h _).le)
      ((cont_upper h j).trans hm)).trans
    rw [← add_one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

theorem transfer {u : ℕ → ℝ} {z : ℕ → ℂ} {a : ℂ} (ha : a^2 = -1)
    (h₀ : z 1 - a*(u 0:ℂ)*z 0 = 1)
    {n : ℕ} (hz : ∀ j, j < n → z (j+2) = a*(u (j+1):ℂ)*z (j+1) - z j)
    (k : ℕ) (hk : k ≤ n) :
    a^k * ((continuant u k:ℂ)*z (k+1) - a*(continuant u (k+1):ℂ)*z k) = 1 := by
  induction k with
  | zero => simpa [continuant]
  | succ k ih =>
    rw [pow_succ,hz _ hk,continuant,Complex.ofReal_add,Complex.ofReal_mul]
    have hh := ih (by omega)
    linear_combination hh - a^k * (continuant u k:ℂ) * z (k+1) * ha

theorem end_transfer {u : ℕ → ℝ} {z : ℕ → ℂ} {a : ℂ} (ha : a^2 = -1)
    (h : ∀ j, 0 < u j) (h₀ : z 1 - a*(u 0:ℂ)*z 0 = 1)
    {n k : ℕ} (hn : n = 4*k+1)
    (hz : ∀ j, j < n → z (j+2) = a*(u (j+1):ℂ)*z (j+1) - z j)
    (hl : z (n+1) = 0) : exp (-(∑ j ∈ range (n+1),u j)) ≤ (z n).re := by
  have h₁ := transfer ha h₀ hz n le_rfl
  have h₂ : a^n = a := by
    have hp : a^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,ha];norm_num
    rw [hn,pow_succ,pow_mul,hp,one_pow,one_mul]
  have hv : (continuant u (n+1):ℂ)*z n = 1 := by
    rw [h₂,hl] at h₁
    linear_combination h₁ + (continuant u (n+1):ℂ) * z n * ha
  have he := congrArg Complex.re hv
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re] at he
  rw [exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (cont_pos h (n+1)) (cont_upper h (n+1))).trans
  rw [div_le_iff₀' (cont_pos h _),he]

end JointAreaLaws.Plane
