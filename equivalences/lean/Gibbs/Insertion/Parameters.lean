import Gibbs.Insertion.Exponential

/-! # Explicit logarithmic barrier and perturbation size -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Filter
variable {ρ β : ℝ}

lemma top (j : 1 ≤ n) (v : x ∈ band) :
    height (2^n) (n:ℝ)⁻¹ (rim x) ≤ 2 := by
  obtain ⟨p,q⟩ := rim_range v
  have b : (2:ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) j
  have z : 1+(2:ℝ)^n*rim x ≤ 2^n := by nlinarith
  have e := log_le_log (by positivity) z
  rw [log_pow] at e
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have t : (n:ℝ)⁻¹*log (1+2^n*rim x) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact e.trans (mul_le_of_le_one_right (by positivity) l)
  unfold height
  linarith

lemma slope_budget (j : 1 ≤ n) (p : 0 < J)
    (w : 16*multiplier d R*J*(n:ℝ)^2*vol d (n^4) ≤ 2^n) :
    4*multiplier d R*J*vol d (n^4) ≤ (n:ℝ)⁻¹*2^n/4 := by
  have t := multiplier_pos d R
  have z := vol_pos d (n^4)
  have h : (1:ℝ) ≤ n := Nat.one_le_cast.mpr j
  rw [le_div_iff₀ (by norm_num),le_inv_mul_iff₀ (by positivity)]
  apply le_trans _ w
  have u : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left u
    (show 0 ≤ 16*multiplier d R*J*vol d (n^4) by positivity)]

lemma spread_budget (j : 1 ≤ n)
    (w : 16*multiplier d R*J*(n:ℝ)^2*vol d (n^4) ≤ 2^n)
    (z : 36*(2*2^d+1) ≤ ρ^2*n) :
    loss d R n (J/2^n) ≤ spread (n:ℝ)⁻¹ ρ := by
  have t : 0 < (n:ℝ) := by positivity
  have a : 8*multiplier d R*(J/2^n)*vol d (n^4) ≤ 1/(n:ℝ)^2 := by
    field_simp
    linarith [(show (0:ℝ) < 2^n by positivity)]
  unfold loss spread
  apply (add_le_add le_rfl a).trans
  field_simp
  linarith

end Gibbs.Insertion

