import Gibbs.Contraction.Annulus

/-! # Explicit exponential costs for regression and conditioning -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

lemma root_scale {K x : ℝ} (h : 0 ≤ K) (p : 1 ≤ x) (a r : ℝ) :
    sqrt (K*x*exp (-a*r)) ≤ sqrt K*x*exp (-(a/2)*r) := by
  have hx : 0 ≤ x := zero_le_one.trans p
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,sq_sqrt h,← Real.exp_nat_mul]
  push_cast
  rw [show 2 * (-(a/2) * r) = -a*r by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith : x ≤ x^2) h) (exp_pos _).le

def estimateConstant (d R : ℕ) (J : ℝ) :=
  4 * sqrt (2 * sqrt (windowConstant d R J * (1+J)))

lemma prediction_bound {H : Sample d} (j : 0 ≤ J) (p : Incident H.sites H.D J)
    (i : I ⊆ H.sites) (h : I.Nonempty) (r : ℕ) :
    predictionError H I R J r ≤
    estimateConstant d R J * ((hood H.sites I (4*r)).card:ℝ)^3 *
      exp (-(windowRate d R J/2/2)*r) := by
  let K := windowConstant d R J
  let a := windowRate d R J
  let S := hood H.sites I (4*r)
  let n := (S.card:ℝ)
  have hn : 1 ≤ n := by
    have u : 1 ≤ S.card := card_pos.mpr (h.mono (sub_hood i))
    unfold n
    exact_mod_cast u
  have k := (windowConstant_pos d R j).le
  have q : 1 + cutMass H.sites S H.D ≤ (1+J)*n := by
    rw [add_mul,one_mul]
    exact add_le_add hn (cut_budget hood_sub p)
  have t : recoveryError d R J (cutMass H.sites S H.D) r ≤
      2*sqrt (K*(1+J))*n * exp (-(a/2)*r) := by
    rw [recoveryError,mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    refine le_trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left q k) (exp_pos _).le)) ?_
    rw [← mul_assoc]
    exact root_scale (mul_nonneg k (add_nonneg zero_le_one j)) hn a r
  have l := (sqrt_le_sqrt t).trans
    (root_scale (by positivity) hn (a/2) r)
  rw [predictionError,estimateConstant,mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
  refine mul_le_mul_of_nonneg_left (l.trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by norm_num : (3:ℕ) ≠ 0))
      (sqrt_nonneg _)) (exp_pos _).le

end Contraction
end Gibbs
