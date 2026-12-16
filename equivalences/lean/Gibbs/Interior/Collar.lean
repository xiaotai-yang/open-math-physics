import Gibbs.Interior.Volumes

/-! # Every polynomial volume can be absorbed in the error of the local iteration -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Interior
open Direct
variable {d M m n r s k R α : ℕ} {a b c C D e J δ ε : ℝ} {Λ I S T : Region d}

def remainder (d : ℕ) (a : ℝ) (m : ℕ) := (1/2:ℝ)^m + 8*envelope d a (3*m)

lemma remainder_pos (d : ℕ) (a : ℝ) (m : ℕ) : 0 < remainder d a m := by
  unfold remainder envelope
  positivity

lemma collar (d α : ℕ) (q : 0 < a) :
    ∀ᶠ m : ℕ in atTop, remainder d a m * vol d (span (α+8) m) ≤ 1/8192 := by
  have u := log_pos (show (1:ℝ) < 2 by norm_num)
  have h := polynomial d (α+8) zero_lt_one u (show (0:ℝ) < 1/16384 by norm_num)
  have g := polynomial d (α+8) (show (0:ℝ) < 8 by norm_num) q
    (show (0:ℝ) < 1/16384 by norm_num)
  filter_upwards [h,g,eventually_ge_atTop 1] with m i j t
  have k := from_exp d u le_rfl t
  rw [neg_mul,mul_comm (log _),exp_neg,exp_nat_mul,exp_log (by norm_num)] at k
  rw [profile,one_mul] at i
  have l := (mul_le_mul_of_nonneg_right k (vol_pos d (span (α+8) m)).le).trans i
  rw [remainder,add_mul,one_div,inv_pow,envelope,show 3*m/3 = m by omega]
  unfold profile at j
  linarith

lemma cost (b : ℝ) (p : 0 < b) (u : δ ≤ 1/(8192*b)) (k : ε ≤ 1/8192) :
    ε + b * δ ≤ (1/64)^2 := by
  have v := (le_div_iff₀ (by positivity : 0 < 8192*b)).mp u
  linarith

lemma buffer (h : 1 ≤ m) (Λ I : Region d) :
    hood Λ (hood Λ I m) (m*(3*m)) ⊆ hood Λ I (4*m^2) :=
  double_hood (by nlinarith)

end Gibbs.Interior
