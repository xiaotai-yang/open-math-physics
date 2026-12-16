import Gibbs.Quantum.ProductEnergy
import Gibbs.Quantum.Pressure

/-!
# Entropy cost of changing part of a system

For a reference which is itself a product, the unchanged factor has zero
cost even when its Hilbert space is arbitrarily large. Initial states may
have zero eigenvalues.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
namespace State
variable (ρ : State ι) (σ : State κ)

def negEntropy : ℝ := ∑ i, ρ.p i * log (ρ.p i)

lemma log_self : (ρ.mean (ρ.eval log)).re = ρ.negEntropy := by
  rw [mean_diag]
  simp only [eval, Matrix.mul_assoc, star_mul_U, mul_one]
  simp only [← Matrix.mul_assoc, star_mul_U, one_mul, diagonal_apply_eq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, negEntropy]

lemma log_weighted_product (a b : ℝ) :
    (a*b)*log (a*b) = (a*log a)*b + a*(b*log b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [log_mul ha hb]
  ring

theorem negEntropy_prod : (ρ.prod σ).negEntropy = ρ.negEntropy + σ.negEntropy := by
  simp only [negEntropy, prod, Fintype.sum_prod_type, log_weighted_product,
    sum_add_distrib, ← Finset.mul_sum, σ.sum, mul_one, ← Finset.sum_mul, ρ.sum, one_mul]

@[simp] lemma entropy_self : ρ.entropy ρ = 0 := by simp [entropy]

end State

namespace Energy
variable [Nonempty ι] [Nonempty κ] (D : Energy ι) (K : Energy κ)

omit [Nonempty κ] in
lemma entropy_formula (ρ : State ι) :
    ρ.entropy D.gibbs = ρ.negEntropy + (ρ.mean D.mat).re + log D.Z := by
  rw [State.entropy, D.log_matrix, State.mean_diff, State.mean_diff, State.mean_neg,
    State.mean_smul, State.mean_one, mul_one, Complex.sub_re, Complex.sub_re,
    Complex.neg_re, Complex.ofReal_re, ρ.log_self]
  ring

theorem entropy_prod (ρ : State ι) (σ : State κ) :
    (ρ.prod σ).entropy (D.pair K).gibbs = ρ.entropy D.gibbs + σ.entropy K.gibbs := by
  rw [entropy_formula, entropy_formula, entropy_formula, State.negEntropy_prod, pair_mat,
    pair_Z, log_mul D.Z_pos.ne' K.Z_pos.ne', State.mean_add, State.prod_mean, State.prod_mean,
    State.mean_one, State.mean_one, one_mul, mul_one, Complex.add_re]
  ring

theorem entropy_prod_fixed (ρ : State ι) :
    (ρ.prod K.gibbs).entropy (D.pair K).gibbs = ρ.entropy D.gibbs := by
  rw [entropy_prod, State.entropy_self, add_zero]

omit [Nonempty κ] in
theorem entropy_change (H : Energy ι) (ρ : State ι) :
    ρ.entropy H.gibbs ≤ ρ.entropy D.gibbs + 2*‖H.mat-D.mat‖ := by
  have p := D.entropy_difference H ρ
  have k := (Complex.re_le_norm _).trans (ρ.mean_bound (H.mat-D.mat))
  linarith [(le_abs_self _).trans (D.pressure_lipschitz H)]

end Energy
end Gibbs
