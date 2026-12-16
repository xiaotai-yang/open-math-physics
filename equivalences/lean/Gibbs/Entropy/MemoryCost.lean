import Gibbs.Entropy.Spectral
import Gibbs.Interfaces.Entropy

/-!
# Complete relative entropy, including singular memories
-/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Gibbs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
namespace State

lemma Marginal.log_product {ω : State (ι × κ)} {η : State κ} (h : ω.Marginal η)
    {τ : State ι} (p : τ.Faithful) :
    (ω.mean ((τ.prod η).eval log)).re =
      (ω.mean (τ.eval log ⊗ₖ (1:Op κ))).re + η.negEntropy := by
  have a := h.covered p
  rw [← η.log_self,← h (η.eval log)]
  change (ω.mean ((τ.prod η).diagOp fun x => log ((τ.prod η).p x))).re =
    (ω.mean (τ.diagOp (fun j => log (τ.p j)) ⊗ₖ (1:Op κ))).re +
    (ω.mean ((1:Op ι) ⊗ₖ η.diagOp (fun j => log (η.p j)))).re
  rw [← τ.diagOp_left η,← τ.diagOp_right η,diagOp_mean,diagOp_mean,diagOp_mean,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : ω.p i = 0
  · simp [hi]
  by_cases hk : ω.overlap (τ.prod η) i j = 0
  · simp [hk]
  have hp : 0 < τ.p j.1 * η.p j.2 := a i j hi hk
  have hn : η.p j.2 ≠ 0 := right_ne_zero_of_mul hp.ne'
  change _ * log (τ.p j.1 * η.p j.2) = _
  rw [log_mul (p j.1).ne' hn,mul_add]

theorem Marginal.entropy_split {ω : State (ι × κ)} {η : State κ} (h : ω.Marginal η)
    {τ : State ι} (p : τ.Faithful) :
    ω.entropy (τ.prod η) = -ω.conditional - (ω.first.mean (τ.eval log)).re := by
  rw [entropy,mean_diff,Complex.sub_re,h.log_product p,log_self,first_mean,conditional,
    vonNeumann_congr h.unique,vonNeumann,vonNeumann]
  ring

end State

namespace Energy
variable [Nonempty ι] (D : Energy ι)

theorem complete_formula {ω : State (ι × κ)} {η : State κ} (h : ω.Marginal η) :
    ω.entropy (D.gibbs.prod η) =
      -ω.conditional + (ω.first.mean D.mat).re + log D.Z := by
  rw [h.entropy_split D.faithful,D.log_matrix,State.mean_diff,State.mean_neg,State.mean_smul,
    State.mean_one,mul_one,Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
  ring

theorem complete_upper {ω : State (ι × κ)} {η : State κ} (h : ω.Marginal η) :
    ω.entropy (D.gibbs.prod η) ≤ 2 * log (Fintype.card ι) + 2 * ‖D.mat‖ := by
  rw [D.complete_formula h]
  have k := (Complex.re_le_norm _).trans (ω.first.mean_bound D.mat)
  linarith [neg_le_abs ω.conditional,ω.conditional_bound,D.log_Z_le]

/-- The modulus works when both the memory marginal and its rank vary. -/
theorem complete_continuity {ω ν : State (ι × κ)} {η ζ : State κ} {ε : ℝ}
    (h : ω.Marginal η) (k : ν.Marginal ζ)
    (u : ∀ A, ‖ω.mean A - ν.mean A‖ ≤ 2 * ε * ‖A‖) (he : 0 ≤ ε) :
    |ω.entropy (D.gibbs.prod η) - ν.entropy (D.gibbs.prod ζ)| ≤
      2 * ε * log (Fintype.card ι) + (1+ε) * binEntropy (ε/(1+ε)) + 2*ε*‖D.mat‖ := by
  rw [D.complete_formula h,D.complete_formula k,add_sub_add_right_eq_sub,add_sub_add_comm,
    neg_sub_neg,← Complex.sub_re]
  apply (abs_add_le _ _).trans
  refine add_le_add (by rw [abs_sub_comm]; exact ω.winter ν u) ?_
  apply (Complex.abs_re_le_norm _).trans
  rw [State.first_mean,State.first_mean]
  exact (u _).trans (mul_le_mul_of_nonneg_left (embed_norm (leftOp ι κ) D.mat) (by positivity))

end Energy
end Gibbs
