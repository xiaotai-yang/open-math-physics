import Gibbs.Conditioning.Tanh
import Gibbs.Conditioning.Logarithm

/-!
# Ordinary correlations and square-root correlations

For a single spectral component the relation is scalar. Summing the
components before taking norms preserves the uniform estimate.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

lemma scalar_response (b : ℝ) :
    1 + exp (b/2) * exp (b/2) - 2 * exp (b/2) =
      response 1 b * (exp (b/2) * exp (b/2) - 1) := by
  rw [response, one_mul, tanh_eq, ← mul_div_mul_right (exp (b/4) - exp (-(b/4))) (exp (b/4) + exp (-(b/4))) (exp_pos (b/4)).ne',
    sub_mul, add_mul,← exp_add (b/4),← exp_add (-(b/4)),show b/4+b/4 = b/2 by ring,
    show -(b/4)+b/4 = 0 by ring,exp_zero]
  field_simp
  ring

namespace Energy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

lemma move_root (A : Op ι) (k : ι × ι) :
    D.piece k A * D.root =
      (exp (D.freq k/2):ℂ) • (D.root * D.piece k A) := by
  have m := congrArg (fun B => D.power (-(1/2)) * B) (D.power_piece k A (1/2))
  dsimp only at m
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,power_mul,neg_add_cancel,power_zero,one_mul,
    Matrix.mul_smul,power_root,show (1/2:ℝ) * D.freq k = D.freq k/2 by ring] at m
  exact m

variable [Nonempty ι]

lemma symmetric_piece (E A : Op ι) (k : ι × ι) :
    D.symmetric E (D.piece k A) =
      (exp (D.freq k/2):ℂ) * D.gibbs.mean (D.piece k A * E) := by
  rw [symmetric,trace_mul_comm,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    Matrix.mul_assoc D.root (D.piece k A) D.root,move_root]
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [← Matrix.mul_assoc,root_square,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,mul_div_assoc,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'),Matrix.mul_assoc]
  rfl

lemma mean_piece (E A : Op ι) (k : ι × ι) :
    D.gibbs.mean (E * D.piece k A) =
      (exp (D.freq k/2):ℂ) * D.symmetric E (D.piece k A) := by
  have z := Complex.ofReal_ne_zero.mpr D.Z_pos.ne'
  rw [symmetric,← mul_div_assoc,eq_div_iff z, mul_comm _ (D.Z:ℂ),State.mean,
    ← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← root_square,
    Matrix.mul_assoc,← Matrix.mul_assoc D.root E,← Matrix.mul_assoc,
    trace_mul_cycle _ _ (D.piece k A),move_root,Matrix.smul_mul,Matrix.mul_assoc,
    trace_smul,smul_eq_mul,← Matrix.mul_assoc D.root (D.piece k A) _,
    trace_mul_comm (D.root * D.piece k A),← Matrix.mul_assoc]

lemma response_piece (E A : Op ι) (k : ι × ι) :
    D.gibbs.mean (D.piece k A * E) + D.gibbs.mean (E * D.piece k A) -
      2 * D.symmetric E (D.piece k A) =
      D.gibbs.mean (brack E ((response 1 (D.freq k):ℂ) • D.piece k A)) := by
  rw [map_smul, State.mean_smul, brack_apply,State.mean_diff,D.mean_piece,D.symmetric_piece]
  have m := congrArg (fun x : ℝ => (x:ℂ)) (scalar_response (D.freq k))
  push_cast at m ⊢
  linear_combination D.gibbs.mean (D.piece k A * E) * m

omit [Nonempty ι] in
lemma symmetric_sum {α : Type*} [Fintype α] (E : Op ι) (A : α → Op ι) :
    D.symmetric E (∑ k, A k) = ∑ k, D.symmetric E (A k) := by
  rw [symmetric,Finset.mul_sum,trace_sum,Finset.sum_div]
  rfl

lemma mean_sum {α : Type*} [Fintype α] (E : α → Op ι) :
    D.gibbs.mean (∑ k, E k) = ∑ k, D.gibbs.mean (E k) := map_sum D.gibbs.meanMap E univ

theorem pairing_relation (E A : Op ι) :
    D.gibbs.mean (A * E) + D.gibbs.mean (E * A) - 2 * D.symmetric E A =
      D.gibbs.mean (brack E (D.multiplierMap (response 1) A)) := by
  conv_lhs => rw [← D.pieces A]
  rw [Finset.mul_sum, Finset.sum_mul,mean_sum,mean_sum,symmetric_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,multiplierMap,map_sum,mean_sum]
  exact sum_congr rfl fun k _ => D.response_piece E A k

theorem pairing_estimate {E A : Op ι} {K : ℝ} (h : SlowComm D E (brack D.mat A) K)
    (hk : 0 ≤ K) (u : Commute E A) :
    ‖D.gibbs.mean (A * E) - D.symmetric E A‖ ≤ (1/8) * (sechCost * (sechCost * K)) := by
  have a := D.pairing_relation E A
  rw [u.eq, ← two_mul,← mul_sub] at a
  have b := (D.gibbs.mean_bound _).trans (D.response_bound A h hk)
  rw [← a,norm_mul,Complex.norm_ofNat] at b
  linarith

end Energy
end Gibbs
