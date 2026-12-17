import Magnets.Current.Kernel

/-! # Exact Ward identity at arbitrary finite temperature -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}

lemma response_factor (b : ℝ) :
    response 2 b * (1 + exp (b/2)*exp (b/2)) = exp (b/2)*exp (b/2) - 1 := by
  rw [response,show 2*b/4 = b/2 by ring,tanh_eq,
    ← mul_div_mul_right (exp (b/2) - exp (-(b/2))) (exp (b/2) + exp (-(b/2))) (exp_pos (b/2)).ne',
    sub_mul,add_mul,← exp_add (-(b/2)),neg_add_cancel,exp_zero,add_comm (1:ℝ)]
  exact div_mul_cancel₀ _ (by positivity)

def induced (D : Energy ι) (A : Op ι) : Op ι := smear D 2 ((-2:ℂ) • (D.mat ◃ₘ A))

lemma induced_response (D : Energy ι) (A : Op ι) :
    induced D A = Complex.I • D.multiplierMap (response 2) A := by
  rw [induced,turn,smul_smul,show (-2:ℂ)*(-Complex.I/2) = Complex.I by ring,
    map_smul,smear_eq,← brack_apply,Energy.multiplier_bracket]
  simp only [phi_mul]

variable [Nonempty ι]

lemma ward_piece (D : Energy ι) (A B : Op ι) (k : ι × ι) :
    D.gibbs.mean (D.piece k A ◃ₘ B) =
    D.gibbs.mean ((Complex.I • ((response 2 (D.freq k):ℂ) • D.piece k A)) ◇ₘ B) := by
  rw [turn,joint_smulL,joint_smulL,joint,State.mean_smul,State.mean_diff,State.mean_smul,
    State.mean_smul,State.mean_smul,State.mean_add,D.mean_piece,D.symmetric_piece]
  have m := congrArg (fun x : ℝ => (x:ℂ)) (response_factor (D.freq k))
  push_cast at m ⊢
  linear_combination -Complex.I/2 * D.gibbs.mean (D.piece k A * B) * m

theorem ward_identity (D : Energy ι) (A B : Op ι) :
    D.gibbs.mean (A ◃ₘ B) = D.gibbs.mean (induced D A ◇ₘ B) := by
  conv_lhs => rw [← D.pieces A]
  rw [induced_response,Energy.multiplierMap,smul_sum,turn_sumL,joint_sumL,
    Energy.mean_sum,Energy.mean_sum]
  exact sum_congr rfl fun k _ => ward_piece D A B k

end Magnets.Ward
