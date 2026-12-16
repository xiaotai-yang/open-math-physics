import Gibbs.Rows.Representation

/-! # A uniform imaginary-time strip from the commutator series -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

lemma series_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (L : X →L[ℂ] X) (A : X) {B : ℝ} (b : 0 ≤ B) (c : |s| * B ≤ 1/2)
    (h : ∀ k : ℕ, ‖(L^k) A‖ ≤ B^k * (k.factorial:ℝ)) :
    ‖NormedSpace.exp ((s:ℂ) • L) A‖ ≤ 2 := by
  have t := exp_apply_hasSum ((s:ℂ) • L) A
  have g := hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  apply le_trans _ (show (1-(1:ℝ)/2)⁻¹ ≤ 2 by norm_num)
  apply t.norm_le_of_bounded g
  intro k
  have w : 0 < (k.factorial:ℝ) := by positivity
  rw [smul_pow,ContinuousLinearMap.smul_apply,norm_smul,norm_smul,norm_inv,
    Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,inv_mul_le_iff₀ w]
  apply (mul_le_mul_of_nonneg_left (h k) (by positivity : 0 ≤ |s|^k)).trans
  rw [←mul_assoc,←mul_pow,mul_comm _ (k.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) b) c k) w.le

def exponential {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →L[ℂ] X) := NormedSpace.exp L

lemma slide_exp (D : Energy μ) (P : Op μ) (s : ℝ) :
    D.slide s P = exponential ((s:ℂ) • brack D.mat) P := by
  have w (i : μ × μ) : ((s:ℂ) • brack D.mat) (D.piece i P) =
      ((s * D.freq i : ℝ):ℂ) • D.piece i P := by
    rw [ContinuousLinearMap.smul_apply,brack_apply,Energy.bracket_piece,smul_smul,
      Complex.ofReal_mul]
  rw [←D.pieces P,Energy.slide_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Energy.slide,Energy.power_piece,exponential,exp_eigen (w i),Complex.ofReal_exp]

theorem strip {B : ℝ} (b : 0 ≤ B) (c : |s| * B ≤ 1/2)
    (h : ∀ k : ℕ, ‖(brack D.mat^k) P‖ ≤ B^k * (k.factorial:ℝ)) :
    ‖D.slide s P‖ ≤ 2 := by
  rw [slide_exp]
  exact series_bound _ _ b c h

end Rows
end Gibbs
