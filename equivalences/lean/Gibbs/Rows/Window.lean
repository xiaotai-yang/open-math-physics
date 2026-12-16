import Gibbs.Rows.Close

/-! # Uniform bounds on a retained frequency interval -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

def expense := base + sqrt loss + 1
def scalar (T : ℝ) := expense * exp (3*T+9)
def moveCost (T : ℝ) := norming⁻¹*(2*T)*scalar T

lemma expense_pos : 0 < expense := by have p := base_pos; unfold expense; positivity

lemma moveCost_nonneg (q : 0 ≤ T) : 0 ≤ moveCost T := by
  have p := norming_pos
  have k := expense_pos
  unfold moveCost scalar
  positivity

lemma in_window (a : |s| ≤ 2) (k : u ∈ Set.Icc (-T) T) :
    s*u+s^2 ≤ 2*T+4 ∧ |u+2*s|+1 ≤ T+5 := by
  have w := abs_le.mpr k
  have b : s*u ≤ 2*T := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul a w (abs_nonneg _) (by norm_num))
  constructor
  · nlinarith [sq_abs s,abs_nonneg s]
  have z := abs_add_le u (2*s)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at z
  linarith

lemma moving_band (a : |s| ≤ 2) (k : u ∈ Set.Icc (-T) T)
    (D : Energy μ) (p : ‖P‖ = 1) (t : ℝ) :
    ‖move D (band D P u) s t‖ ≤ scalar T := by
  rw [move]
  refine (D.rotate_norm _ _).trans ?_
  rw [slide_band,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _),scalar,mul_comm]
  have b := band_norm D P (u+2*s)
  rw [p,mul_one] at b
  exact mul_le_mul (b.trans (by unfold expense; linarith [sqrt_nonneg loss]))
    (exp_le_exp.mpr (by linarith [(in_window a k).1,(abs_nonneg u).trans (abs_le.mpr k)]))
    (exp_nonneg _) expense_pos.le

lemma moving_error (a : |s| ≤ 2) (k : u ∈ Set.Icc (-T) T)
    (h : energy D P Y ≤ x) (t : ℝ) :
    matHsNorm (Regularization.row D (move D (band D P u) s t) Y) ≤
      scalar T * sqrt x * exp (π*|t|) := by
  rw [move,slide_band,Energy.rotate_scalar,←row_apply,map_smul,row_apply,
    hs_smul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (pointwise _ _ _ _ _) (exp_nonneg _)).trans ?_
  rw [←mul_assoc,←exp_add,scalar]
  have b := in_window a k
  calc
    _ ≤ exp (3*T+9) * (expense * exp (π*|t|) * sqrt x) :=
      mul_le_mul (exp_le_exp.mpr (by linarith [b.1,b.2]))
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (by unfold expense; linarith [base_pos]) (exp_nonneg _))
          (sqrt_le_sqrt h) (sqrt_nonneg _) (mul_nonneg expense_pos.le (exp_nonneg _)))
        (by positivity) (exp_nonneg _)
    _ = _ := by ring

end Rows
end Gibbs
