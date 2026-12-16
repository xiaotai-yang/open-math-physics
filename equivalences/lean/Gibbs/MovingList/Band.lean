import Gibbs.Gradient.Corrected
import Gibbs.Cross.Gaussian

/-! # Translate the Gaussian letter before localizing -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingList
open CKG Rows Parent Alignment Double Regularization Binning FilteredList
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {s t u v b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

lemma real_time (k : Orbit f D P G Q b) (h : 0 ≤ b) (t u : ℝ) :
    ‖f (D.rotate t (band D P u)) - G.rotate t (band G Q u)‖ ≤
      Parent.multiplier * b * exp |t| := by
  rw [Cross.band_path,Cross.band_path,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg base_pos.le]
  refine (mul_le_mul_of_nonneg_left
    (compare_integrals f (path_int D P t _) (path_int G Q t _) gauss_int
      (k.path_close h t _)) base_pos.le).trans_eq ?_
  unfold Parent.multiplier
  ring

def factor (T : ℝ) := exp (2*T+4)*Parent.multiplier

lemma factor_pos (T : ℝ) : 0 < factor T := mul_pos (exp_pos _) Parent.multiplier_pos

lemma shifted (k : Orbit f D P G Q b) (h : 0 ≤ b) (j : |s| ≤ 2)
    (i : u ∈ Set.Icc (-T) T) (t : ℝ) :
    ‖f (move D (band D P u) s t)-move G (band G Q u) s t‖ ≤
      factor T * b * exp |t| := by
  rw [move,move,slide_band,slide_band,Energy.rotate_scalar,Energy.rotate_scalar,
    map_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul (exp_le_exp.mpr (in_window j i).1) (real_time k h t _)
    (norm_nonneg _) (exp_pos _).le).trans_eq (by rw [factor];ring)

lemma jump_shifted (k : Orbit f D P G Q b) (h : 0 ≤ b) (j : |s| ≤ 2)
    (i : u ∈ Set.Icc (-T) T) (t : ℝ) :
    ‖f (moving D s t (jump D P u))-moving G s t (jump G Q u)‖ ≤
      factor T * b * exp |t| := by
  rw [jump,jump,map_smul,map_smul,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (accept_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (accept_le u)).trans (shifted k h j i t)

end Gibbs.MovingList
