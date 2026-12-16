import Gibbs.LogBound.Spectator

/-! # An elementary Sylvester estimate by testing eigenvectors -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma diagonal_one (k : (1:Op μ) ≤ X) (D : Energy μ) (i : μ) :
    1 ≤ ‖D.toBasis X i i‖ := by
  have g : (D.toBasis (X-1)).PosSemidef :=
    (Matrix.le_iff.mp k).conjTranspose_mul_mul_same D.U
  rw [Energy.toBasis_sub,Energy.toBasis_one] at g
  have t := (Complex.nonneg_iff.mp (g.diag_nonneg (i:=i))).1
  rw [Matrix.sub_apply,one_apply_eq,Complex.sub_re,Complex.one_re] at t
  exact (sub_nonneg.mp t).trans (Complex.re_le_norm _)

lemma at_level (k : (1:Op μ) ≤ X) (L : Energy μ) (i : μ) :
    2*‖(L.E i:ℂ)‖ ≤ ‖X*L.mat+L.mat*X‖ := by
  let V := X*L.mat+L.mat*X
  have e := entry_le_norm (L.toBasis V) i i
  rw [Energy.toBasis_norm] at e
  apply le_trans _ e
  unfold V
  rw [Energy.toBasis_add,Energy.toBasis_mul,Energy.toBasis_mul,Energy.toBasis_mat,
    Matrix.add_apply,mul_diagonal,diagonal_mul,mul_comm _ (L.E i:ℂ),←two_mul,
    norm_mul,norm_mul,Complex.norm_ofNat,←mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (diagonal_one k L i)

lemma sylvester (k : (1:Op μ) ≤ X) (h : A.IsHermitian) :
    2*‖A‖ ≤ ‖X*A+A*X‖ := by
  let L := Energy.ofHermitian A h
  have e : L.mat = A := Energy.ofHermitian_mat _ _
  rw [←e, mul_comm 2,←le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  conv_lhs => rw [←L.toBasis_norm,Energy.toBasis_mat,l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr (at_level k L i)

end Gibbs.LogBound
