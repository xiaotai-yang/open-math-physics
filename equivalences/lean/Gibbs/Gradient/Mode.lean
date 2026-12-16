import Gibbs.Gradient.Weights

/-! # The first-order error of one energy component -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Gradient
open CkgGap Ordered Alignment Double Loewner Shift FilteredList Regularization
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S G m : Op μ} {T H : Op κ} {A C : Op ι}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ} {D : Energy ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op κ}

omit [DecidableEq κ] in
lemma cancel (m : Op μ) (Y : Matrix μ κ ℂ) (U : Op μ) (V : Op κ) :
    (2:ℂ) • (U*grad m Y - grad m Y*V + m*(U*Y-Y*V)) =
    U*(lg (Y*Yᴴ)*Y) - lg (Y*Yᴴ)*(Y*V) + ((2:ℂ) • (m*U-U*m))*Y := by
  rw [grad,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,LogBound.half,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,smul_sub,smul_sub,smul_smul,
    smul_smul,show (2:ℂ)*((1/2:ℝ):ℂ) = 1 by norm_num,one_smul,one_smul]
  simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,smul_sub]
  abel

def remainder (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (m : Op μ) (Y : Matrix μ κ ℂ) (A : Op ι) :=
  test D f g A (grad m Y) - act (level m (Y*Yᴴ) (Yᴴ*Y)) (test D f g A Y)

lemma Compatible.remainder (h : Compatible D f m) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (A : Op ι) (j : ι × ι) :
    (2:ℂ) • Gradient.remainder D f g m Y (D.piece j A) =
      Twins.extra (f (D.piece j A)) (g (D.piece j A)) (D.freq j) Y := by
  rw [Gradient.remainder,level,act_sub,act_left,part,part,sub_sub_eq_add_sub,
    smul_sub,twice,Twins.extra,Twins.error,Twins.error,cancel,h.mode,Matrix.neg_mul,
    Matrix.smul_mul,sub_eq_add_neg _ ((D.freq j:ℂ) • _)]

end Gibbs.Gradient
