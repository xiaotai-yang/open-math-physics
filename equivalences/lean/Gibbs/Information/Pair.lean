import Gibbs.Information.Mixed
import Gibbs.Skew.Pairing

/-! # Two descriptions of the real quadratic form -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def metric (D : Op μ) (T : Op κ) (Z : Matrix μ κ ℂ) := pair Z (K D T Z)

omit [DecidableEq μ] [DecidableEq κ] in
lemma diag_pair (Z : Matrix μ κ ℂ) : pair Z Z = matHsNorm Z ^ 2 := by
  rw [pair,trace_mul_comm,←Envelope.square]; rfl

lemma read_pair (L : Energy μ) (R : Energy κ) (Z W : Matrix μ κ ℂ) :
    pair (Levels.read L R Z) (Levels.read L R W) = pair Z W := by
  rw [pair,pair,Levels.read,Levels.read,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc L.U L.Uᴴ,Energy.U_mul_star,Matrix.one_mul]
  rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc W,Energy.U_mul_star,Matrix.mul_one]

omit [DecidableEq μ] [DecidableEq κ] in
lemma weighted {b : μ → κ → ℝ} (h : ∀ i j, W i j = (b i j:ℂ)*Z i j) :
    pair Z W = ∑ j, ∑ i, b i j * ‖Z i j‖^2 := by
  rw [pair,trace,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,h,←mul_assoc,mul_comm _ (b i j :ℂ),mul_assoc,Complex.star_def,
    ←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma spectrum (p : L.mat.PosDef) (q : R.mat.PosDef) (Z : Matrix μ κ ℂ) :
    metric L.mat R.mat Z =
    ∑ j, ∑ i, Loewner.slope (L.E i) (R.E j) * ‖Levels.read L R Z i j‖^2 := by
  rw [metric,←read_pair L R]
  exact weighted (Levels.coeff p q Z)

end Gibbs.Information
