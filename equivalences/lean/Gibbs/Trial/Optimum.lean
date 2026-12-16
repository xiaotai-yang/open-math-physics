import Gibbs.Trial.Entries

/-! # The exact square remainder and a maximizing test -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma gap (p : 0 < a) (z w : ℂ) :
    a⁻¹ * ‖z‖^2 - term a z w = a * ‖w - (a⁻¹ : ℝ) * z‖^2 := by
  simp only [term,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

def test (L : Energy μ) (R : Energy κ) (Z : Matrix μ κ ℂ) (t : ℝ) :=
  Levels.put L R (Matrix.of fun i j =>
    (((affine (L.E i) (R.E j) t)⁻¹ : ℝ):ℂ)*Levels.read L R Z i j)

def peak (L : Energy μ) (R : Energy κ) (Z : Matrix μ κ ℂ) (t : ℝ) :=
  ∑ j, ∑ i, (affine (L.E i) (R.E j) t)⁻¹ * ‖Levels.read L R Z i j‖^2

lemma le_peak (p : L.mat.PosDef) (q : R.mat.PosDef) (Z W : Matrix μ κ ℂ)
    (h : t ∈ Set.Icc (0:ℝ) 1) : value L.mat R.mat Z t W ≤ peak L R Z t := by
  rw [mixed,peak]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  have v := affine_pos (Levels.real_pos p i) (Levels.real_pos q j) h
  rw [←sub_nonneg,gap v]
  exact mul_nonneg v.le (sq_nonneg _)

lemma reaches (p : L.mat.PosDef) (q : R.mat.PosDef) (Z : Matrix μ κ ℂ)
    (h : t ∈ Set.Icc (0:ℝ) 1) : value L.mat R.mat Z t (test L R Z t) = peak L R Z t := by
  rw [mixed,peak,test,Levels.frame]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have v := affine_pos (Levels.real_pos p i) (Levels.real_pos q j) h
  rw [eq_comm,←sub_eq_zero,gap v,Matrix.of_apply,sub_self,norm_zero]
  simp

end Gibbs.Trial
