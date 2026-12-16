import Gibbs.Trial.Optimum

/-! # Integrating the optimized expression against a continuous weight -/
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

variable {w : ℝ → ℝ}

lemma term_cont (p : 0 < x) (q : 0 < y) (h : Continuous w) (a : ℝ) :
    ContinuousOn (fun t => w t * (affine x y t)⁻¹ * a) (Set.uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have v : Continuous (affine x y) := by unfold affine; fun_prop
  exact (h.continuousOn.mul (v.continuousOn.inv₀
    (fun _ u => (affine_pos p q u).ne'))).mul continuousOn_const

lemma column_cont (p : L.mat.PosDef) (q : R.mat.PosDef) (h : Continuous w)
    (Z : Matrix μ κ ℂ) (j : κ) :
    ContinuousOn (fun t => ∑ i, w t * (affine (L.E i) (R.E j) t)⁻¹ *
      ‖Levels.read L R Z i j‖^2) (Set.uIcc (0:ℝ) 1) :=
  continuousOn_finset_sum _ fun i _ =>
    term_cont (Levels.real_pos p i) (Levels.real_pos q j) h _

lemma finite (p : L.mat.PosDef) (q : R.mat.PosDef) (h : Continuous w)
    (Z : Matrix μ κ ℂ) :
    IntervalIntegrable (fun t => w t * peak L R Z t) volume 0 1 := by
  simp only [peak,Finset.mul_sum,←mul_assoc]
  exact (continuousOn_finset_sum _ fun j _ => column_cont p q h Z j).intervalIntegrable

lemma area (p : L.mat.PosDef) (q : R.mat.PosDef) (h : Continuous w)
    (Z : Matrix μ κ ℂ) :
    (∫ t in (0:ℝ)..1, w t * peak L R Z t) =
      ∑ j, ∑ i, (∫ t in (0:ℝ)..1, w t * (affine (L.E i) (R.E j) t)⁻¹) *
        ‖Levels.read L R Z i j‖^2 := by
  simp only [peak,Finset.mul_sum,←mul_assoc]
  rw [intervalIntegral.integral_finset_sum
    (fun j _ => (column_cont p q h Z j).intervalIntegrable)]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    (term_cont (Levels.real_pos p i) (Levels.real_pos q j) h
      (‖Levels.read L R Z i j‖^2)).intervalIntegrable)]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_mul_const _ _

end Gibbs.Trial
