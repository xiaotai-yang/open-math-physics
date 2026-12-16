import Gibbs.Trial.Area

/-! # Metric representation and the scalar identity for the divergence -/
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

lemma metric_area (p : L.mat.PosDef) (q : R.mat.PosDef) (Z : Matrix μ κ ℂ) :
    (∫ t in (0:ℝ)..1, 1 * peak L R Z t) = metric L.mat R.mat Z := by
  rw [area p q (w:=fun _ => 1) continuous_const,spectrum p q]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [one_mul,inverse_affine (Levels.real_pos p i) (Levels.real_pos q j)]

def decay (t : ℝ) := 1-t

lemma cont : Continuous decay := by unfold decay;fun_prop

lemma remainder (p : 0 < x) (q : 0 < y) :
    (∫ t in (0:ℝ)..1, decay t * (affine x y t)⁻¹) * (y-x) =
      y * Loewner.slope x y - 1 := by
  have v : ContinuousOn (fun t => (affine x y t)⁻¹) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (show Continuous (affine x y) by unfold affine;fun_prop).continuousOn.inv₀
      (fun _ h => (affine_pos p q h).ne')
  rw [←intervalIntegral.integral_mul_const,←inverse_affine p q,
    ←intervalIntegral.integral_const_mul]
  have a : (∫ _t in (0:ℝ)..1, (1:ℝ)) = 1 := by simp
  conv_rhs => rhs;rw [←a]
  rw [←intervalIntegral.integral_sub (v.intervalIntegrable.const_mul _)
    intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t h
  rw [Set.uIcc_of_le zero_le_one] at h
  have u := affine_pos p q h
  dsimp only
  field_simp
  unfold decay affine
  ring

end Gibbs.Trial
