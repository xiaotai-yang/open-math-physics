import Magnets.Wave.Norm

/-! # The same seminorm for columns and residuals -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

def freq (D : Energy μ) (s : ℝ) (i : μ × μ) := 4*s*D.freq i

def amplitudes (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (i : μ × μ) :=
  T (D.piece i A)

def orbit (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (t : ℝ) :=
  matHsNorm (T (D.rotate (4*s*t) A))

def size (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :=
  rms (orbit D s T A)

lemma components (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (t : ℝ) :
    T (D.rotate (4*s*t) A) = ∑ i, phase (freq D s i) t • amplitudes D T A i := by
  conv_lhs => rw [← D.pieces A,D.rotate_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [D.rotate_piece,map_smul,freq,amplitudes]
  congr 1
  unfold phase
  simp only [Complex.ofReal_mul]
  congr 1
  ring

lemma orbit_good (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    good (orbit D s T A) := by
  simp only [good,orbit,components]
  exact (cost_integral _ _).1

lemma size_square (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T A ^ 2 = gram (window (freq D s)) (amplitudes D T A) := by
  rw [size,rms_square]
  simp only [sq,orbit,components]
  exact (cost_integral _ _).2

lemma size_pos (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    0 ≤ size D s T A := rms_pos _

lemma size_bound (p : 0 ≤ b) (h : ∀ t, matHsNorm (T (D.rotate (4*s*t) A)) ≤ b) :
    size D s T A ≤ b :=
  (rms_mono (orbit_good _ _ _ _) (good.constant b)
    (fun _ => matHsNorm_nonneg _) h).trans_eq (rms_constant p)

lemma size_smul (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (z : ℂ) :
    size D s T (z • A) = ‖z‖ * size D s T A := by
  have h : orbit D s T (z • A) = fun t => ‖z‖*orbit D s T A t := by
    funext t
    rw [orbit,orbit,Energy.rotate,map_smul,map_smul,hs_smul]
    rfl
  rw [size,h,rms_scale (norm_nonneg _)]
  rfl

lemma size_add (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A B : Op μ) :
    size D s T (A+B) ≤ size D s T A + size D s T B := by
  apply rms_sum (orbit_good _ _ _ _) (orbit_good _ _ _ _) (orbit_good _ _ _ _)
    (fun _ => matHsNorm_nonneg _)
  intro t
  simp only [orbit,Energy.rotate,map_add]
  exact hs_add _ _

lemma size_sub (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A B : Op μ) :
    size D s T (A-B) ≤ size D s T A + size D s T B := by
  apply rms_sum (orbit_good _ _ _ _) (orbit_good _ _ _ _) (orbit_good _ _ _ _)
    (fun _ => matHsNorm_nonneg _)
  intro t
  simp only [orbit,Energy.rotate,map_sub]
  exact hs_sub _ _

lemma size_neg (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (-A) = size D s T A := by
  rw [← neg_one_smul ℂ A,size_smul,norm_neg,norm_one,one_mul]

end Magnets.Wave
