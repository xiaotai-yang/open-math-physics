import Gibbs.Threshold.Calculus

/-! # Spectral probabilities and squared amplitudes for an arbitrary state -/
noncomputable section
open Polynomial Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Threshold
open Rotation Detector CkgGap
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y P : Op μ} {D : Energy μ}
  {ρ : State μ} {f g' : μ → ℝ}

def prob (D : Energy μ) (ρ : State μ) (i : μ) : ℝ := (D.toBasis ρ.mat i i).re

lemma prob_nonneg (D : Energy μ) (ρ : State μ) (i : μ) : 0 ≤ prob D ρ i := by
  have h : (D.toBasis ρ.mat).PosSemidef := ρ.psd.conjTranspose_mul_mul_same _
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).1

lemma prob_sum (D : Energy μ) (ρ : State μ) : ∑ i, prob D ρ i = 1 := by
  unfold prob
  rw [←Complex.re_sum]
  change (D.toBasis ρ.mat).trace.re = 1
  rw [Energy.trace_toBasis,ρ.trace_mat,Complex.one_re]

lemma expect (ρ : State μ) (e : D.toBasis A = diagonal (fun i => (f i:ℂ))) :
    wt ρ A = ∑ i, prob D ρ i * f i := by
  rw [wt,State.mean,←D.trace_toBasis,Energy.toBasis_mul,e]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Complex.re_sum,Complex.re_mul_ofReal,prob]

lemma squared (ρ : State μ) (e : D.toBasis A = diagonal (fun i => (f i:ℂ))) :
    amp ρ A ^ 2 = ∑ i, prob D ρ i * (f i)^2 := by
  rw [amp_sq]
  apply expect (f:=fun i => (f i)^2)
  rw [Energy.toBasis_mul,Energy.toBasis_star,e,diagonal_conjTranspose,diagonal_mul_diagonal]
  congr 1
  funext i
  simp [sq]

def center (a : ℝ) (A : Op μ) : Op μ := A - (a:ℂ) • 1

lemma offset (D : Energy μ) (a : ℝ) :
    D.toBasis (center a D.mat) = diagonal (fun i => ((D.E i - a:ℝ):ℂ)) := by
  rw [center,Energy.toBasis_sub,Energy.toBasis_mat,Energy.toBasis_smul,Energy.toBasis_one,
    ←diagonal_one,←diagonal_smul,diagonal_sub]
  congr 1
  funext i
  rw [Complex.ofReal_sub,Pi.smul_apply,smul_eq_mul,mul_one]

lemma weighted (D : Energy μ) (ρ : State μ) (a : ℝ) (p : ℝ[X]) :
    amp ρ (center a D.mat * act p D.mat) ^ 2 =
      ∑ i, prob D ρ i * ((D.E i-a)*p.eval (D.E i))^2 := by
  apply squared (f:=fun i => (D.E i-a)*p.eval (D.E i))
  rw [Energy.toBasis_mul,offset,diagonalize,diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

end Gibbs.Threshold
