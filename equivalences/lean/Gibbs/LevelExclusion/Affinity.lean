import Gibbs.SpatialGradient.Mix
import Gibbs.PatchTest.Single

/-! # A local test separates the threshold from the reference state -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LevelExclusion
open CkgGap Double Rotation Detector Threshold Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}

lemma norm_root (ρ : State μ) : matHsNorm (ρ.eval sqrt) = 1 := by
  simpa only [amp,Matrix.one_mul] using amp_one ρ

lemma affinity (h : Within ρ σ (1/4)) : 1/2 ≤ ‖trace (ρ.eval sqrt * σ.eval sqrt)‖ := by
  have k := (norm_trace_mul_le_hsNorm (ρ.eval sqrt) (ρ.eval sqrt-σ.eval sqrt)).trans
    (mul_le_mul_of_nonneg_left h.root (matHsNorm_nonneg _))
  rw [Matrix.mul_sub,ρ.sqrt_square,trace_sub,ρ.trace_mat,norm_root,one_mul] at k
  have z := norm_sub_norm_le (1:ℂ) (trace (ρ.eval sqrt * σ.eval sqrt))
  rw [norm_one] at z
  linarith [show √(1/4:ℝ) ≤ 1/2 by rw [sqrt_le_iff];norm_num]

lemma tested (ρ σ : State μ) (h : A.IsHermitian) :
    ‖trace (ρ.eval sqrt * (A * σ.eval sqrt))‖ ≤ amp ρ A := by
  rw [←Matrix.mul_assoc]
  apply (norm_trace_mul_le_hsNorm _ _).trans
  rw [norm_root,mul_one,←matHsNorm_conjTranspose,conjTranspose_mul,ρ.sqrt_hermitian.eq,h.eq]
  exact le_rfl

lemma level (h : Within ρ σ (1/4)) (j : A.IsHermitian) (q : 0 < a) :
    a/2 ≤ amp ρ A + amp σ (center a A) := by
  have e : (a:ℂ) * trace (ρ.eval sqrt * σ.eval sqrt) =
      trace (ρ.eval sqrt * (A*σ.eval sqrt)) -
      trace (ρ.eval sqrt * (center a A * σ.eval sqrt)) := by
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_smul,trace_sub,trace_smul,sub_sub_cancel,smul_eq_mul]
  calc
    _ = a*(1/2) := by ring
    _ ≤ a * ‖trace (ρ.eval sqrt * σ.eval sqrt)‖ :=
      mul_le_mul_of_nonneg_left (affinity h) q.le
    _ = _ := by rw [←Complex.norm_of_nonneg q.le,←norm_mul,e]
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans (add_le_add (tested ρ σ j) ?_)
      apply (norm_trace_mul_le_hsNorm _ _).trans
      rw [norm_root,one_mul]
      exact le_rfl

end Gibbs.LevelExclusion
