import Magnets.Barrier.Kinetic
import Magnets.Wave.Residual

/-! # Weighted errors under real-time dynamics and right multiplication -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {x y : Site d}

open CkgGap Gibbs.Deflection
namespace Barrier
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {D : Energy μ} {A B P : Op μ}
  {b c v w ε T a C : ℝ} {F : Family d} {Q : Region d} {U : Op S.Space}

lemma size_add (D : Energy μ) (A B : Op μ) : size D (A+B) ≤ size D A + size D B := by
  rw [size,Matrix.add_mul]
  exact Ordered.hs_add _ _

lemma size_sub (D : Energy μ) (A B : Op μ) : size D (A-B) ≤ size D A + size D B := by
  rw [size,Matrix.sub_mul]
  exact Ordered.hs_sub _ _

lemma size_smul (D : Energy μ) (z : ℂ) (A : Op μ) : size D (z • A) = ‖z‖ * size D A := by
  rw [size,Matrix.smul_mul,Ordered.hs_smul]; rfl

lemma size_left (D : Energy μ) (A B : Op μ) : size D (A*B) ≤ ‖A‖ * size D B := by
  rw [size,Matrix.mul_assoc]
  exact matHsNorm_mul_le_opNorm_mul_hsNorm _ _

lemma size_right (D : Energy μ) (A B : Op μ) :
    size D (A*B) ≤ size D A * ‖D.slide (1/2) B‖ := by
  have k : B * D.gibbs.eval sqrt = D.gibbs.eval sqrt * D.slide (1/2) B := by
    rw [Direct.canon_root,Matrix.mul_smul,Matrix.smul_mul,Energy.slide,←D.power_root,
      ←Matrix.mul_assoc,←Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,
      one_mul]
  rw [size,Matrix.mul_assoc,k,←Matrix.mul_assoc]
  exact matHsNorm_mul_le_hsNorm_mul_opNorm _ _

lemma drift (h : size D (brack D.mat B) ≤ ε) (t : ℝ) :
    size D (B-D.rotate t B) ≤ ε*exp |t| := by
  obtain ⟨b,q,r⟩ := sign_choice t
  have z (s : ℝ) : flow (0 : Generator μ) s B = B := by
    rw [flow,evolution,smul_zero,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]
  have p := (size_nn _ _).trans h
  have k := motion 0 (ham b D.mat) B (D.gibbs.eval sqrt) p (abs_nonneg t) (by
    intro s w
    rw [z,Energy.flow_eq_rotate,invariant,ContinuousLinearMap.zero_apply,zero_sub,
      Ordered.ham_brack,←neg_smul,Matrix.smul_mul,Ordered.hs_smul,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    exact ((mul_le_of_le_one_left (matHsNorm_nonneg _) q).trans h).trans
      (le_mul_of_one_le_right p (one_le_exp w)))
  rw [z,Energy.flow_eq_rotate,r] at k
  exact k

end Barrier
end Magnets
