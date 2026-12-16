import Gibbs.Vacuum.Reduction

/-! # Two projection factors in a state pairing -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

def wt (ρ : State μ) (P : Op μ) := (ρ.mean P).re

lemma wt_nonneg (ρ : State μ) (p : Projection P) : 0 ≤ wt ρ P :=
  (Complex.nonneg_iff.mp (ρ.mean_nonneg p.pos)).1

lemma wt_le (ρ : State μ) (p : Projection P) : wt ρ P ≤ 1 :=
  (Complex.re_le_norm _).trans ((ρ.mean_bound _).trans p.bound)

lemma wt_norm (ρ : State μ) (p : Projection P) :
    matHsNorm (P * ρ.eval Real.sqrt) = sqrt (wt ρ P) := by
  rw [← Real.sqrt_sq (matHsNorm_nonneg (P * ρ.eval Real.sqrt)),matHsNorm_sq,
    matHsNormSq,matInner,conjTranspose_mul,ρ.sqrt_hermitian.eq,p.herm.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ P P,p.sq,trace_mul_comm,
    ← Matrix.mul_assoc,ρ.sqrt_square]
  rfl

lemma sandwich (ρ : State μ) (p : Projection P) (q : Projection Q) (A : Op μ) :
    ‖ρ.mean (P*A*Q)‖ ≤ sqrt (wt ρ P) * ‖A‖ * sqrt (wt ρ Q) := by
  let X := P * ρ.eval Real.sqrt
  let Y := Q * ρ.eval Real.sqrt
  have b : ρ.mean (P*A*Q) = trace (Xᴴ * (A*Y)) := by
    rw [State.mean,← ρ.sqrt_square,Matrix.mul_assoc,trace_mul_comm (ρ.eval _)]
    unfold X Y
    rw [conjTranspose_mul,ρ.sqrt_hermitian.eq,p.herm.eq]
    simp only [Matrix.mul_assoc]
  rw [b,← wt_norm ρ p,← wt_norm ρ q,mul_assoc]
  apply (norm_trace_mul_le_hsNorm _ _).trans
  rw [matHsNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_left (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) (matHsNorm_nonneg _)

lemma right (ρ : State μ) (p : Projection P) (A : Op μ) :
    ‖ρ.mean (A*P)‖ ≤ ‖A‖ * sqrt (wt ρ P) := by
  have b := sandwich ρ (show Projection 1 from ⟨isHermitian_one,one_mul _⟩) p A
  simpa [wt,State.mean_one] using b

lemma cut (ρ : State μ) (p : Projection P) (A : Op μ) :
    ‖ρ.mean (P*A*P)‖ ≤ wt ρ P * ‖A‖ := by
  apply (sandwich ρ p p A).trans
  rw [mul_right_comm, ← sq,Real.sq_sqrt (wt_nonneg ρ p)]

end Rotation
end Gibbs
