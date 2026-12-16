import Gibbs.Register.Factor

/-! # Failure of a commuting pair and comparison with a pure state -/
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
namespace Register
namespace Vacuum
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

variable {P Q : Op μ} {ρ ω : State μ} {δ : ℝ}

lemma proj (p : Alignment.Pure ω) : Projection ω.mat :=
  ⟨ω.psd.isHermitian,p.idempotent⟩

lemma hit (p : Alignment.Pure ω) : ω.mean ω.mat = 1 := by
  rw [State.mean,p.idempotent,ω.trace_mat]

omit [DecidableEq μ] in
lemma joint_proj (p : Projection P) (q : Projection Q) (k : Commute P Q) :
    Projection (P*Q) := by
  refine ⟨?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,p.herm.eq,q.herm.eq,k.eq]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q P,← k.eq,
      ← Matrix.mul_assoc,p.sq,Matrix.mul_assoc,q.sq]

lemma union_weight (ρ : State μ) (p : Projection P) (q : Projection Q) (k : Commute P Q) :
    (ρ.mean (1-P*Q)).re ≤ (ρ.mean (1-P)).re + (ρ.mean (1-Q)).re := by
  have e : Commute (1-P) (1-Q) := (Commute.one_right _).sub_right ((Commute.one_left _).sub_left k)
  have b := (Complex.nonneg_iff.mp (ρ.mean_nonneg (joint_proj p.other q.other e).pos)).1
  simp only [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,State.mean_diff,Complex.sub_re] at b ⊢
  linarith

lemma pure_distance (p : Alignment.Pure ω) (h : (ρ.mean (1-ω.mat)).re ≤ δ) :
    Within ρ ω (4*sqrt δ) := by
  have q := (proj p).other
  rw [show (4:ℝ)=2*2 by norm_num,mul_assoc]
  apply effect_tests
  intro Y y
  have b := gentle ρ ⟨q.pos,q.bound⟩ y
  rw [sub_sub_cancel,p.collapse,State.mean_smul,Complex.mul_re,
    (Complex.nonneg_iff.mp (ω.mean_nonneg y.1)).2.symm,zero_mul,sub_zero] at b
  exact b.trans (add_le_add (mul_le_of_le_one_right
    (Complex.nonneg_iff.mp (ω.mean_nonneg y.1)).1
    ((Complex.re_le_norm _).trans ((ρ.mean_bound _).trans (proj p).bound)))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) zero_le_two))

end Vacuum
end Register
end Gibbs
