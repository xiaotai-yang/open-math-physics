import Gibbs.Rotation.Pairing

/-! # The local anti-Hermitian correction is small in operator norm -/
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

def column (ρ ω : State μ) (Q : Op μ) := Q * ρ.mat * ω.mat

def generator (ρ ω : State μ) (Q : Op μ) := column ρ ω Q - (column ρ ω Q)ᴴ

lemma column_back (ρ ω : State μ) (q : Projection Q) :
    (column ρ ω Q)ᴴ = ω.mat * ρ.mat * Q := by
  rw [column,conjTranspose_mul,conjTranspose_mul,ω.psd.isHermitian.eq,
    ρ.psd.isHermitian.eq,q.herm.eq,Matrix.mul_assoc]

lemma column_hit (ρ : State μ) (p : Alignment.Pure ω) (Q Y : Op μ) :
    ω.mean (Y * column ρ ω Q) = ρ.mean (ω.mat * Y * Q) := by
  rw [State.mean,State.mean,column,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ ω.mat,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,p.idempotent,
    trace_mul_comm _ ρ.mat]

lemma column_norm (ρ : State μ) (p : Alignment.Pure ω) (q : Projection Q) :
    ‖column ρ ω Q‖ ≤ sqrt (wt ρ Q) := by
  let X := column ρ ω Q
  have e : Xᴴ*X = ω.mean (ρ.mat*Q*ρ.mat) • ω.mat := by
    unfold X
    rw [column_back ρ ω q,column,← p.collapse]
    simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ Q Q,q.sq]
  have t : ω.mean (ρ.mat*Q*ρ.mat) = ρ.mean (Xᴴ * Q) := by
    unfold X
    rw [column_back ρ ω q,Matrix.mul_assoc _ Q Q,q.sq,
      State.mean,State.mean,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ ρ.mat]
  have u := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [e,norm_smul,t] at u
  have a := right ρ q Xᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at a
  have b : ‖X‖ * ‖X‖ ≤ ‖X‖ * sqrt (wt ρ Q) :=
    u.symm.le.trans ((mul_le_of_le_one_right (norm_nonneg _) (proj p).bound).trans a)
  change ‖X‖ ≤ _
  by_cases h : ‖X‖ = 0
  · rw [h];exact sqrt_nonneg _
  exact le_of_mul_le_mul_left b (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

lemma generator_skew (ρ ω : State μ) (Q : Op μ) :
    (generator ρ ω Q)ᴴ = -generator ρ ω Q := by
  rw [generator,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]

lemma generator_norm (ρ : State μ) (p : Alignment.Pure ω) (q : Projection Q) :
    ‖generator ρ ω Q‖ ≤ 2*sqrt (wt ρ Q) := by
  apply (norm_sub_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose, two_mul]
  exact add_le_add (column_norm ρ p q) (column_norm ρ p q)

end Rotation
end Gibbs
