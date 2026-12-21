import JointAreaLaws.Lower.RegisterBound

/-! Spectral calculus commutes with intertwining, also for a rectangular
isometry from one Hilbert space to another. -/
noncomputable section
namespace JointAreaLaws.Core
open Gibbs Matrix Real Finset CkgGap Lower
open scoped Matrix.Norms.L2Operator Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem intertwine {P : Op X} {Q : Op Y} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (J : Matrix X Y ℂ) (h : P*J = J*Q) (f : ℝ → ℝ) :
    hermFn hp f * J = J * hermFn hq f := by
  let A := Energy.ofHermitian P hp
  let B := Energy.ofHermitian Q hq
  let W := A.Uᴴ * J * B.U
  have he : diagonal (fun i => (A.E i:ℂ)) * W = W * diagonal (fun j => (B.E j:ℂ)) := by
    have h₁ : A.Uᴴ * P = diagonal (fun i => (A.E i:ℂ)) * A.Uᴴ := by
      have h₀ : A.Uᴴ * A.mat = diagonal (fun i => (A.E i:ℂ)) * A.Uᴴ := by
        rw [Energy.mat,← Matrix.mul_assoc,← Matrix.mul_assoc,A.star_mul_U,one_mul]
      exact (congrArg (A.Uᴴ * ·) (Energy.ofHermitian_mat P hp).symm).trans h₀
    have h₂ : Q * B.U = B.U * diagonal (fun i => (B.E i:ℂ)) := by
      have h₀ : B.mat * B.U = B.U * diagonal (fun i => (B.E i:ℂ)) := by
        rw [Energy.mat,Matrix.mul_assoc _ B.Uᴴ,B.star_mul_U,mul_one]
      exact (congrArg (· * B.U) (Energy.ofHermitian_mat Q hq).symm).trans h₀
    unfold W
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← h₁,Matrix.mul_assoc _ P,h,
      ← Matrix.mul_assoc A.Uᴴ,Matrix.mul_assoc _ Q,h₂]
    simp only [Matrix.mul_assoc]
  have ht : diagonal (fun i => (f (A.E i):ℂ)) * W = W * diagonal (fun j => (f (B.E j):ℂ)) := by
    ext i j
    have hx := congrArg (fun M : Matrix X Y ℂ => M i j) he
    simp only [diagonal_mul,mul_diagonal] at hx ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    have hv := Complex.ofReal_injective (mul_right_cancel₀ hz (hx.trans (mul_comm _ _)))
    rw [hv,mul_comm]
  change A.U * diagonal _ * A.Uᴴ * J = J * (B.U * diagonal _ * B.Uᴴ)
  have hv := congrArg (fun M => A.U*M*B.Uᴴ) ht
  simp only [W,Matrix.mul_assoc,B.U_mul_star,Matrix.mul_one] at hv
  simp only [← Matrix.mul_assoc,A.U_mul_star,Matrix.one_mul] at hv
  simpa only [← Matrix.mul_assoc] using hv

theorem intertwine_heat {P : Op X} {Q : Op Y} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (J : Matrix X Y ℂ) (h : P*J = J*Q) :
    NormedSpace.exp (-P) * J = J * NormedSpace.exp (-Q) := by
  rw [hermFn_exp_eq_normedExp hp.neg,hermFn_exp_eq_normedExp hq.neg]
  exact intertwine hp.neg hq.neg J (by rw [Matrix.neg_mul,Matrix.mul_neg,h]) _

omit [DecidableEq X] [DecidableEq Y] in
theorem form_pull (M : Op X) (J : Matrix X Y ℂ) (v : Y → ℂ) :
    form (Jᴴ*M*J) v = form M (J *ᵥ v) := by
  rw [form,form,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]

end JointAreaLaws.Core
