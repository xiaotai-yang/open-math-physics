import Gibbs.Direct.Upper

/-! # The full vacuum and a local success projection -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}

local instance : CStarAlgebra (Op μ) where

lemma kills (h : A.PosSemidef) (p : Alignment.Pure ρ) (k : wt ρ A = 0) :
    A*ρ.mat = 0 := by
  have m : ρ.mean A = 0 :=
    Complex.ext k (Complex.nonneg_iff.mp (ρ.mean_nonneg h)).2.symm
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at e
  have z : B*ρ.mat = 0 := by
    rw [←trace_conjTranspose_mul_self_eq_zero_iff,conjTranspose_mul,ρ.psd.isHermitian.eq,
      Matrix.mul_assoc,←Matrix.mul_assoc Bᴴ,e.symm,←Matrix.mul_assoc,p.collapse,m,zero_smul,trace_zero]
  rw [e,Matrix.mul_assoc,z,mul_zero]

lemma same_square (h : A*ρ.mat = 0) (B : Op μ) :
    ρ.mean (Bᴴ*B) = ρ.mean ((B-A)ᴴ*(B-A)) := by
  have t := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,ρ.psd.isHermitian.eq,conjTranspose_zero] at t
  rw [State.mean,State.mean,conjTranspose_sub,←Matrix.mul_assoc ρ.mat (Bᴴ-Aᴴ),
    Matrix.mul_sub ρ.mat,t,sub_zero,Matrix.mul_sub,trace_sub,trace_mul_comm _ A,
    ←Matrix.mul_assoc A,h,zero_mul,trace_zero,sub_zero,Matrix.mul_assoc]

lemma local_vanish (h : A*ρ.mat = 0) (p : Projection P)
    (b : P*(Bᴴ*B)*P = ρ.mean (Bᴴ*B) • P) :
    ‖B*P‖ ≤ ‖B-A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq,sq,←l2_opNorm_conjTranspose_mul_self,←l2_opNorm_conjTranspose_mul_self,
    conjTranspose_mul,p.herm.eq,←Matrix.mul_assoc,Matrix.mul_assoc P Bᴴ,b,norm_smul,
    same_square h]
  exact (mul_le_of_le_one_right (norm_nonneg _) p.bound).trans (ρ.mean_bound _)

lemma near_vanish (h : A*ρ.mat = 0) (p : Projection P)
    (b : P*(Bᴴ*B)*P = ρ.mean (Bᴴ*B) • P) (k : ‖B-A‖ ≤ δ) : ‖A*P‖ ≤ 2*δ := by
  rw [show A*P = B*P-(B-A)*P by rw [Matrix.sub_mul,sub_sub_cancel],two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((local_vanish h p b).trans k)
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.bound).trans k)))

end Direct
end Gibbs
