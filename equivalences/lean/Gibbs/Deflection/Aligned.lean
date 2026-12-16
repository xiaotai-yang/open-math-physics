import Gibbs.Deflection.Poincare

/-! # Testing an amplitude close to the reference line -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

open Ordered

lemma expectation (ρ : State μ) (B : Op μ) :
    trace ((ρ.eval sqrt)ᴴ * (B*ρ.eval sqrt)) = ρ.mean B := by
  rw [ρ.sqrt_hermitian.eq,←Matrix.mul_assoc,trace_mul_comm _ (ρ.eval _),
    ←Matrix.mul_assoc,ρ.sqrt_square]
  rfl

lemma off (B X Y : Op μ) (e : trace (Xᴴ*(B*X)) = 0) :
    ‖trace (Yᴴ*(B*Y))‖ ≤ (matHsNorm X + matHsNorm Y)*‖B‖*matHsNorm (Y-X) := by
  have h : Yᴴ*(B*Y) = Xᴴ*(B*(Y-X)) + (Y-X)ᴴ*(B*Y) + Xᴴ*(B*X) := by
    rw [conjTranspose_sub,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [h,trace_add,e,add_zero,trace_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_trace_mul_le_hsNorm _ _) (norm_trace_mul_le_hsNorm _ _)).trans
  rw [matHsNorm_conjTranspose,matHsNorm_conjTranspose]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) (matHsNorm_nonneg _))
    (mul_le_mul_of_nonneg_left (matHsNorm_mul_le_opNorm_mul_hsNorm _ _)
      (matHsNorm_nonneg _))).trans_eq (by rw [show opNorm B = ‖B‖ from rfl];ring)

theorem aligned {z : ℂ} (b : matHsNorm (σ.eval sqrt - z • ρ.eval sqrt) ≤ ε)
    (v : ε ≤ 1) (B : Op μ) : ‖σ.mean B - ρ.mean B‖ ≤ 6*ε*‖B‖ := by
  let X := z • ρ.eval sqrt
  let A := B - ρ.mean B • (1:Op μ)
  letI := ρ.has_index
  have a : ‖A‖ ≤ 2*‖B‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one,two_mul]
    exact add_le_add le_rfl (ρ.mean_bound B)
  have y : trace (Xᴴ * (A*X)) = 0 := by
    unfold X
    rw [conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
      trace_smul,expectation]
    simp only [A,State.mean_diff,State.mean_smul,State.mean_one,mul_one,sub_self,smul_zero]
  have k : matHsNorm X ≤ 2 := by
    have u := hs_sub (σ.eval sqrt) (σ.eval sqrt - X)
    rw [sub_sub_cancel,lhs_root] at u
    exact (u.trans (add_le_add le_rfl (b.trans v))).trans (by norm_num)
  have f := off _ _ (σ.eval sqrt) y
  rw [expectation,lhs_root] at f
  have r : σ.mean A = σ.mean B - ρ.mean B := by
    simp only [A,State.mean_diff,State.mean_smul,State.mean_one,mul_one]
  rw [←r]
  apply f.trans
  have t : 0 ≤ matHsNorm X := matHsNorm_nonneg _
  exact (mul_le_mul (mul_le_mul (add_le_add k le_rfl) a (norm_nonneg _) (by positivity))
    b (matHsNorm_nonneg _) (by positivity)).trans_eq (by ring)

end Gibbs.Deflection
