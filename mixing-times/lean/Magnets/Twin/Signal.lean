import Magnets.Twin.Swap

/-! # A centered mode can be detected by swapping the full system -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

lemma hs_unit [Nonempty μ] (h : A ∈ unitary (Op μ)) (B : Op μ) :
    matHsNorm B ≤ matHsNorm (B*A) := by
  have k : A*Aᴴ=1 := h.2
  have n : ‖Aᴴ‖ = 1 := CStarRing.norm_of_mem_unitary
    (show Aᴴ ∈ unitary (Op μ) by
      rw [Unitary.mem_iff,star_eq_conjTranspose,conjTranspose_conjTranspose];exact ⟨h.2,h.1⟩)
  have m := matHsNorm_mul_le_hsNorm_mul_opNorm (B*A) Aᴴ
  change matHsNorm (B*A*Aᴴ) ≤ matHsNorm (B*A)*‖Aᴴ‖ at m
  rwa [Matrix.mul_assoc,k,mul_one,n,mul_one] at m

omit [DecidableEq μ] in
lemma hs_dist (h : matHsNorm A = 1) (e : Rows.pairing A B = 0) :
    1 ≤ matHsNorm (A-B) := by
  have q : Rows.pairing A (A-B) = 1 := by
    rw [Rows.pairing,Matrix.mul_sub,trace_sub]
    change Rows.pairing A A - Rows.pairing A B = 1
    rw [hs_value,h,e]
    norm_num
  have l := norm_trace_mul_le_hsNorm Aᴴ (A-B)
  rw [show trace (Aᴴ*(A-B)) = 1 from q,norm_one,matHsNorm_conjTranspose,h,one_mul] at l
  exact l

lemma sw_signal (D : Energy (Bits Λ)) (m : matHsNorm M = 1)
    (o : Rows.pairing (psi D) M = 0) :
    1 ≤ matHsNorm (Rows.rowMap (D.pair D) (M ⊗ₖ psi D) (sw Λ Λ)) := by
  change 1 ≤ matHsNorm (Regularization.row _ _ _)
  rw [Regularization.row,sw_fixed,sw_full,← sub_mul]
  apply le_trans _ (hs_unit (sw_unit _ _) _)
  apply hs_dist
  · rw [hs_tensor,m,psi_unit,mul_one]
  rw [hs_pair,o,zero_mul]
end Magnets.Twin
