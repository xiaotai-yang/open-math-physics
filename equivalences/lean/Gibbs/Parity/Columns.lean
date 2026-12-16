import Gibbs.Parity.Reading
import Gibbs.Copy.Blocks

/-! # Positive component weights dominate arbitrary contractions -/
noncomputable section
open Finset
open scoped Classical symmDiff
namespace Gibbs.Parity
variable {d : ℕ} {Λ X Y U V A B C : Region d} {L : Code Λ} {s t v w : Bits Λ}
local infixl:64 " ⊻ " => combine
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {H P Q Z : Op (Bits Λ)}

lemma pos_real {z : ℂ} (h : 0 ≤ z) : (‖z‖ : ℂ) = z := by
  obtain ⟨a,b⟩ := Complex.nonneg_iff.mp h
  have e : (z.re : ℂ) = z := Complex.ext rfl b
  exact (congrArg Complex.ofReal ((congrArg norm e.symm).trans
    (Complex.norm_of_nonneg a))).trans e

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma column_norm (M : Op ι) (i : ι) :
    ‖M * Matrix.single i i 1‖ * ‖M * Matrix.single i i 1‖ ≤ ‖(Mᴴ * M) i i‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,conjTranspose_single,star_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ M,single_mul_mul_single,one_mul,mul_one]
  have e (x : ℂ) : Matrix.single i i x = x • (Matrix.single i i (1:ℂ)) := by
    rw [smul_single,smul_eq_mul,mul_one]
  rw [e,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Copy.single_norm i i)

lemma col_test (M : Op ι) (i : ι) {F : Op ι} (h : ‖F‖ ≤ 1) :
    ‖(Mᴴ * F * M) i i‖ ≤ ‖(Mᴴ*M) i i‖ := by
  let P := Matrix.single i i (1:ℂ)
  let A := M * P
  have e : (Aᴴ * F * A) i i = (Mᴴ * F * M) i i := by
    unfold A P
    rw [conjTranspose_mul,conjTranspose_single,star_one,← Matrix.mul_assoc,
      mul_single_apply_same,mul_one,Matrix.mul_assoc,Matrix.mul_assoc,
      single_mul_apply_same,one_mul,Matrix.mul_assoc]
  rw [← e]
  apply le_trans (entry_le_norm _ _ _)
  apply le_trans (norm_mul_le _ _)
  apply le_trans _ (column_norm M i)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans_eq
    (Matrix.l2_opNorm_conjTranspose A))

end

lemma view_psd (L : Code Λ) (X : Region d) (p : P.PosSemidef) :
    0 ≤ view L X P := by
  rw [view,avg,div_eq_mul_inv]
  exact mul_nonneg (sum_nonneg fun _ _ => p.diag_nonneg)
    (inv_nonneg.mpr (Complex.nonneg_iff.mpr ⟨(multiplicity_pos L).le,rfl⟩))

lemma view_dominated (L : Code Λ) (U : Region d) (M : Op (Bits Λ)) (q : ‖Q‖ ≤ 1) :
    ‖view L U (Mᴴ * Q * M)‖ ≤ ‖view L U (Mᴴ * M)‖ := by
  rw [view,view,avg,avg,norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum (fun s _ => col_test M s q))
  have h (s : Bits Λ) : 0 ≤ (Mᴴ * M) s s := (posSemidef_conjTranspose_mul_self M).diag_nonneg
  have g : ((∑ s ∈ fiber L U, ‖(Mᴴ*M) s s‖ : ℝ) : ℂ) =
      tally L U (fun s => (Mᴴ*M) s s) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun _ _ => pos_real (h _)
  rw [← g,Complex.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]


end Gibbs.Parity
