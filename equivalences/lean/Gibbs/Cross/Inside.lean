import Gibbs.Cross.Gaussian

/-! # Only the incident interaction within one range of the support contributes -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}

lemma cut_brack (h : RangeOn Λ V R) (i : S ⊆ Λ) (l : Z ⊆ Λ)
    (k : hood Λ S R ⊆ Z) (A : Op (Bits S)) :
    brack (total Λ V) (localOp i A) =
      localOp l (brack (total Z V) (localOp ((sub_hood i).trans k) A)) := by
  have y := agrees_cut (s := 0) (I := S) h l (by rwa [zero_add])
  have q := y.restrict (sub_hood i) A
  simp only [id_embed] at q
  rw [←brack_eq_of_commute q,←localOp_trans ((sub_hood i).trans k) l A,brack_embed]

lemma bracket_le (h : RangeOn Λ V R) (e : Incident Λ V ε) (g : 0 ≤ ε)
    (i : S ⊆ Λ) (l : Z ⊆ Λ) (k : hood Λ S R ⊆ Z) (A : Op (Bits S)) :
    ‖brack (total Λ V) (localOp i A)‖ ≤ 2 * (ε * Z.card) * ‖A‖ := by
  rw [cut_brack h i l k]
  refine (localOp_norm _ _).trans ?_
  rw [brack_apply]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [mul_comm _ ‖total Z V‖,←two_mul,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (e.restrict l).norm_total zero_le_two)
    (localOp_norm _ _) (norm_nonneg _) (by positivity)

lemma outside_zero (h : RangeOn Λ V R) (i : T ⊆ Λ) (l : S ⊆ Λ)
    (k : hood Λ T R ⊆ S) (A : Op (Bits T)) :
    brack (total Λ (omitOn V S)) (localOp i A) = 0 := by
  have q : total Λ (omitOn V S) = total Λ V - localOp l (total S V) := by
    rw [← keep_total l,eq_sub_iff_add_eq,add_comm,←total_add,cut_add]
  rw [q,brack_apply]
  have y := agrees_cut (s := 0) (I := T) h l (by rwa [zero_add])
  have u := y.restrict (sub_hood i) A
  simp only [id_embed] at u
  simpa only [neg_sub] using sub_eq_zero.mpr u.neg_left.eq

end Gibbs.Cross
