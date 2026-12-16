import Gibbs.Binning.Gram

/-! # Uniform comparison of a sampled and a physical row under spatial restriction -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


lemma row_diff (h : Pair F D P G Q r b) (v : ℝ) :
    ‖both F (row D P v) - row G Q v‖ ≤ 2 * Parent.multiplier * b := by
  simpa only [abs_zero,exp_zero,mul_one] using
    h.close.row_close h.nonneg h.left h.right h.real 0 v

lemma sample_diff (h : Pair F D P G Q r b) (v : ℝ) :
    ‖both F (sample B D P v) - sample B G Q v‖ ≤ 2 * Parent.multiplier * b := by
  by_cases u : ∃ u ∈ B.points, v ∈ B.cell u
  · obtain ⟨u,i,k⟩ := u
    rw [sample_eq B D P i k,sample_eq B G Q i k]
    exact row_diff h u
  push Not at u
  rw [sample_zero B D P u,sample_zero B G Q u,map_zero,sub_zero,norm_zero]
  exact mul_nonneg (mul_nonneg zero_le_two Parent.multiplier_pos.le) h.nonneg

lemma cross {A C X Y : Op μ} (a : ‖A‖ ≤ 2*t) (q : ‖Y‖ ≤ t) (p : ‖A-C‖ ≤ c)
    (w : ‖X-Y‖ ≤ c) : ‖Aᴴ*X-Cᴴ*Y‖ ≤ 3*c*t := by
  rw [show Aᴴ*X-Cᴴ*Y = Aᴴ*(X-Y)+(A-C)ᴴ*Y by rw [conjTranspose_sub];noncomm_ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose]
  have z := (norm_nonneg _).trans p
  exact (add_le_add (mul_le_mul a w (norm_nonneg _) ((norm_nonneg _).trans a))
    (mul_le_mul p q (norm_nonneg _) z)).trans_eq (by ring)

end Gibbs.Binning
